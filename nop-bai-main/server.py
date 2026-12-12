import json
import mimetypes
import os
import secrets
import smtplib
import ssl
import threading
import re
import unicodedata
from email.headerregistry import Address
from email.message import EmailMessage
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, unquote, urlparse


BASE_DIR = Path(__file__).resolve().parent
DATA_FILE = BASE_DIR / "group_data.json"
SCHEDULE_FILE = BASE_DIR / "email_schedules.json"
UPLOAD_DIR = BASE_DIR / "nop_bai"
EMAIL_CONFIG_FILE = Path.home() / ".config" / "bai_tap_nhom" / "email.json"

data_lock = threading.RLock()
sessions = {}
pending_codes = {}
pending_pin_tickets = {}
creator_requests = set()


def load_json(path, default):
    try:
        with path.open("r", encoding="utf-8") as stream:
            return json.load(stream)
    except (FileNotFoundError, json.JSONDecodeError, OSError):
        return default


def atomic_save_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    with temporary.open("w", encoding="utf-8") as stream:
        json.dump(value, stream, ensure_ascii=False)
        stream.write("\n")
    os.replace(temporary, path)


def get_group_data():
    with data_lock:
        value = load_json(DATA_FILE, {"members": [], "tasks": [], "evaluations": [], "creator_emails": []})
        value.setdefault("members", [])
        value.setdefault("tasks", [])
        value.setdefault("evaluations", [])
        value.setdefault("creator_emails", [])
        value.setdefault("creator_requests", [])
        return value


def save_group_data(value):
    with data_lock:
        atomic_save_json(DATA_FILE, value)


def load_email_config():
    return load_json(EMAIL_CONFIG_FILE, {})


def email_enabled(config):
    return all(config.get(key) for key in (
        "SMTP_HOST", "SMTP_PORT", "SMTP_USERNAME", "SMTP_PASSWORD", "SMTP_FROM_EMAIL"
    ))


def send_email(recipient, title, body, reply_to=None):
    config = load_email_config()
    if not email_enabled(config):
        return False, "Máy chủ chưa cấu hình hộp thư SMTP."

    recipient = recipient.strip()
    if not recipient or "@" not in recipient:
        return False, "Email người nhận không hợp lệ."

    message = EmailMessage()
    message["Subject"] = title
    message["From"] = str(Address(
        display_name=config.get("SMTP_FROM_NAME", "Quản lý bài tập nhóm"),
        addr_spec=config["SMTP_FROM_EMAIL"],
    ))
    message["To"] = recipient
    if reply_to:
        message["Reply-To"] = reply_to
    message.set_content(body, charset="utf-8")

    host = config["SMTP_HOST"]
    port = int(config["SMTP_PORT"])
    try:
        if bool(config.get("SMTP_USE_SSL", False)):
            context = ssl.create_default_context()
            with smtplib.SMTP_SSL(host, port, context=context, timeout=20) as smtp:
                smtp.login(config["SMTP_USERNAME"], config["SMTP_PASSWORD"])
                smtp.send_message(message)
        else:
            with smtplib.SMTP(host, port, timeout=20) as smtp:
                smtp.ehlo()
                smtp.starttls(context=ssl.create_default_context())
                smtp.ehlo()
                smtp.login(config["SMTP_USERNAME"], config["SMTP_PASSWORD"])
                smtp.send_message(message)
        return True, None
    except Exception as exc:
        return False, "Không gửi được email: " + str(exc)


def normalize(value):
    return unicodedata.normalize("NFC", str(value or "")).strip()


def safe_name(value):
    value = unicodedata.normalize("NFKC", str(value or ""))
    value = "".join(character for character in value if character not in "/\\\x00")
    value = " ".join(value.strip().split())
    return value[:100] or "khong-ten"


def task_owner_name(task):
    return safe_name(task.get("owner", ""))


def member_owner_directory(task):
    member = next((item for item in get_group_data()["members"]
                   if item.get("name", "").strip().lower() == str(task.get("owner", "")).strip().lower()), None)
    owner_id = member.get("id", "") if member else ""
    return safe_name(task_owner_name(task).lower().replace(" ", "_") + ("-" + str(owner_id) if owner_id else ""))


class Handler(BaseHTTPRequestHandler):
    server_version = "NopBaiServer/2.0"

    def log_message(self, format, *args):
        print("%s - %s" % (self.address_string(), format % args))

    def send_json(self, status, payload, extra_headers=None):
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        if extra_headers:
            for key, value in extra_headers.items():
                self.send_header(key, value)
        self.end_headers()
        self.wfile.write(body)

    def read_json(self):
        length = int(self.headers.get("Content-Length", "0"))
        if not length:
            return {}
        try:
            return json.loads(self.rfile.read(length).decode("utf-8"))
        except (json.JSONDecodeError, UnicodeDecodeError):
            return None

    def parse_query(self):
        return parse_qs(urlparse(self.path).query)

    def current_session(self):
        cookie = self.headers.get("Cookie", "")
        for item in cookie.split(";"):
            key, _, value = item.strip().partition("=")
            if key == "session":
                return sessions.get(value)
        return None

    def set_session_cookie(self, session_id):
        return {"Set-Cookie": "session=" + session_id + "; HttpOnly; Path=/; SameSite=Lax"}

    def clear_session_cookie(self):
        return {"Set-Cookie": "session=; HttpOnly; Path=/; Max-Age=0; SameSite=Lax"}

    def get_assignment(self):
        token = self.headers.get("X-Assignment-Token", "")
        if not token:
            fragment = parse_qs(urlparse(self.path).query)
            token = (fragment.get("token") or [""])[0]
        if not token:
            return None
        data = get_group_data()
        for task in data["tasks"]:
            if task.get("shareToken") == token:
                return task
        return None

    def is_allowed_same_origin(self):
        return True

    def get_task(self, task_id):
        data = get_group_data()
        return next((task for task in data["tasks"] if task.get("id") == task_id), None)

    def get_member_for_session(self, session):
        if not session:
            return None
        data = get_group_data()
        email = (session.get("email") or "").lower()
        return next((member for member in data["members"]
                     if str(member.get("email", "")).lower() == email), None)

    def can_access_task_submissions(self, task):
        session = self.current_session()
        if session and session.get("role") == "creator":
            return True
        assignment = self.get_assignment()
        if assignment and assignment.get("id") == task.get("id"):
            return True
        member = self.get_member_for_session(session)
        if member and member.get("name", "").strip().lower() == str(task.get("owner", "")).strip().lower():
            return True
        if session and session.get("role") == "member":
            if str(task.get("ownerEmail", "")).lower() == str(session.get("email", "")).lower():
                return True
        query = parse_qs(urlparse(self.path).query)
        query_owner = normalize(unquote((query.get("owner") or [""])[0]))
        header_owner = normalize(unquote(self.headers.get("X-Owner", "")))
        task_owner = normalize(task.get("owner", ""))
        if query_owner and query_owner.lower() == task_owner.lower():
            return True
        if header_owner and header_owner.lower() == task_owner.lower():
            return True
        return False

    def do_GET(self):
        parsed = urlparse(self.path)
        path = parsed.path
        if path == "/api/health":
            return self.send_json(HTTPStatus.OK, {"ok": True})

        if path == "/api/notifications/config":
            config = load_email_config()
            return self.send_json(HTTPStatus.OK, {
                "enabled": email_enabled(config),
                "provider": "SMTP" if email_enabled(config) else "",
                "smtp_host": bool(config.get("SMTP_HOST")),
                "smtp_port": bool(config.get("SMTP_PORT")),
                "smtp_from_valid": bool(config.get("SMTP_FROM_EMAIL")),
                "smtp_username": bool(config.get("SMTP_USERNAME")),
                "smtp_password": bool(config.get("SMTP_PASSWORD")),
            })

        if path == "/api/auth/status":
            session = self.current_session()
            data = get_group_data()
            if not session:
                return self.send_json(HTTPStatus.OK, {
                    "authenticated": False,
                    "user": None,
                    "has_primary_creator": bool(data.get("primary_creator_email") or data.get("creator_emails"))
                })
            return self.send_json(HTTPStatus.OK, {
                "authenticated": True,
                "user": session,
                "has_primary_creator": bool(data.get("primary_creator_email") or data.get("creator_emails"))
            })

        if path == "/api/group/data":
            session = self.current_session()
            assignment = self.get_assignment()
            if not session and not assignment:
                return self.send_json(HTTPStatus.UNAUTHORIZED, {"error": "Đăng nhập hoặc mở liên kết công việc trước."})
            data = get_group_data()
            if assignment:
                data = {
                    "members": data["members"],
                    "tasks": [assignment],
                    "evaluations": [item for item in data["evaluations"] if item.get("taskId") == assignment["id"]],
                }
            return self.send_json(HTTPStatus.OK, data)

        if path == "/api/submissions":
            query = parse_qs(parsed.query)
            task_id = (query.get("task_id") or [""])[0]
            task = self.get_task(task_id)
            if not task:
                return self.send_json(HTTPStatus.NOT_FOUND, {"error": "Không tìm thấy công việc."})
            if not self.can_access_task_submissions(task):
                return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Bạn chỉ được xem bài nộp của mình."})
            owner_dir = UPLOAD_DIR / member_owner_directory(task) / task_id
            files = []
            if owner_dir.exists():
                for file in sorted(owner_dir.iterdir()):
                    if file.is_file():
                        match = re.match(r"^lan[- ]?(\d+)[- ](.+)$", file.name, re.IGNORECASE)
                        attempt = int(match.group(1)) if match else 1
                        saved_names = task.get("savedSubmissionFiles", {})
                        saved = bool(saved_names.get(file.name, False))
                        files.append({
                            "attempt": attempt,
                            "stored_name": file.name,
                            "original_name": unquote(match.group(2)) if match else unquote(file.name),
                            "submitted_at": task.get("submissionTimes", {}).get(file.name),
                            "late": False,
                            "size": file.stat().st_size,
                            "saved": saved
                        })
            return self.send_json(HTTPStatus.OK, {"files": files})

        if path == "/api/file":
            query = parse_qs(parsed.query)
            task_id = (query.get("task_id") or [""])[0]
            file_name = unquote((query.get("file") or [""])[0])
            task = self.get_task(task_id)
            if not task:
                return self.send_json(HTTPStatus.NOT_FOUND, {"error": "Không tìm thấy công việc."})
            if not self.can_access_task_submissions(task):
                return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Bạn không có quyền tải file này."})
            target = (UPLOAD_DIR / member_owner_directory(task) / task_id / file_name).resolve()
            owner_root = (UPLOAD_DIR / member_owner_directory(task) / task_id).resolve()
            if target.parent != owner_root or not target.is_file():
                return self.send_json(HTTPStatus.NOT_FOUND, {"error": "Không tìm thấy file bài nộp."})
            body = target.read_bytes()
            mime = mimetypes.guess_type(target.name)[0] or "application/octet-stream"
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", mime)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Content-Disposition", "inline")
            self.end_headers()
            self.wfile.write(body)
            return

        if path == "/api/creators/requests":
            session = self.current_session()
            if not session or session.get("role") != "creator":
                return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Chỉ người tạo mới xem được yêu cầu."})
            data = get_group_data()
            return self.send_json(HTTPStatus.OK, {"requests": data.get("creator_requests", [])})

        if path == "/api/roster/files":
            session = self.current_session()
            if not session or session.get("role") != "creator":
                return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Chỉ người tạo mới quản lý danh sách."})
            roster_dir = BASE_DIR / "roster_files"
            roster_dir.mkdir(exist_ok=True)
            files = [{"name": item.name, "size": item.stat().st_size} for item in sorted(roster_dir.iterdir()) if item.is_file()]
            return self.send_json(HTTPStatus.OK, {"files": files})

        if path == "/api/assignment":
            assignment = self.get_assignment()
            data = get_group_data()
            return self.send_json(HTTPStatus.OK, {
                "task": assignment,
                "evaluations": [item for item in data["evaluations"] if item.get("taskId") == assignment["id"]]
            })

        if path.startswith("/nop_bai/"):
            relative = unquote(path[len("/nop_bai/"):])
            target = (UPLOAD_DIR / relative).resolve()
            if UPLOAD_DIR.resolve() not in target.parents:
                return self.send_json(HTTPStatus.NOT_FOUND, {"error": "Không tìm thấy file."})
            if not target.is_file():
                return self.send_json(HTTPStatus.NOT_FOUND, {"error": "Không tìm thấy file."})
            mime = mimetypes.guess_type(target.name)[0] or "application/octet-stream"
            body = target.read_bytes()
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", mime)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return

        index = BASE_DIR / "index.html"
        if path in ("", "/"):
            if index.exists():
                body = index.read_bytes()
                self.send_response(HTTPStatus.OK)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
                return
        static_target = (BASE_DIR / path.lstrip("/")).resolve()
        if BASE_DIR.resolve() in static_target.parents and static_target.is_file():
            body = static_target.read_bytes()
            mime = mimetypes.guess_type(static_target.name)[0] or "application/octet-stream"
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", mime)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        self.send_json(HTTPStatus.NOT_FOUND, {"error": "Không tìm thấy địa chỉ."})

    def do_POST(self):
        parsed = urlparse(self.path)
        path = parsed.path
        if path == "/api/upload":
            task_id = self.headers.get("X-Task-Id", "").strip()
            task = self.get_task(task_id)
            if not task:
                return self.send_json(HTTPStatus.NOT_FOUND, {"error": "Không tìm thấy công việc."})
            if not self.can_access_task_submissions(task):
                return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Bạn không có quyền nộp bài cho công việc này."})
            try:
                length = int(self.headers.get("Content-Length", "0"))
            except ValueError:
                length = 0
            if length <= 0:
                return self.send_json(HTTPStatus.BAD_REQUEST, {"error": "File bài nộp trống."})
            if length > 25 * 1024 * 1024:
                return self.send_json(HTTPStatus.REQUEST_ENTITY_TOO_LARGE, {"error": "File vượt quá 25 MB."})
            content = self.rfile.read(length)
            if not content:
                return self.send_json(HTTPStatus.BAD_REQUEST, {"error": "File bài nộp trống."})

            original_name = unquote(self.headers.get("X-File-Name", "bai-nop"))
            original_name = safe_name(original_name)
            try:
                attempt = max(1, min(9999, int(self.headers.get("X-Attempt", "1"))))
            except ValueError:
                attempt = 1
            deadline = str(self.headers.get("X-Deadline", task.get("deadline", "")))
            deadline_time = str(self.headers.get("X-Deadline-Time", task.get("deadlineTime", "23:59")))

            owner_dir = UPLOAD_DIR / member_owner_directory(task) / task_id
            owner_dir.mkdir(parents=True, exist_ok=True)
            stored_name = "lan-%04d-%s" % (attempt, original_name)
            target = owner_dir / stored_name
            target.write_bytes(content)

            submitted_at = __import__("datetime").datetime.now(__import__("datetime").timezone(__import__("datetime").timedelta(hours=7))).isoformat()
            data = get_group_data()
            deadline_text = deadline + "T" + deadline_time
            try:
                deadline_at = __import__("datetime").datetime.fromisoformat(deadline_text)
                submitted_dt = __import__("datetime").datetime.now()
                late = submitted_dt.time().isoformat() > "23:59" if False else submitted_dt > deadline_at
            except Exception:
                late = False
            return self.send_json(HTTPStatus.OK, {
                "attempt": attempt,
                "stored_name": stored_name,
                "original_name": original_name,
                "submitted_at": submitted_at,
                "late": late,
                "size": len(content),
                "saved": False
            })

        body = self.read_json()
        if body is None:
            return self.send_json(HTTPStatus.BAD_REQUEST, {"error": "Dữ liệu JSON không hợp lệ."})

        if path == "/api/auth/join":
            data = get_group_data()
            pin = str(body.get("pin", "")).strip()
            ticket = str(body.get("ticket", "")).strip()
            email = str(body.get("email", "")).strip().lower()
            if pin:
                if pin != str(data.get("join_pin", "")):
                    return self.send_json(HTTPStatus.UNAUTHORIZED, {"error": "PIN nhóm không đúng.", "retry_pin": True})
                ticket_id = secrets.token_urlsafe(24)
                pending_pin_tickets[ticket_id] = {"used": False}
                return self.send_json(HTTPStatus.OK, {"ticket": ticket_id})
            if not ticket or ticket not in pending_pin_tickets:
                return self.send_json(HTTPStatus.UNAUTHORIZED, {"error": "Phiên PIN đã hết hạn.", "retry_pin": True})
            member = next((item for item in data["members"]
                           if str(item.get("email", "")).lower() == email), None)
            if not member:
                return self.send_json(HTTPStatus.UNAUTHORIZED, {"error": "Email không có trong danh sách thành viên."})
            session_id = secrets.token_urlsafe(32)
            session = {
                "role": "member",
                "name": member["name"],
                "email": member["email"],
                "group_pin_access": True,
                "join_pin": data.get("join_pin", "")
            }
            sessions[session_id] = session
            pending_pin_tickets.pop(ticket, None)
            return self.send_json(HTTPStatus.OK, session, self.set_session_cookie(session_id))

        if path == "/api/auth/request-code":
            name = normalize(body.get("name"))
            email = normalize(body.get("email")).lower()
            purpose = body.get("purpose", "login")
            data = get_group_data()
            creators = [str(item).lower() for item in data.get("creator_emails", [])]
            if data.get("primary_creator_email"):
                creators.append(str(data["primary_creator_email"]).lower())
            if purpose == "creator-recovery":
                allowed = True
            else:
                allowed = not creators or email in creators
            if not allowed:
                return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Email này không có quyền người tạo."})
            code = "".join(str(secrets.randbelow(10)) for _ in range(6))
            pending_codes[email] = {"code": code, "name": name, "purpose": purpose}
            sent, error = send_email(email, "[Bài tập nhóm] Mã xác minh đăng nhập",
                                     "Xin chào " + name + ",\n\nMã xác minh của bạn là: " + code +
                                     "\n\nMã gồm 6 chữ số và chỉ dùng trong phiên đăng nhập hiện tại.")
            if not sent:
                pending_codes.pop(email, None)
                return self.send_json(HTTPStatus.BAD_REQUEST, {"error": error})
            return self.send_json(HTTPStatus.OK, {"ok": True})

        if path == "/api/auth/verify-code":
            name = normalize(body.get("name"))
            email = normalize(body.get("email")).lower()
            code = normalize(body.get("code"))
            pending = pending_codes.get(email)
            if not pending or pending["code"] != code:
                return self.send_json(HTTPStatus.UNAUTHORIZED, {"error": "Mã xác minh không đúng.", "retry_required": True})
            data = get_group_data()
            purpose = pending["purpose"]
            if purpose == "creator-recovery":
                data["primary_creator_email"] = email
                data["creator_emails"] = list(dict.fromkeys(
                    [email] + [str(item).lower() for item in data.get("creator_emails", [])]
                ))
                save_group_data(data)
            elif email not in [str(item).lower() for item in data.get("creator_emails", [])]:
                data.setdefault("creator_emails", []).append(email)
                save_group_data(data)
            pending_codes.pop(email, None)
            session_id = secrets.token_urlsafe(32)
            session = {
                "role": "creator",
                "name": name,
                "email": email,
                "join_pin": data.get("join_pin", "")
            }
            sessions[session_id] = session
            return self.send_json(HTTPStatus.OK, {
                "authenticated": True,
                "user": session
            }, self.set_session_cookie(session_id))

        if path == "/api/auth/logout":
            cookie = self.headers.get("Cookie", "")
            for item in cookie.split(";"):
                key, _, value = item.strip().partition("=")
                if key == "session":
                    sessions.pop(value, None)
            return self.send_json(HTTPStatus.OK, {"ok": True}, self.clear_session_cookie())

        if path == "/api/notifications/schedules":
            session = self.current_session()
            if not session or session.get("role") != "creator":
                return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Chỉ người tạo mới đồng bộ lịch email."})
            schedules = body.get("schedules")
            if not isinstance(schedules, list):
                return self.send_json(HTTPStatus.BAD_REQUEST, {"error": "Dữ liệu lịch email không hợp lệ."})
            atomic_save_json(SCHEDULE_FILE, schedules)
            return self.send_json(HTTPStatus.OK, {"ok": True})

        if path == "/api/auth/change-pin":
            session = self.current_session()
            if not session or session.get("role") != "creator":
                return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Chỉ người tạo mới đổi PIN."})
            data = get_group_data()
            data["join_pin"] = "".join(str(secrets.randbelow(10)) for _ in range(6))
            save_group_data(data)
            session["join_pin"] = data["join_pin"]
            return self.send_json(HTTPStatus.OK, {"join_pin": data["join_pin"]})

        if path == "/api/group/data":
            session = self.current_session()
            if not session or session.get("role") != "creator":
                return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Chỉ người tạo mới lưu dữ liệu toàn nhóm."})
            incoming = body.get("data")
            if not isinstance(incoming, dict):
                return self.send_json(HTTPStatus.BAD_REQUEST, {"error": "Dữ liệu nhóm không hợp lệ."})
            incoming.setdefault("creator_emails", [])
            incoming.setdefault("creator_requests", [])
            save_group_data(incoming)
            task_tokens = {task["id"]: task.get("shareToken", "") for task in incoming.get("tasks", []) if task.get("id")}
            return self.send_json(HTTPStatus.OK, {
                "revision": incoming.get("revision", 0),
                "members": incoming.get("members", []),
                "task_tokens": task_tokens
            })

        if path == "/api/assignment":
            assignment = self.get_assignment()
            task_id = normalize(body.get("task_id"))
            if not assignment and task_id:
                assignment = self.get_task(task_id)
            if not assignment:
                return self.send_json(HTTPStatus.BAD_REQUEST, {"error": "Liên kết công việc không hợp lệ."})
            session = self.current_session()
            if session and session.get("role") == "member":
                member = self.get_member_for_session(session)
                if member and str(member.get("name", "")).strip().lower() != str(assignment.get("owner", "")).strip().lower():
                    return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Bạn không có quyền sửa công việc này."})
            data = get_group_data()
            for task in data["tasks"]:
                if task["id"] == assignment["id"]:
                    task["progress"] = body.get("progress", task.get("progress", 0))
                    task["reviewStatus"] = body.get("reviewStatus", task.get("reviewStatus", "pending"))
                    if "linkSubmissions" in body:
                        task["linkSubmissions"] = body["linkSubmissions"]
                    save_group_data(data)
                    return self.send_json(HTTPStatus.OK, {
                        "task": task,
                        "evaluations": [item for item in data["evaluations"] if item.get("taskId") == task["id"]]
                    })
            return self.send_json(HTTPStatus.NOT_FOUND, {"error": "Không tìm thấy công việc."})

        if path == "/api/notifications/send":
            session = self.current_session()
            assignment = self.get_assignment()
            if not session and not assignment:
                return self.send_json(HTTPStatus.UNAUTHORIZED, {"error": "Đăng nhập hoặc mở bài nộp trước khi gửi email."})
            task_id = str(body.get("task_id", "")).strip()
            task = self.get_task(task_id)
            if not task:
                return self.send_json(HTTPStatus.BAD_REQUEST, {"error": "Không tìm thấy công việc để gửi thông báo."})
            recipient = normalize(body.get("email"))
            expected_owner_email = normalize(task.get("ownerEmail"))
            if recipient.lower() != expected_owner_email.lower():
                member = next((item for item in get_group_data()["members"]
                               if item.get("name", "").strip().lower() == str(task.get("owner", "")).strip().lower()), None)
                expected_owner_email = normalize(member.get("email") if member else "")
                if recipient.lower() != expected_owner_email.lower():
                    return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Chỉ được gửi mail cho người tạo công việc."})
            sent, error = send_email(
                recipient,
                normalize(body.get("title")) or "[Bài tập nhóm] Có bài mới nộp",
                normalize(body.get("body")) or "Người nộp vừa lưu bài.",
                session.get("email") if session else None
            )
            if not sent:
                return self.send_json(HTTPStatus.BAD_REQUEST, {"error": error})
            return self.send_json(HTTPStatus.OK, {"ok": True, "sent_to": recipient})

        if path == "/api/creators/request":
            session = self.current_session()
            if not session:
                return self.send_json(HTTPStatus.UNAUTHORIZED, {"error": "Đăng nhập trước."})
            data = get_group_data()
            email = str(session.get("email", "")).lower()
            if email:
                data.setdefault("creator_requests", [])
                if email not in data["creator_requests"]:
                    data["creator_requests"].append(email)
                save_group_data(data)
            return self.send_json(HTTPStatus.OK, {"ok": True})

        if path == "/api/creators/approve":
            session = self.current_session()
            if not session or session.get("role") != "creator":
                return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Chỉ người tạo chính mới duyệt."})
            email = normalize(body.get("email")).lower()
            data = get_group_data()
            data.setdefault("creator_emails", [])
            if email not in [str(item).lower() for item in data["creator_emails"]]:
                data["creator_emails"].append(email)
            data["creator_requests"] = [item for item in data.get("creator_requests", []) if str(item).lower() != email]
            save_group_data(data)
            return self.send_json(HTTPStatus.OK, {"ok": True})

        if path == "/api/roster/import":
            session = self.current_session()
            if not session or session.get("role") != "creator":
                return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Chỉ người tạo mới nhập danh sách."})
            name = safe_name(body.get("name"))
            content = body.get("content")
            roster_dir = BASE_DIR / "roster_files"
            roster_dir.mkdir(exist_ok=True)
            if not isinstance(content, str):
                return self.send_json(HTTPStatus.BAD_REQUEST, {"error": "Nội dung danh sách không hợp lệ."})
            (roster_dir / name).write_text(content, encoding="utf-8")
            return self.send_json(HTTPStatus.OK, {"ok": True})

        if path == "/api/upload":
            return self.send_json(HTTPStatus.METHOD_NOT_ALLOWED, {"error": "Dùng POST riêng cho tải file."})

        self.send_json(HTTPStatus.NOT_FOUND, {"error": "Không tìm thấy API."})

    def do_PUT(self):
        path = urlparse(self.path).path
        if path != "/api/submission":
            return self.send_json(HTTPStatus.NOT_FOUND, {"error": "Không tìm thấy API."})
        body = self.read_json()
        if body is not None:
            pass
        query = parse_qs(urlparse(self.path).query)
        task_id = (query.get("task_id") or [""])[0]
        file_name = (query.get("file") or [""])[0]
        task = self.get_task(task_id)
        if not task or not self.can_access_task_submissions(task):
            return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Không có quyền lưu file này."})
        owner_dir = UPLOAD_DIR / member_owner_directory(task) / task_id
        target = owner_dir / file_name
        if not target.is_file():
            return self.send_json(HTTPStatus.NOT_FOUND, {"error": "Không tìm thấy file bài nộp."})
        data = get_group_data()
        for data_task in data["tasks"]:
            if data_task["id"] == task_id:
                data_task.setdefault("savedSubmissionFiles", {})[file_name] = True
                save_group_data(data)
                break
        self.send_json(HTTPStatus.OK, {"ok": True, "saved": True})

    def do_DELETE(self):
        path = urlparse(self.path).path
        if path == "/api/roster/files":
            session = self.current_session()
            if not session or session.get("role") != "creator":
                return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Chỉ người tạo mới xóa danh sách."})
            query = parse_qs(urlparse(self.path).query)
            name = safe_name((query.get("name") or [""])[0])
            target = BASE_DIR / "roster_files" / name
            if target.is_file():
                target.unlink()
            return self.send_json(HTTPStatus.OK, {"ok": True})
        if path != "/api/submission":
            return self.send_json(HTTPStatus.NOT_FOUND, {"error": "Không tìm thấy API."})
        query = parse_qs(urlparse(self.path).query)
        task_id = (query.get("task_id") or [""])[0]
        file_name = (query.get("file") or [""])[0]
        task = self.get_task(task_id)
        if not task or not self.can_access_task_submissions(task):
            return self.send_json(HTTPStatus.FORBIDDEN, {"error": "Không có quyền xóa file này."})
        target = UPLOAD_DIR / member_owner_directory(task) / task_id / file_name
        if target.is_file():
            target.unlink()
        return self.send_json(HTTPStatus.OK, {"ok": True})

    def do_POST_upload(self):
        pass


def run():
    UPLOAD_DIR.mkdir(parents=True, exist_ok=True)
    server = ThreadingHTTPServer(("127.0.0.1", 8000), Handler)
    print("Máy chủ đang chạy tại http://127.0.0.1:8000")
    server.serve_forever()


if __name__ == "__main__":
    import server6
    server6.main()
