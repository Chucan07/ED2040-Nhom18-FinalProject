from datetime import datetime
from datetime import time as datetime_time
from collections import defaultdict, deque
import csv
from email.message import EmailMessage
from email.utils import formataddr
from hashlib import sha256
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import hmac
import ipaddress
import io
import json
import os
from pathlib import Path
import re
import shutil
import secrets
import smtplib
import ssl
import threading
import time
import unicodedata
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from urllib.parse import parse_qs, quote, unquote, urlsplit


ROOT = Path(__file__).resolve().parent
UPLOAD_ROOT = ROOT / "nop_bai"
ROSTER_UPLOAD_ROOT = ROOT / "danh_sach_lop"
EMAIL_SCHEDULES_FILE = ROOT / "email_schedules.json"
GROUP_DATA_FILE = ROOT / "group_data.json"
EMAIL_CONFIG_FILE = Path.home() / ".config" / "bai_tap_nhom" / "email.json"
LEGACY_SCHEDULES_FILE = ROOT / "push_schedules.json"
MAX_UPLOAD_SIZE = 25 * 1024 * 1024
SAFE_ID = re.compile(r"^[A-Za-z0-9_-]{1,100}$")
SAFE_ASSIGNMENT_TOKEN = re.compile(r"^[A-Za-z0-9_-]{40,60}$")
SAFE_STORED_NAME = re.compile(r"^lan-[0-9]{4}-[A-Za-z0-9._%\-]{1,220}$")
EMAIL_PATTERN = re.compile(r"^[^@\s]{1,120}@[^@\s]{1,190}\.[^@\s]{2,}$")
EMAIL_SCHEDULE_LOCK = threading.Lock()
EMAIL_RATE_LOCK = threading.Lock()
EMAIL_SEND_WINDOW_SECONDS = 60 * 60
EMAIL_SEND_LIMIT_PER_IP = 30
EMAIL_SEND_LIMIT_PER_RECIPIENT = 10
EMAIL_SEND_TIMES_BY_IP = defaultdict(deque)
EMAIL_SEND_TIMES_BY_RECIPIENT = defaultdict(deque)
GROUP_DATA_LOCK = threading.RLock()
AUTH_LOCK = threading.Lock()
AUTH_CODES = {}
AUTH_SESSIONS = {}
AUTH_CODE_TTL_SECONDS = 5 * 60
AUTH_SESSION_TTL_SECONDS = 7 * 24 * 60 * 60
AUTH_CODE_MAX_ATTEMPTS = 5
GROUP_PIN_ATTEMPT_LIMIT = 10
GROUP_PIN_ATTEMPT_WINDOW_SECONDS = 10 * 60
GROUP_PIN_ATTEMPT_LOCK = threading.Lock()
GROUP_PIN_ATTEMPTS = defaultdict(deque)
GROUP_PIN_CHALLENGES = {}
ROSTER_UPLOAD_LIMIT = 5 * 1024 * 1024
MAX_GROUP_DATA_SIZE = 4 * 1024 * 1024


def read_group_data():
    data = read_json_file(GROUP_DATA_FILE, {})
    if not isinstance(data, dict):
        raise RuntimeError("Dữ liệu nhóm trên máy chủ không hợp lệ.")
    data.setdefault("members", [])
    data.setdefault("tasks", [])
    data.setdefault("evaluations", [])
    data.setdefault("primary_creator_email", "")
    data.setdefault("creator_emails", [])
    data.setdefault("creator_requests", [])
    data.setdefault("revision", 0)
    had_projects = isinstance(data.get("projects"), list) and bool(data["projects"])
    had_legacy_roster_project = bool(str(data.get("legacy_roster_project_id", "")).strip())
    migrate_projects(data)
    if not had_legacy_roster_project and data.get("projects"):
        data["legacy_roster_project_id"] = str(data["projects"][0]["id"])
    if not had_projects or not had_legacy_roster_project:
        write_group_data(data)
    return data


def create_group_pin(previous_pin=""):
    while True:
        pin = "%06d" % secrets.randbelow(1000000)
        if pin != previous_pin:
            return pin


def create_unique_group_pin(data, previous_pin=""):
    used_pins = {
        str(project.get("pin", "")).strip()
        for project in data.get("projects", [])
        if isinstance(project, dict)
    }
    while True:
        pin = create_group_pin(previous_pin)
        if pin not in used_pins:
            return pin


def migrate_projects(data):
    projects = data.get("projects")
    if not isinstance(projects, list):
        projects = []
    if not projects:
        old_pin = str(data.get("join_pin", "")).strip()
        if not re.fullmatch(r"[0-9]{6}", old_pin):
            old_pin = create_group_pin()
        default_id = "project-" + secrets.token_hex(8)
        projects = [{
            "id": default_id,
            "name": "Dự án chính",
            "pin": old_pin,
            "creator_email": str(data.get("primary_creator_email", "")).strip().lower(),
            "created_at": datetime.now().astimezone().isoformat(timespec="seconds"),
        }]
        data["projects"] = projects
        data["active_project_id"] = default_id
        data["join_pin"] = old_pin
        for task in data.get("tasks", []):
            if isinstance(task, dict) and not task.get("projectId"):
                task["projectId"] = default_id
        for evaluation in data.get("evaluations", []):
            if isinstance(evaluation, dict) and not evaluation.get("projectId"):
                evaluation["projectId"] = default_id
        for member in data.get("members", []):
            if isinstance(member, dict) and not member.get("projectId"):
                member["projectId"] = default_id
    else:
        if not data.get("active_project_id"):
            data["active_project_id"] = projects[0]["id"]
    data["projects"] = [
        project for project in projects
        if isinstance(project, dict)
        and SAFE_ID.fullmatch(str(project.get("id", "")))
        and str(project.get("name", "")).strip()
    ]
    if not data["projects"]:
        return
    used_pins = set()
    for project in data["projects"]:
        pin = str(project.get("pin", "")).strip()
        if not re.fullmatch(r"[0-9]{6}", pin) or pin in used_pins:
            pin = create_group_pin()
            while pin in used_pins:
                pin = create_group_pin()
            project["pin"] = pin
        used_pins.add(pin)
    project_ids = {project["id"] for project in data["projects"]}
    active_project_id = str(data.get("active_project_id", ""))
    if active_project_id not in project_ids:
        data["active_project_id"] = data["projects"][0]["id"]
    legacy_project_id = str(data["projects"][0]["id"])
    for member in data.get("members", []):
        if isinstance(member, dict) and not str(member.get("projectId", "")).strip():
            member["projectId"] = legacy_project_id
    for task in data.get("tasks", []):
        if isinstance(task, dict) and not str(task.get("projectId", "")).strip():
            task["projectId"] = legacy_project_id
    for evaluation in data.get("evaluations", []):
        if isinstance(evaluation, dict) and not str(evaluation.get("projectId", "")).strip():
            evaluation["projectId"] = legacy_project_id
    active_project = next(
        (project for project in data["projects"] if project["id"] == data["active_project_id"]),
        None,
    )
    if active_project:
        project_pin = str(active_project.get("pin", "")).strip()
        if not re.fullmatch(r"[0-9]{6}", project_pin):
            project_pin = create_group_pin()
            active_project["pin"] = project_pin
        data["join_pin"] = project_pin


def allow_group_pin_attempt(client_ip, now=None):
    current_time = time.time() if now is None else now
    cutoff = current_time - GROUP_PIN_ATTEMPT_WINDOW_SECONDS
    with GROUP_PIN_ATTEMPT_LOCK:
        for key in list(GROUP_PIN_ATTEMPTS):
            attempts = GROUP_PIN_ATTEMPTS[key]
            while attempts and attempts[0] <= cutoff:
                attempts.popleft()
            if not attempts:
                del GROUP_PIN_ATTEMPTS[key]
        attempts = GROUP_PIN_ATTEMPTS[client_ip]
        if len(attempts) >= GROUP_PIN_ATTEMPT_LIMIT:
            return False
        attempts.append(current_time)
        return True


def clear_group_pin_attempts(client_ip):
    with GROUP_PIN_ATTEMPT_LOCK:
        GROUP_PIN_ATTEMPTS.pop(client_ip, None)


def write_group_data(data):
    write_json_file(GROUP_DATA_FILE, data)


def get_session_user(handler):
    cookie_header = handler.headers.get("Cookie", "")
    token = ""
    for part in cookie_header.split(";"):
        key, separator, value = part.strip().partition("=")
        if separator and key == "group_session":
            token = value
            break
    if not token:
        return None
    with AUTH_LOCK:
        session = AUTH_SESSIONS.get(token)
        if not session:
            return None
        if session["expires_at"] <= time.time():
            del AUTH_SESSIONS[token]
            return None
        user = dict(session)
    if "active_project_id" not in user:
        with GROUP_DATA_LOCK:
            active_project_id = str(read_group_data().get("active_project_id", "")).strip()
        user["active_project_id"] = active_project_id
    with GROUP_DATA_LOCK:
        group_data = read_group_data()
    if user.get("role") == "group_pin_member":
        active_project_id = str(user.get("active_project_id") or "").strip()
        project = next((
            item for item in group_data.get("projects", [])
            if isinstance(item, dict) and str(item.get("id", "")) == active_project_id
        ), None)
        if not project:
            return None
        project_pin = str(project.get("pin", "")).strip()
        if not hmac.compare_digest(
            str(user.get("join_pin", "")),
            project_pin,
        ):
            return None
        member = next((
            item for item in group_data.get("members", [])
            if isinstance(item, dict)
            and str(item.get("projectId", active_project_id)) == active_project_id
            and str(item.get("email", "")).casefold() == user["email"].casefold()
        ), None)
        if not member:
            return None
        user["name"] = str(member.get("name", user["name"]))
        user["role"] = "member"
        user["group_pin_access"] = True
        user["is_primary_creator"] = False
        return user
    email = str(user["email"]).casefold()
    active_project_id = str(
        user.get("active_project_id") or group_data.get("active_project_id", "")
    ).strip()
    active_project = next((
        project for project in group_data.get("projects", [])
        if isinstance(project, dict)
        and str(project.get("id", "")) == active_project_id
    ), None)
    project_owner = str(active_project.get("creator_email", "")).casefold() if active_project else ""
    is_primary_creator = email == str(group_data.get("primary_creator_email", "")).casefold()
    if active_project and (
        project_owner == email
        or (is_primary_creator and not project_owner)
    ):
        user["role"] = "creator"
        user["is_primary_creator"] = is_primary_creator
        user["active_project_id"] = active_project_id
        user["name"] = get_project_creator_name(
            active_project,
            group_data.get("members", []),
            user["name"],
        )
        group_data["members"] = [
            member for member in group_data.get("members", [])
            if isinstance(member, dict)
            and str(member.get("projectId", active_project_id)) == active_project_id
        ]
        group_data["tasks"] = [
            task for task in group_data.get("tasks", [])
            if isinstance(task, dict)
            and str(task.get("projectId", active_project_id)) == active_project_id
        ]
        task_ids = {task.get("id") for task in group_data["tasks"]}
        group_data["evaluations"] = [
            evaluation for evaluation in group_data.get("evaluations", [])
            if isinstance(evaluation, dict)
            and (
                str(evaluation.get("projectId", active_project_id)) == active_project_id
                or evaluation.get("taskId") in task_ids
            )
        ]
    else:
        member = next((
            item for item in group_data.get("members", [])
            if isinstance(item, dict)
            and str(item.get("email", "")).casefold() == email
            and (
                not active_project_id
                or str(item.get("projectId", active_project_id)) == active_project_id
            )
        ), None)
        if not member:
            return None
        user["name"] = str(member.get("name", user["name"]))
        user["role"] = "member"
        user["is_primary_creator"] = False
    return user


def is_creator(user):
    return bool(user and user.get("role") == "creator")


def get_project_creator_name(project, members, fallback=""):
    project_id = str(project.get("id", ""))
    creator_email = str(project.get("creator_email", "")).casefold()
    creator_member = next((
        member for member in members
        if creator_email
        and isinstance(member, dict)
        and str(member.get("projectId", project_id)) == project_id
        and str(member.get("email", "")).casefold() == creator_email
    ), None)
    return (
        str(project.get("creator_name", "")).strip()
        or (str(creator_member.get("name", "")).strip() if creator_member else "")
        or str(fallback).strip()
        or "Người quản lý"
    )


def is_loopback_request(handler):
    try:
        return ipaddress.ip_address(handler.client_address[0]).is_loopback
    except ValueError:
        return False


def user_can_access_task(user, task_id, owner):
    if not user:
        return False
    with GROUP_DATA_LOCK:
        group_data = read_group_data()
    active_project_id = str(user.get("active_project_id", "")).strip()
    project_tasks = [
        task for task in group_data.get("tasks", [])
        if isinstance(task, dict)
        and str(task.get("projectId", active_project_id)) == active_project_id
    ]
    if is_creator(user):
        return any(
            task.get("id") == task_id
            and str(task.get("owner", "")).casefold() == owner.casefold()
            for task in project_tasks
        )
    members = [
        member for member in group_data.get("members", [])
        if isinstance(member, dict)
        and str(member.get("projectId", active_project_id)) == active_project_id
        and str(member.get("email", "")).casefold() == user["email"].casefold()
    ]
    member_names = {str(member.get("name", "")).casefold() for member in members}
    if owner.casefold() not in member_names:
        return False
    return any(
        isinstance(task, dict)
        and task.get("id") == task_id
        and str(task.get("owner", "")).casefold() == owner.casefold()
        and (
            str(task.get("ownerEmail", "")).casefold() == user["email"]
            or (
                not task.get("ownerEmail")
                and len([
                    member for member in group_data.get("members", [])
                    if isinstance(member, dict)
                    and str(member.get("projectId", active_project_id)) == active_project_id
                    and str(member.get("name", "")).casefold() == owner.casefold()
                ]) == 1
            )
        )
        for task in group_data.get("tasks", [])
    )


def get_shared_assignment(handler, task_id):
    user = get_session_user(handler)
    if (
        user and user.get("group_pin_access")
        and SAFE_ID.fullmatch(task_id)
    ):
        with GROUP_DATA_LOCK:
            group_data = read_group_data()
        task = next((
            item for item in group_data.get("tasks", [])
            if isinstance(item, dict)
            and item.get("id") == task_id
            and user_can_access_task(user, task_id, str(item.get("owner", "")))
        ), None)
        if task:
            return task, [
                evaluation for evaluation in group_data.get("evaluations", [])
                if isinstance(evaluation, dict) and evaluation.get("taskId") == task_id
            ]
    token = handler.headers.get("X-Assignment-Token", "")
    if not SAFE_ID.fullmatch(task_id) or not SAFE_ASSIGNMENT_TOKEN.fullmatch(token):
        return None
    with GROUP_DATA_LOCK:
        group_data = read_group_data()
    for task in group_data.get("tasks", []):
        if (
            isinstance(task, dict)
            and task.get("id") == task_id
            and isinstance(task.get("shareToken"), str)
            and hmac.compare_digest(task["shareToken"], token)
        ):
            return task, [
                evaluation for evaluation in group_data.get("evaluations", [])
                if isinstance(evaluation, dict) and evaluation.get("taskId") == task_id
            ]
    return None


def has_task_access(handler, user, task_id, owner):
    if user and user_can_access_task(user, task_id, owner):
        return True
    assignment = get_shared_assignment(handler, task_id)
    return bool(
        assignment
        and str(assignment[0].get("owner", "")).casefold() == owner.casefold()
    )


def verify_member_update(current_data, submitted_data, user):
    if not isinstance(submitted_data, dict):
        return None
    for key in ("members", "tasks", "evaluations"):
        if not isinstance(submitted_data.get(key), list):
            return None
    member_records = [
        member for member in current_data.get("members", [])
        if isinstance(member, dict) and str(member.get("email", "")).casefold() == user["email"]
    ]
    if submitted_data["members"] != member_records:
        return None
    member_names = {str(member.get("name", "")).casefold() for member in member_records}
    owned_task_ids = {
        task.get("id")
        for task in current_data.get("tasks", [])
        if isinstance(task, dict)
        and (
            str(task.get("ownerEmail", "")).casefold() == user["email"]
            or (
                not task.get("ownerEmail")
                and str(task.get("owner", "")).casefold() in member_names
            )
        )
    }
    owned_evaluations = [
        evaluation for evaluation in current_data.get("evaluations", [])
        if isinstance(evaluation, dict) and evaluation.get("taskId") in owned_task_ids
    ]
    if submitted_data["evaluations"] != owned_evaluations:
        return None
    old_tasks = {task.get("id"): task for task in current_data.get("tasks", []) if isinstance(task, dict)}
    new_tasks = {task.get("id"): task for task in submitted_data["tasks"] if isinstance(task, dict)}
    if (
        len(new_tasks) != len(submitted_data["tasks"])
        or not new_tasks.keys() <= owned_task_ids
        or not member_records
    ):
        return None
    permitted_fields = {"progress", "submissions", "linkSubmissions", "reviewStatus"}
    updates = {}
    for task_id, new_task in new_tasks.items():
        old_task = old_tasks.get(task_id)
        if old_task is None:
            return None
        new_task = new_tasks[task_id]
        old_copy = dict(old_task)
        new_copy = dict(new_task)
        for field in permitted_fields:
            old_copy.pop(field, None)
            new_copy.pop(field, None)
        if old_copy != new_copy:
            return None
        if new_task.get("progress", old_task.get("progress", 0)) not in (0, 50, 100, "0", "50", "100"):
            return None
        try:
            directory = get_storage_directory(
                task_id,
                str(old_task.get("owner", "")),
            )
            expected_submissions = (
                get_submissions(
                    directory,
                    str(old_task.get("deadline", "")),
                    str(old_task.get("deadlineTime", "")),
                )
                if directory.exists()
                else []
            )
        except ValueError:
            return None
        if new_task.get("submissions", []) != expected_submissions:
            return None
        link_submissions = new_task.get("linkSubmissions", [])
        if not isinstance(link_submissions, list) or len(link_submissions) > 9999:
            return None
        seen_attempts = set()
        for submission in link_submissions:
            if not isinstance(submission, dict):
                return None
            attempt = submission.get("attempt")
            url = str(submission.get("url", ""))
            submitted_at = str(submission.get("submitted_at", ""))
            try:
                parsed_url = urlsplit(url)
                datetime.fromisoformat(submitted_at.replace("Z", "+00:00"))
            except ValueError:
                return None
            if (
                not isinstance(attempt, int)
                or not 1 <= attempt <= 9999
                or attempt in seen_attempts
                or parsed_url.scheme not in ("http", "https")
                or not parsed_url.netloc
                or submission.get("saved") not in (True, False)
                or not isinstance(submission.get("late"), bool)
            ):
                return None
            seen_attempts.add(attempt)
        if new_task.get("reviewStatus", old_task.get("reviewStatus")) not in (
            old_task.get("reviewStatus", "pending"),
            "pending",
        ):
            return None
        if old_task.get("reviewStatus") == "approved" and new_task.get("reviewStatus") != "approved":
            return None
        updates[task_id] = new_task
    return updates


def normalize_roster_rows(rows):
    members_by_email = {}
    names_by_key = {}
    for name, email in rows:
        clean_name = " ".join(str(name).split())[:80]
        clean_email = str(email).strip().lower()
        if not clean_name or not EMAIL_PATTERN.fullmatch(clean_email):
            continue
        previous = members_by_email.get(clean_email)
        members_by_email[clean_email] = {
            "name": clean_name,
            "email": clean_email,
            "points": None,
        }
        if previous and previous["name"] != clean_name:
            raise ValueError("Một email trong danh sách đang gắn với nhiều tên khác nhau.")
        name_key = clean_name.casefold()
        previous_email = names_by_key.get(name_key)
        if previous_email and previous_email != clean_email:
            raise ValueError("Mỗi thành viên cần có tên riêng biệt để gán đúng công việc.")
        names_by_key[name_key] = clean_email
    return list(members_by_email.values())


def parse_xlsx_roster(file_bytes):
    namespace = {"a": "http://schemas.openxmlformats.org/spreadsheetml/2006/main"}
    try:
        with zipfile.ZipFile(io.BytesIO(file_bytes)) as archive:
            shared_strings = []
            if "xl/sharedStrings.xml" in archive.namelist():
                root = ET.fromstring(archive.read("xl/sharedStrings.xml"))
                for item in root.findall("a:si", namespace):
                    shared_strings.append("".join(
                        text.text or "" for text in item.findall(".//a:t", namespace)
                    ))
            sheet_names = sorted(
                name for name in archive.namelist()
                if re.fullmatch(r"xl/worksheets/sheet[0-9]+\.xml", name)
            )
            if not sheet_names:
                raise ValueError("Tệp Excel không có trang tính.")
            root = ET.fromstring(archive.read(sheet_names[0]))
    except (OSError, zipfile.BadZipFile, ET.ParseError, KeyError) as error:
        raise ValueError("Không đọc được tệp .xlsx.") from error

    rows = []
    for row in root.findall(".//a:sheetData/a:row", namespace):
        values = {}
        for cell in row.findall("a:c", namespace):
            reference = cell.get("r", "")
            column = re.match(r"[A-Z]+", reference)
            if not column:
                continue
            value_node = cell.find("a:v", namespace)
            value = value_node.text if value_node is not None else ""
            if cell.get("t") == "s" and value.isdecimal():
                value = shared_strings[int(value)]
            elif cell.get("t") == "inlineStr":
                value = "".join(text.text or "" for text in cell.findall(".//a:t", namespace))
            values[column.group(0)] = value
        if values:
            rows.append(values)
    if len(rows) < 2:
        raise ValueError("Bảng Excel cần có dòng tiêu đề và ít nhất một thành viên.")
    return rows


def column_index_from_reference(reference):
    letters = re.match(r"[A-Z]+", reference or "")
    if not letters:
        return None
    result = 0
    for character in letters.group(0):
        result = result * 26 + ord(character) - ord("A") + 1
    return result - 1


def roster_header_type(value):
    normalized = unicodedata.normalize("NFKD", unicodedata.normalize("NFKC", value))
    normalized = "".join(
        character for character in normalized
        if not unicodedata.combining(character)
    ).casefold().replace("đ", "d")
    key = "".join(character for character in normalized if character.isalnum())
    name_headers = (
        "name",
        "fullname",
        "studentname",
        "hovaten",
        "hovatenhocsinh",
        "hoten",
        "hotenhocsinh",
        "hotensinhvien",
        "tenthanhvien",
        "ten",
        "tensinhvien",
        "tenhocsinh",
        "hotennguoinop",
    )
    email_headers = (
        "email",
        "gmail",
        "emailaddress",
        "gmailaddress",
        "diachiemail",
        "diachigmail",
        "diachinguoinop",
        "emailnguoinop",
        "gmailnguoinop",
    )
    if key in name_headers:
        return "name"
    if key in email_headers:
        return "email"
    return None


def roster_from_xlsx(file_bytes):
    rows = parse_xlsx_roster(file_bytes)
    header_row_index = None
    name_column = None
    email_column = None
    for row_index, row in enumerate(rows[:10]):
        candidate_name_column = None
        candidate_email_column = None
        for column, value in row.items():
            header_type = roster_header_type(value)
            if header_type == "name":
                candidate_name_column = column
            elif header_type == "email":
                candidate_email_column = column
        if candidate_name_column and candidate_email_column:
            header_row_index = row_index
            name_column = candidate_name_column
            email_column = candidate_email_column
            break
    if header_row_index is None or not name_column or not email_column:
        raise ValueError(
            "Không tìm thấy hàng tiêu đề Tên/Họ tên và Email/Gmail trong 10 dòng đầu của trang tính đầu tiên."
        )
    raw_members = [
        (row.get(name_column, ""), row.get(email_column, ""))
        for row in rows[header_row_index + 1:]
    ]
    return normalize_roster_rows(raw_members)


def roster_from_csv(file_bytes):
    try:
        try:
            text = file_bytes.decode("utf-8-sig")
        except UnicodeDecodeError:
            text = file_bytes.decode("cp1258")
        sample = text[:8192]
        try:
            delimiter = csv.Sniffer().sniff(sample, delimiters=",;\t").delimiter
        except csv.Error:
            delimiter = max((",", ";", "\t"), key=sample.count)
        rows = list(csv.reader(io.StringIO(text, newline=""), delimiter=delimiter))
    except (UnicodeDecodeError, csv.Error) as error:
        raise ValueError("Không đọc được CSV. Hãy lưu tệp ở dạng UTF-8 và dùng dấu phẩy, chấm phẩy hoặc tab để ngăn cột.") from error
    header_row_index = None
    name_index = None
    email_index = None
    for row_index, row in enumerate(rows[:10]):
        candidate_name_index = None
        candidate_email_index = None
        for index, value in enumerate(row):
            header_type = roster_header_type(value)
            if header_type == "name":
                candidate_name_index = index
            elif header_type == "email":
                candidate_email_index = index
        if candidate_name_index is not None and candidate_email_index is not None:
            header_row_index = row_index
            name_index = candidate_name_index
            email_index = candidate_email_index
            break
    if header_row_index is None or name_index is None or email_index is None:
        raise ValueError(
            "Không tìm thấy hàng tiêu đề Tên/Họ tên và Email/Gmail trong 10 dòng đầu của CSV."
        )
    raw_members = [
        (
            row[name_index] if name_index < len(row) else "",
            row[email_index] if email_index < len(row) else "",
        )
        for row in rows[header_row_index + 1:]
    ]
    return normalize_roster_rows(raw_members)


def roster_from_docx(file_bytes):
    namespace = {"w": "http://schemas.openxmlformats.org/wordprocessingml/2006/main"}
    try:
        with zipfile.ZipFile(io.BytesIO(file_bytes)) as archive:
            root = ET.fromstring(archive.read("word/document.xml"))
    except (OSError, zipfile.BadZipFile, ET.ParseError, KeyError) as error:
        raise ValueError("Không đọc được tệp .docx.") from error

    rows = []
    for row in root.findall(".//w:tbl/w:tr", namespace):
        cells = []
        for cell in row.findall("w:tc", namespace):
            cells.append(" ".join(
                text.text or "" for text in cell.findall(".//w:t", namespace)
            ).strip())
        if cells:
            rows.append(cells)
    for header_row_index, header_row in enumerate(rows[:10]):
        name_index = None
        email_index = None
        for index, value in enumerate(header_row):
            header_type = roster_header_type(value)
            if header_type == "name":
                name_index = index
            elif header_type == "email":
                email_index = index
        if name_index is not None and email_index is not None:
            raw_members = [
                (
                    row[name_index] if name_index < len(row) else "",
                    row[email_index] if email_index < len(row) else "",
                )
                for row in rows[header_row_index + 1:]
            ]
            members = normalize_roster_rows(raw_members)
            if members:
                return members

    body = root.find(".//w:body", namespace)
    paragraph_rows = []
    if body is not None:
        for paragraph in body.findall("w:p", namespace):
            parts = []
            for node in paragraph.iter():
                if node.tag == "{%s}t" % namespace["w"]:
                    parts.append(node.text or "")
                elif node.tag == "{%s}tab" % namespace["w"]:
                    parts.append("\t")
            text = "".join(parts).strip()
            if text:
                paragraph_rows.append(text.split("\t"))
    for header_row_index, header_row in enumerate(paragraph_rows[:10]):
        name_index = None
        email_index = None
        for index, value in enumerate(header_row):
            header_type = roster_header_type(value)
            if header_type == "name":
                name_index = index
            elif header_type == "email":
                email_index = index
        if name_index is not None and email_index is not None:
            return normalize_roster_rows(
                (
                    row[name_index] if name_index < len(row) else "",
                    row[email_index] if email_index < len(row) else "",
                )
                for row in paragraph_rows[header_row_index + 1:]
            )

    raise ValueError(
        "Không tìm thấy danh sách trong tệp Word. Hãy dùng .docx với bảng có cột "
        "Tên/Họ tên và Email/Gmail, hoặc các dòng văn bản phân tách bằng phím Tab."
    )


def read_private_email_config():
    try:
        with EMAIL_CONFIG_FILE.open("r", encoding="utf-8") as file_stream:
            config = json.load(file_stream)
    except FileNotFoundError:
        return {}
    except (OSError, json.JSONDecodeError) as error:
        raise RuntimeError("Không đọc được cấu hình email riêng tư.") from error
    if not isinstance(config, dict):
        raise RuntimeError("Cấu hình email riêng tư không hợp lệ.")
    return config


PRIVATE_EMAIL_CONFIG = read_private_email_config()
SMTP_HOST = os.environ.get(
    "SMTP_HOST",
    PRIVATE_EMAIL_CONFIG.get("SMTP_HOST", ""),
)
SMTP_PORT = int(os.environ.get(
    "SMTP_PORT",
    str(PRIVATE_EMAIL_CONFIG.get("SMTP_PORT", "587")),
))
SMTP_USERNAME = os.environ.get(
    "SMTP_USERNAME",
    PRIVATE_EMAIL_CONFIG.get("SMTP_USERNAME", ""),
)
SMTP_PASSWORD = os.environ.get(
    "SMTP_PASSWORD",
    PRIVATE_EMAIL_CONFIG.get("SMTP_PASSWORD", ""),
)
SMTP_FROM_EMAIL = os.environ.get(
    "SMTP_FROM_EMAIL",
    PRIVATE_EMAIL_CONFIG.get("SMTP_FROM_EMAIL", SMTP_USERNAME),
)
SMTP_FROM_NAME = os.environ.get(
    "SMTP_FROM_NAME",
    PRIVATE_EMAIL_CONFIG.get("SMTP_FROM_NAME", "Quản lý bài tập nhóm"),
)
SMTP_USE_SSL = os.environ.get(
    "SMTP_USE_SSL",
    str(PRIVATE_EMAIL_CONFIG.get("SMTP_USE_SSL", "")),
).lower() in ("1", "true", "yes")
RESEND_API_KEY = os.environ.get("RESEND_API_KEY", "")
RESEND_FROM_EMAIL = os.environ.get("RESEND_FROM_EMAIL", "")


def read_json_file(path, default):
    try:
        with path.open("r", encoding="utf-8") as file_stream:
            return json.load(file_stream)
    except FileNotFoundError:
        return default
    except (OSError, json.JSONDecodeError) as error:
        print("Không đọc được dữ liệu email %s: %s" % (path.name, error))
        return default


def write_json_file(path, value):
    temporary_path = path.with_suffix(path.suffix + ".tmp")
    with temporary_path.open("w", encoding="utf-8") as file_stream:
        json.dump(value, file_stream, ensure_ascii=False)
    try:
        os.chmod(temporary_path, 0o600)
    except OSError as error:
        print("Không thể giới hạn quyền file email %s: %s" % (path.name, error))
    temporary_path.replace(path)


def email_is_configured():
    if RESEND_API_KEY and EMAIL_PATTERN.fullmatch(RESEND_FROM_EMAIL):
        return True
    return bool(
        SMTP_HOST
        and 1 <= SMTP_PORT <= 65535
        and EMAIL_PATTERN.fullmatch(SMTP_FROM_EMAIL)
        and "\r" not in SMTP_FROM_NAME
        and "\n" not in SMTP_FROM_NAME
        and SMTP_USERNAME
        and SMTP_PASSWORD
    )


def get_email_provider():
    if RESEND_API_KEY and EMAIL_PATTERN.fullmatch(RESEND_FROM_EMAIL):
        return "Resend"
    if email_is_configured():
        return "SMTP"
    return ""


def request_is_same_origin(handler):
    origin = handler.headers.get("Origin", "")
    parsed_origin = urlsplit(origin)
    if parsed_origin.scheme not in ("http", "https") or not parsed_origin.netloc:
        return False
    return hmac.compare_digest(
        parsed_origin.netloc.lower(),
        handler.headers.get("Host", "").lower(),
    )


def allow_email_send(client_ip, email, now=None):
    current_time = time.time() if now is None else now
    cutoff = current_time - EMAIL_SEND_WINDOW_SECONDS
    with EMAIL_RATE_LOCK:
        for key, limit, buckets in (
            (client_ip, EMAIL_SEND_LIMIT_PER_IP, EMAIL_SEND_TIMES_BY_IP),
            (email.lower(), EMAIL_SEND_LIMIT_PER_RECIPIENT, EMAIL_SEND_TIMES_BY_RECIPIENT),
        ):
            expired_keys = [
                bucket_key
                for bucket_key, timestamps in buckets.items()
                if not timestamps or timestamps[-1] <= cutoff
            ]
            for bucket_key in expired_keys:
                del buckets[bucket_key]
            timestamps = buckets[key]
            while timestamps and timestamps[0] <= cutoff:
                timestamps.popleft()
            if len(timestamps) >= limit:
                return False
        EMAIL_SEND_TIMES_BY_IP[client_ip].append(current_time)
        EMAIL_SEND_TIMES_BY_RECIPIENT[email.lower()].append(current_time)
    return True


def format_verification_email(name, code):
    now = datetime.now().astimezone()
    weekday = VIETNAMESE_WEEKDAYS[now.weekday()] if "VIETNAMESE_WEEKDAYS" in globals() else (
        "Thứ Hai", "Thứ Ba", "Thứ Tư", "Thứ Năm", "Thứ Sáu", "Thứ Bảy", "Chủ Nhật"
    )[now.weekday()]
    date_text = now.strftime("%d/%m/%Y")
    body = (
        "Gửi %s,\n\n"
        "Hệ thống xin gửi mã xác minh để hoàn tất yêu cầu đăng nhập vào tài khoản Quản lý bài tập nhóm của bạn.\n\n"
        "📅 Ngày: %s, %s\n"
        "🔐 Mã xác minh (PIN): %s\n"
        "⚠️ Lưu ý bảo mật:\n"
        "  • Thời hạn: Mã này chỉ có hiệu lực trong vòng 5 phút kể từ thời điểm hệ thống gửi thông báo.\n"
        "  • Bảo mật: Tuyệt đối không chia sẻ mã xác minh này cho bất kỳ ai để đảm bảo an toàn cho tài khoản của bạn.\n\n"
        "Nếu bạn không thực hiện yêu cầu đăng nhập này, vui lòng bỏ qua email hoặc kiểm tra lại trạng thái bảo mật tài khoản.\n\n"
        "Trân trọng,\n"
        "Hệ thống Quản lý bài tập nhóm"
    ) % (name, weekday, date_text, code)
    return "Mã xác minh đăng nhập — Quản lý bài tập nhóm", body


def notify_submission_saved(task, submitter_name, submitter_email, submission_type, submission, deadline_at=None):
    if not email_is_configured():
        return False, "Máy chủ chưa cấu hình dịch vụ gửi email."

    owner_email = str(task.get("ownerEmail", "")).strip().lower()
    if not owner_email:
        with GROUP_DATA_LOCK:
            owner_member = next((
                item for item in read_group_data().get("members", [])
                if isinstance(item, dict)
                and str(item.get("name", "")).casefold() == str(task.get("owner", "")).casefold()
            ), None)
        owner_email = str(owner_member.get("email", "")).strip().lower() if owner_member else ""
    if not EMAIL_PATTERN.fullmatch(owner_email):
        return False, "Người quản lý công việc chưa có email hợp lệ."

    submitted_at = submission.get("submitted_at") if isinstance(submission, dict) else None
    submitted_datetime = None
    if submitted_at:
        try:
            submitted_datetime = datetime.fromisoformat(str(submitted_at).replace("Z", "+00:00"))
        except ValueError:
            submitted_datetime = datetime.now().astimezone()
    if submitted_datetime is None:
        submitted_datetime = datetime.now().astimezone()

    is_late = submission.get("late") is True if isinstance(submission, dict) else False
    submitter_label = str(submitter_name or "Người nộp").strip() or "Người nộp"
    owner_name = str(task.get("owner", "Người quản lý / Trưởng nhóm")).strip() or "Người quản lý / Trưởng nhóm"
    task_name = str(task.get("name", "Công việc")).strip() or "Công việc"
    weekday_names = (
        "Thứ Hai",
        "Thứ Ba",
        "Thứ Tư",
        "Thứ Năm",
        "Thứ Sáu",
        "Thứ Bảy",
        "Chủ Nhật",
    )
    date_label = "%s, %02d/%02d/%04d" % (
        weekday_names[submitted_datetime.weekday()],
        submitted_datetime.day,
        submitted_datetime.month,
        submitted_datetime.year,
    )

    title = "[Bài tập nhóm] %s đã nộp bài - %s" % (submitter_label, task_name)
    body = "\n".join([
        "Gửi %s," % owner_name,
        "",
        "Hệ thống xin thông báo có thành viên vừa hoàn thành và nộp bài tập nhóm trên hệ thống.",
        "",
        "Ngày: %s" % date_label,
        "",
        "Người nộp: %s" % submitter_label,
        "",
        "Hạng mục: %s" % task_name,
        "",
        "Chi tiết trạng thái:",
        "- Tình trạng: Đã nộp bài.",
        "- Ghi chú: %s đã nộp bài cho bạn. Vui lòng truy cập hệ thống để kiểm tra (check) và đánh giá nội dung." % submitter_label,
        "",
        "Nếu cần yêu cầu chỉnh sửa hoặc phản hồi lại cho thành viên, bạn có thể thao tác trực tiếp trên trang quản lý dự án.",
        "",
        "Trân trọng,",
        "",
        "Hệ thống Quản lý bài tập nhóm",
    ])

    try:
        send_email(
            owner_email,
            title,
            body,
            project_id=task.get("projectId"),
        )
        return True, None
    except RuntimeError as error:
        return False, str(error)


def get_project_class_code(project_id=None):
    with GROUP_DATA_LOCK:
        group_data = read_group_data()
        selected_project_id = str(
            project_id or group_data.get("active_project_id", "")
        ).strip()
        project = next((
            item for item in group_data.get("projects", [])
            if isinstance(item, dict)
            and str(item.get("id", "")) == selected_project_id
        ), None)
        if not project:
            raise RuntimeError("Không tìm thấy mã lớp của dự án.")
        class_code = str(project.get("pin", "")).strip()
    if not re.fullmatch(r"[0-9]{6}", class_code):
        raise RuntimeError("Mã lớp của dự án chưa được cấu hình hợp lệ.")
    return class_code


def add_class_code_to_email(body, project_id=None):
    if re.search(r"^Mã lớp(?: \(PIN nhóm\))?:", body, re.MULTILINE):
        return body
    return "%s\n\nMã lớp (PIN nhóm): %s\n" % (
        body.rstrip(),
        get_project_class_code(project_id),
    )


def send_email(email, title, body, project_id=None, include_class_code=True):
    if not email_is_configured():
        raise RuntimeError("Máy chủ chưa cấu hình dịch vụ gửi email.")
    if include_class_code:
        body = add_class_code_to_email(body, project_id)
    if RESEND_API_KEY and EMAIL_PATTERN.fullmatch(RESEND_FROM_EMAIL):
        payload = json.dumps({
            "from": "%s <%s>" % (SMTP_FROM_NAME, RESEND_FROM_EMAIL),
            "to": [email],
            "subject": title,
            "text": body,
        }).encode("utf-8")
        request = urllib.request.Request(
            "https://api.resend.com/emails",
            data=payload,
            headers={
                "Authorization": "Bearer " + RESEND_API_KEY,
                "Content-Type": "application/json",
            },
            method="POST",
        )
        try:
            with urllib.request.urlopen(request, timeout=20) as response:
                result = json.loads(response.read().decode("utf-8"))
            if not isinstance(result, dict) or not result.get("id"):
                raise RuntimeError("Dịch vụ email không xác nhận đã nhận thư.")
            return True
        except urllib.error.HTTPError as error:
            print("Resend từ chối email tới %s với HTTP %s." % (email, error.code))
            raise RuntimeError(
                "Dịch vụ email từ chối thư (HTTP %s)." % error.code
            ) from error
        except (json.JSONDecodeError, UnicodeDecodeError) as error:
            print("Resend trả về phản hồi không hợp lệ khi gửi tới %s." % email)
            raise RuntimeError("Dịch vụ email trả về phản hồi không hợp lệ.") from error
        except (urllib.error.URLError, TimeoutError, OSError) as error:
            print("Không kết nối được Resend khi gửi tới %s: %s" % (email, error))
            raise RuntimeError("Không kết nối được dịch vụ gửi email.") from error

    message = EmailMessage()
    message["From"] = formataddr((SMTP_FROM_NAME, SMTP_FROM_EMAIL))
    message["To"] = email
    message["Subject"] = title
    message.set_content(body)
    try:
        if SMTP_USE_SSL:
            with smtplib.SMTP_SSL(
                SMTP_HOST,
                SMTP_PORT,
                timeout=20,
                context=ssl.create_default_context(),
            ) as smtp:
                smtp.login(SMTP_USERNAME, SMTP_PASSWORD)
                smtp.send_message(message)
        else:
            with smtplib.SMTP(SMTP_HOST, SMTP_PORT, timeout=20) as smtp:
                smtp.ehlo()
                smtp.starttls(context=ssl.create_default_context())
                smtp.ehlo()
                smtp.login(SMTP_USERNAME, SMTP_PASSWORD)
                smtp.send_message(message)
    except (OSError, smtplib.SMTPException) as error:
        print("Không gửi được email tới %s: %s" % (email, error))
        raise RuntimeError("Máy chủ email từ chối hoặc không gửi được thư.") from error
    return True


def read_email_schedules():
    if EMAIL_SCHEDULES_FILE.exists():
        return read_json_file(EMAIL_SCHEDULES_FILE, [])
    return read_json_file(LEGACY_SCHEDULES_FILE, [])


def mark_email_reminder_sent(task_id, deadline_at, key, project_id=None):
    with EMAIL_SCHEDULE_LOCK:
        schedules = read_email_schedules()
        for schedule in schedules:
            if (
                schedule.get("id") == task_id
                and schedule.get("deadline_at") == deadline_at
                and (
                    project_id is None
                    or str(schedule.get("project_id", "")) == str(project_id)
                )
            ):
                sent = schedule.setdefault("sent", [])
                if key not in sent:
                    sent.append(key)
        write_json_file(EMAIL_SCHEDULES_FILE, schedules)


VIETNAMESE_WEEKDAYS = (
    "Thứ Hai", "Thứ Ba", "Thứ Tư", "Thứ Năm",
    "Thứ Sáu", "Thứ Bảy", "Chủ Nhật",
)


def format_deadline_email(owner, task_name, deadline_at, overdue=False):
    if deadline_at.tzinfo is None:
        deadline_at = deadline_at.astimezone()
    weekday = VIETNAMESE_WEEKDAYS[deadline_at.weekday()]
    date_text = deadline_at.strftime("%d/%m/%Y")
    if overdue:
        status = "🔴 Đã quá hạn"
        note = (
            "%s được phân công cho bạn hiện đã đến hạn nhưng hệ thống "
            "vẫn chưa ghi nhận bài nộp đúng thời gian quy định."
        ) % task_name
    else:
        status = "🟡 Sắp đến hạn"
        note = (
            "%s được phân công cho bạn đang gần đến hạn. Vui lòng hoàn thành "
            "và nộp bài đúng thời gian quy định."
        ) % task_name
    body = (
        "Gửi %s,\n\n"
        "Hệ thống xin thông báo về tình trạng nộp bài tập nhóm gần đây của bạn.\n\n"
        "📅 Ngày: %s, %s\n"
        "📚 Hạng mục: %s\n"
        "⚠️ Chi tiết trạng thái:\n"
        "  • Tình trạng: %s.\n"
        "  • Ghi chú: %s\n\n"
        "Nếu bạn đã hoàn thành hoặc cần hỗ trợ thêm về tiến độ, vui lòng liên hệ "
        "trực tiếp với nhóm trưởng để cập nhật kịp thời.\n\n"
        "Trân trọng,\n"
        "Hệ thống Quản lý bài tập nhóm"
    ) % (owner, weekday, date_text, task_name, status, note)
    title = (
        "[QUÁ HẠN] " if overdue else "[SẮP ĐẾN HẠN] "
    ) + task_name
    return title, body


def run_notification_scheduler():
    while True:
        time.sleep(30)
        if not email_is_configured():
            continue
        now = datetime.now().astimezone()
        with EMAIL_SCHEDULE_LOCK:
            schedules = read_email_schedules()
            due_notifications = []
            for schedule in schedules:
                if not isinstance(schedule, dict) or schedule.get("completed"):
                    continue
                email = str(schedule.get("email", "")).lower()
                if not EMAIL_PATTERN.fullmatch(email):
                    continue
                try:
                    deadline_text = str(schedule["deadline_at"])
                    if deadline_text.endswith("Z"):
                        deadline_text = deadline_text[:-1] + "+00:00"
                    deadline_at = datetime.fromisoformat(deadline_text)
                except (KeyError, TypeError, ValueError):
                    continue
                sent = schedule.setdefault("sent", [])
                if not isinstance(sent, list):
                    sent = schedule["sent"] = []
                reminder_key = schedule.get("id", "") + ":" + schedule.get("deadline_at", "")
                if schedule.get("has_on_time_submission"):
                    continue
                for event, trigger_at, overdue in (
                    ("tomorrow", deadline_at.timestamp() - 24 * 60 * 60, False),
                    ("overdue", deadline_at.timestamp() + 60, True),
                ):
                    key = reminder_key + ":" + event
                    if event == "tomorrow" and now.timestamp() >= deadline_at.timestamp():
                        continue
                    if key + ":email" not in sent and now.timestamp() >= trigger_at:
                        title, body = format_deadline_email(
                            schedule.get("owner", "Thành viên"),
                            schedule.get("task_name", "Công việc"),
                            deadline_at,
                            overdue,
                        )
                        due_notifications.append((
                            email,
                            title,
                            body,
                            schedule["id"],
                            schedule["deadline_at"],
                            key,
                            schedule.get("project_id"),
                        ))
        for email, title, body, task_id, deadline_at, key, project_id in due_notifications:
            try:
                send_email(
                    email,
                    title,
                    body,
                    project_id=project_id,
                )
                mark_email_reminder_sent(
                    task_id,
                    deadline_at,
                    key + ":email",
                    project_id,
                )
            except RuntimeError as error:
                print("Không gửi được email nhắc tới %s: %s" % (email, error))


def send_json(handler, status, value):
    body = json.dumps(value, ensure_ascii=False).encode("utf-8")
    handler.send_response(status)
    handler.send_header("Content-Type", "application/json; charset=utf-8")
    handler.send_header("Content-Length", str(len(body)))
    handler.send_header("Cache-Control", "no-store")
    handler.end_headers()
    handler.wfile.write(body)


def read_request_json(handler, limit=256 * 1024):
    try:
        content_length = int(handler.headers.get("Content-Length", "0"))
    except ValueError as error:
        raise ValueError("Kích thước dữ liệu không hợp lệ.") from error
    if content_length <= 0 or content_length > limit:
        raise ValueError("Dữ liệu yêu cầu vượt quá giới hạn.")
    try:
        payload = json.loads(handler.rfile.read(content_length).decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ValueError("Dữ liệu JSON không hợp lệ.") from error
    if not isinstance(payload, dict):
        raise ValueError("Dữ liệu yêu cầu phải là một đối tượng JSON.")
    return payload


def parse_deadline(deadline, deadline_time=""):
    try:
        deadline_date = datetime.strptime(deadline, "%Y-%m-%d").date()
        due_time = (
            datetime.strptime(deadline_time, "%H:%M").time()
            if deadline_time
            else datetime_time(23, 59)
        )
    except ValueError as error:
        raise ValueError("Ngày hoặc giờ hạn nộp không hợp lệ.") from error
    return datetime.combine(deadline_date, due_time).astimezone()


def get_storage_directory(task_id, owner):
    if not SAFE_ID.fullmatch(task_id) or not owner.strip() or len(owner) > 80:
        raise ValueError("Thông tin công việc hoặc thành viên không hợp lệ.")
    owner_name = unicodedata.normalize("NFKC", owner.strip())
    owner_folder = "".join(
        character if character.isalnum() or character in "-_" else "_"
        for character in owner_name
    ).strip("_")[:60]
    owner_folder = owner_folder or "thanh_vien"
    owner_key = sha256(owner.strip().casefold().encode("utf-8")).hexdigest()[:8]
    directory = (UPLOAD_ROOT / (owner_folder + "-" + owner_key) / task_id).resolve()
    if not directory.is_relative_to(UPLOAD_ROOT.resolve()):
        raise ValueError("Đường dẫn lưu bài không hợp lệ.")
    return directory


def get_pending_marker(directory, stored_name):
    return directory / (".pending-" + stored_name)


def get_submissions(directory, deadline, deadline_time=""):
    deadline_at = parse_deadline(deadline, deadline_time)
    files = []
    for path in directory.iterdir():
        if path.is_symlink() or not path.is_file() or not SAFE_STORED_NAME.fullmatch(path.name):
            continue
        prefix, original_name = path.name.split("-", 2)[1:]
        submitted_at = datetime.fromtimestamp(path.stat().st_mtime).astimezone()
        files.append({
            "attempt": int(prefix),
            "stored_name": path.name,
            "original_name": unquote(original_name),
            "submitted_at": submitted_at.isoformat(timespec="seconds"),
            "late": submitted_at > deadline_at,
            "size": path.stat().st_size,
            "saved": not get_pending_marker(directory, path.name).is_file(),
        })
    files.sort(key=lambda item: item["attempt"])
    return files


def get_roster_upload_root(user):
    project_id = str(user.get("active_project_id", "")).strip()
    if not SAFE_ID.fullmatch(project_id):
        raise ValueError("Dự án hiện tại không hợp lệ.")
    with GROUP_DATA_LOCK:
        group_data = read_group_data()
    return get_roster_upload_root_for_project(project_id, group_data)


def get_roster_upload_root_for_project(project_id, group_data):
    project_id = str(project_id).strip()
    if not SAFE_ID.fullmatch(project_id):
        raise ValueError("Dự án không hợp lệ.")
    legacy_roster_project_id = str(group_data.get("legacy_roster_project_id", ""))
    return (
        ROSTER_UPLOAD_ROOT
        if project_id == legacy_roster_project_id
        else ROSTER_UPLOAD_ROOT / project_id
    )


def get_roster_files(root=ROSTER_UPLOAD_ROOT):
    if not root.exists():
        return []
    files = []
    for path in root.iterdir():
        if path.is_symlink() or not path.is_file() or not SAFE_STORED_NAME.fullmatch(path.name):
            continue
        prefix, original_name = path.name.split("-", 2)[1:]
        files.append({
            "attempt": int(prefix),
            "stored_name": path.name,
            "original_name": unquote(original_name),
            "uploaded_at": datetime.fromtimestamp(path.stat().st_mtime).astimezone().isoformat(timespec="seconds"),
            "size": path.stat().st_size,
            "saved": not get_pending_marker(root, path.name).exists(),
        })
    files.sort(key=lambda item: item["attempt"])
    return files


def store_roster_file(file_bytes, original_name, root=ROSTER_UPLOAD_ROOT):
    base_name = original_name.replace("\\", "/").rsplit("/", 1)[-1]
    safe_name = "".join(
        character for character in base_name
        if character.isalnum() or character in "._- "
    ).strip(" .")
    if (
        not safe_name.lower().endswith((".xlsx", ".docx"))
        or len(safe_name) > 180
    ):
        raise ValueError("Chỉ nhận tên tệp .xlsx hoặc .docx hợp lệ.")
    encoded_name = quote(safe_name, safe="._-")
    if len(encoded_name) > 220:
        raise ValueError("Tên tệp sau khi mã hóa quá dài.")

    existing_files = get_roster_files(root)
    attempt = max((item["attempt"] for item in existing_files), default=0) + 1
    if attempt > 9999:
        raise ValueError("Đã đạt giới hạn 9999 tệp danh sách lớp.")
    stored_name = "lan-%04d-%s" % (attempt, encoded_name)
    file_path = root / stored_name
    pending_marker = get_pending_marker(root, stored_name)
    created_file = False
    created_marker = False
    try:
        root.mkdir(parents=True, exist_ok=True)
        os.chmod(root, 0o700)
        with file_path.open("xb") as file_stream:
            created_file = True
            file_stream.write(file_bytes)
        os.chmod(file_path, 0o600)
        with pending_marker.open("xb"):
            created_marker = True
        os.chmod(pending_marker, 0o600)
    except OSError:
        if created_file and file_path.exists() and not file_path.is_symlink():
            file_path.unlink()
        if created_marker and pending_marker.exists() and not pending_marker.is_symlink():
            pending_marker.unlink()
        raise
    return {
        "attempt": attempt,
        "stored_name": stored_name,
        "original_name": safe_name,
        "uploaded_at": datetime.fromtimestamp(file_path.stat().st_mtime).astimezone().isoformat(timespec="seconds"),
        "size": file_path.stat().st_size,
        "saved": False,
    }


def get_roster_file_path(stored_name, root=ROSTER_UPLOAD_ROOT):
    if not SAFE_STORED_NAME.fullmatch(stored_name):
        raise ValueError("Tên tệp không hợp lệ.")
    file_path = root / stored_name
    if file_path.is_symlink():
        raise ValueError("Đường dẫn tệp không hợp lệ.")
    resolved_path = file_path.resolve()
    if not resolved_path.is_relative_to(root.resolve()) or not resolved_path.is_file():
        raise FileNotFoundError("Không tìm thấy tệp danh sách lớp.")
    return resolved_path


def remove_roster_file(stored_name, root=ROSTER_UPLOAD_ROOT):
    file_path = get_roster_file_path(stored_name, root)
    pending_marker = get_pending_marker(root, stored_name)
    if pending_marker.is_symlink() or not pending_marker.is_file():
        raise PermissionError("Tệp đã được lưu cố định và không thể xóa.")
    file_path.unlink()
    pending_marker.unlink()


def save_roster_file(stored_name, root=ROSTER_UPLOAD_ROOT):
    file_path = get_roster_file_path(stored_name, root)
    pending_marker = get_pending_marker(root, stored_name)
    if pending_marker.is_symlink():
        raise ValueError("Trạng thái tệp không hợp lệ.")
    if pending_marker.is_file():
        pending_marker.unlink()
    return file_path


def clear_roster_files(root):
    if not root.exists():
        return
    for path in root.iterdir():
        stored_name = path.name
        if stored_name.startswith(".pending-"):
            stored_name = stored_name[len(".pending-"):]
        if not SAFE_STORED_NAME.fullmatch(stored_name):
            continue
        if path.is_symlink():
            raise OSError("Không thể xóa tệp danh sách liên kết không an toàn.")
        if path.is_file():
            path.unlink()


def remove_task_uploads(tasks):
    task_ids = {
        str(task.get("id", ""))
        for task in tasks
        if isinstance(task, dict) and SAFE_ID.fullmatch(str(task.get("id", "")))
    }
    if not task_ids or not UPLOAD_ROOT.exists():
        return
    for owner_directory in UPLOAD_ROOT.iterdir():
        if owner_directory.is_symlink():
            continue
        if not owner_directory.is_dir():
            continue
        for task_directory in owner_directory.iterdir():
            if task_directory.name not in task_ids:
                continue
            if task_directory.is_symlink():
                raise OSError("Không thể xóa thư mục bài nộp liên kết không an toàn.")
            if task_directory.is_dir():
                shutil.rmtree(task_directory)


class RequestHandler(BaseHTTPRequestHandler):
    server_version = "BaiTapNhomLocal/1.0"

    def log_message(self, format_string, *args):
        print("%s - %s" % (self.address_string(), format_string % args))

    def do_GET(self):
        parsed_url = urlsplit(self.path)
        if parsed_url.path == "/api/health":
            send_json(self, 200, {"ok": True})
            return

        if parsed_url.path == "/api/notifications/config":
            send_json(self, 200, {
                "enabled": email_is_configured(),
                "provider": get_email_provider(),
            })
            return

        if parsed_url.path == "/api/projects":
            user = get_session_user(self)
            if not is_creator(user):
                send_json(self, 403, {"error": "Chỉ người quản lý được quản lý dự án."})
                return
            with GROUP_DATA_LOCK:
                group_data = read_group_data()
            active_project_id = str(user.get("active_project_id") or group_data.get("active_project_id", "")).strip()
            projects = [
                {
                    "id": str(project["id"]),
                    "name": str(project.get("name", "Dự án")),
                    "pin": str(project.get("pin", project.get("join_pin", ""))),
                    "creator_email": str(project.get("creator_email", "")),
                }
                for project in group_data.get("projects", [])
                if isinstance(project, dict)
                and str(project.get("creator_email", "")).casefold() == str(user["email"]).casefold()
            ]
            send_json(self, 200, {
                "projects": projects,
                "active_project_id": active_project_id,
            })
            return

        if parsed_url.path == "/api/projects/available":
            query = parse_qs(parsed_url.query)
            email = str(query.get("email", [""])[0]).strip().lower()
            with GROUP_DATA_LOCK:
                group_data = read_group_data()
            projects = [
                {
                    "id": str(project["id"]),
                    "name": str(project.get("name", "Dự án")),
                }
                for project in group_data.get("projects", [])
                if isinstance(project, dict)
                and str(project.get("creator_email", "")).casefold() == email
            ]
            send_json(self, 200, {"projects": projects})
            return

        if parsed_url.path == "/api/auth/status":
            user = get_session_user(self)
            with GROUP_DATA_LOCK:
                group_data = read_group_data()
                active_project_id = str(
                    user.get("active_project_id") or group_data.get("active_project_id", "")
                ).strip() if user else str(group_data.get("active_project_id", "")).strip()
                active_project = next((
                    project for project in group_data.get("projects", [])
                    if isinstance(project, dict) and str(project.get("id", "")) == active_project_id
                ), None)
                active_project_pin = str(
                    active_project.get("pin", group_data.get("join_pin", ""))
                    if active_project else group_data.get("join_pin", "")
                ).strip()
                if is_creator(user) and not group_data.get("join_pin"):
                    group_data["join_pin"] = create_group_pin()
                    write_group_data(group_data)
                    active_project_pin = group_data["join_pin"]
            send_json(self, 200, {
                "authenticated": bool(user),
                "user": {
                    "name": user["name"],
                    "email": user["email"],
                    "role": user["role"],
                    "is_primary_creator": user["is_primary_creator"],
                    "group_pin_access": bool(user.get("group_pin_access")),
                    "active_project_id": active_project_id,
                    "join_pin": active_project_pin,
                } if user else None,
                "has_primary_creator": bool(group_data.get("primary_creator_email")),
                "active_project_id": active_project_id,
            })
            return

        if parsed_url.path == "/api/assignment":
            query = parse_qs(parsed_url.query)
            task_id = query.get("task_id", [""])[0]
            assignment = get_shared_assignment(self, task_id)
            if not assignment:
                send_json(self, 404, {"error": "Liên kết công việc không hợp lệ hoặc đã bị thu hồi."})
                return
            task, evaluations = assignment
            public_task = dict(task)
            public_task.pop("shareToken", None)
            send_json(self, 200, {
                "task": public_task,
                "evaluations": evaluations,
            })
            return

        if parsed_url.path == "/api/group/data":
            user = get_session_user(self)
            if not is_creator(user) and not (user and user.get("group_pin_access")):
                send_json(self, 403, {"error": "Chỉ người quản lý được xem bảng quản lý nhóm."})
                return
            with GROUP_DATA_LOCK:
                group_data = read_group_data()
            if is_creator(user):
                active_project_id = str(user.get("active_project_id") or group_data.get("active_project_id", "")).strip()
                creator_email = str(user.get("email", "")).casefold()
                owned_projects = [
                    project for project in group_data.get("projects", [])
                    if isinstance(project, dict)
                    and (
                        str(project.get("creator_email", "")).casefold() == creator_email
                        or (
                            user.get("is_primary_creator")
                            and str(project.get("id", "")) == active_project_id
                            and not str(project.get("creator_email", "")).strip()
                        )
                    )
                ]
                group_data["projects"] = owned_projects
                selected_project = next((
                    project for project in owned_projects
                    if str(project.get("id", "")) == active_project_id
                ), None)
                group_data["active_project_id"] = active_project_id
                group_data["join_pin"] = (
                    str(selected_project.get("pin", "")).strip()
                    if selected_project else ""
                )
                if not user.get("is_primary_creator"):
                    group_data["creator_emails"] = []
                    group_data["primary_creator_email"] = ""
                group_data["members"] = [
                    member for member in group_data.get("members", [])
                    if isinstance(member, dict)
                    and str(member.get("projectId", active_project_id)) == active_project_id
                ]
                group_data["tasks"] = [
                    task for task in group_data.get("tasks", [])
                    if isinstance(task, dict)
                    and str(task.get("projectId", active_project_id)) == active_project_id
                ]
                task_ids = {task.get("id") for task in group_data["tasks"]}
                group_data["evaluations"] = [
                    evaluation for evaluation in group_data.get("evaluations", [])
                    if isinstance(evaluation, dict)
                    and str(evaluation.get("projectId", active_project_id)) == active_project_id
                ]
            revision = group_data.get("revision", 0)
            is_empty = (
                not group_data["tasks"]
                and not group_data["members"]
                and not group_data.get("evaluations", [])
            )
            if is_creator(user):
                group_data.pop("creator_requests", None)
            elif user.get("group_pin_access"):
                active_project_id = str(user.get("active_project_id") or "").strip()
                group_data["projects"] = [
                    project for project in group_data.get("projects", [])
                    if isinstance(project, dict)
                    and str(project.get("id", "")) == active_project_id
                ]
                group_data["active_project_id"] = active_project_id
                group_data["members"] = [
                    member for member in group_data.get("members", [])
                    if isinstance(member, dict)
                    and str(member.get("projectId", active_project_id)) == active_project_id
                ]
                group_data["tasks"] = [
                    task for task in group_data.get("tasks", [])
                    if isinstance(task, dict)
                    and str(task.get("projectId", active_project_id)) == active_project_id
                ]
                group_data["evaluations"] = [
                    evaluation for evaluation in group_data.get("evaluations", [])
                    if isinstance(evaluation, dict)
                    and str(evaluation.get("projectId", active_project_id)) == active_project_id
                ]
                responsible = next((
                    member for member in group_data["members"]
                    if isinstance(member, dict)
                    and str(member.get("email", "")).casefold()
                    == str(group_data.get("primary_creator_email", "")).casefold()
                ), None)
                active_project = next((
                    project for project in group_data.get("projects", [])
                    if isinstance(project, dict)
                    and str(project.get("id", "")) == active_project_id
                ), None)
                if active_project:
                    responsible_name = get_project_creator_name(
                        active_project,
                        group_data["members"],
                        responsible.get("name", "") if responsible else "",
                    )
                else:
                    responsible_name = (
                        str(responsible.get("name", ""))
                        if responsible else "Người quản lý"
                    )
                group_data["projects"] = [{
                    "id": str(active_project.get("id", "")),
                    "name": str(active_project.get("name", "Dự án")),
                }] if active_project else []
                group_data.pop("creator_requests", None)
                group_data.pop("join_pin", None)
                group_data["creator_emails"] = []
                group_data["primary_creator_email"] = ""
                for member in group_data["members"]:
                    if isinstance(member, dict):
                        member.pop("joined_revision", None)
                        member.pop("email", None)
                for task in group_data["tasks"]:
                    if isinstance(task, dict):
                        task.pop("shareToken", None)
                        if str(task.get("ownerEmail", "")).casefold() != str(user["email"]).casefold():
                            task.pop("ownerEmail", None)
            else:
                member_names = {
                    str(member.get("name", "")).casefold()
                    for member in group_data["members"]
                    if isinstance(member, dict)
                    and str(member.get("email", "")).casefold() == user["email"]
                }
                group_data["tasks"] = [
                    task for task in group_data["tasks"]
                    if isinstance(task, dict)
                    and (
                        str(task.get("ownerEmail", "")).casefold() == user["email"]
                        or (
                            not task.get("ownerEmail")
                            and str(task.get("owner", "")).casefold() in member_names
                        )
                    )
                ]
                task_ids = {task.get("id") for task in group_data["tasks"]}
                group_data["members"] = [
                    member for member in group_data["members"]
                    if isinstance(member, dict) and member.get("email", "").casefold() == user["email"]
                ]
                group_data["evaluations"] = [
                    evaluation for evaluation in group_data["evaluations"]
                    if isinstance(evaluation, dict) and evaluation.get("taskId") in task_ids
                ]
                group_data["creator_emails"] = []
                group_data["primary_creator_email"] = ""
            send_json(self, 200, {
                "data": group_data,
                "revision": revision,
                "is_empty": is_empty,
                **({"responsible_name": responsible_name} if user.get("group_pin_access") else {}),
                "user": {
                    "name": user["name"],
                    "email": user["email"],
                    "role": user["role"],
                    "is_primary_creator": user["is_primary_creator"],
                },
            })
            return

        if parsed_url.path == "/api/creators/requests":
            user = get_session_user(self)
            send_json(self, 403, {"error": "Hệ thống không hỗ trợ người quản lý thứ hai."})
            return

        if parsed_url.path == "/api/roster/files":
            user = get_session_user(self)
            if not is_creator(user):
                send_json(self, 403, {"error": "Chỉ người quản lý được xem tệp danh sách lớp."})
                return
            try:
                roster_root = get_roster_upload_root(user)
            except ValueError as error:
                send_json(self, 400, {"error": str(error)})
                return
            send_json(self, 200, {"files": get_roster_files(roster_root)})
            return

        if parsed_url.path == "/api/roster/file":
            user = get_session_user(self)
            if not is_creator(user):
                send_json(self, 403, {"error": "Chỉ người quản lý được tải tệp danh sách lớp."})
                return
            stored_name = parse_qs(parsed_url.query).get("file", [""])[0]
            try:
                roster_root = get_roster_upload_root(user)
                file_path = get_roster_file_path(stored_name, roster_root)
            except ValueError as error:
                send_json(self, 400, {"error": str(error)})
                return
            except FileNotFoundError as error:
                send_json(self, 404, {"error": str(error)})
                return
            self.send_response(200)
            self.send_header("Content-Type", "application/octet-stream")
            self.send_header(
                "Content-Disposition",
                "attachment; filename*=UTF-8''" + quote(
                    unquote(stored_name.split("-", 2)[-1]),
                    safe="",
                ),
            )
            self.send_header("Content-Length", str(file_path.stat().st_size))
            self.send_header("X-Content-Type-Options", "nosniff")
            self.end_headers()
            with file_path.open("rb") as file_stream:
                shutil.copyfileobj(file_stream, self.wfile)
            return

        if parsed_url.path == "/api/submissions":
            user = get_session_user(self)
            query = parse_qs(parsed_url.query)
            task_id = query.get("task_id", [""])[0]
            owner = query.get("owner", [""])[0]
            if not has_task_access(self, user, task_id, owner):
                send_json(self, 403, {"error": "Bạn chỉ được xem bài nộp của mình."})
                return
            deadline = query.get("deadline", [""])[0]
            deadline_time = query.get("deadline_time", [""])[0]
            assignment = get_shared_assignment(self, task_id)
            if assignment:
                deadline = str(assignment[0].get("deadline", ""))
                deadline_time = str(assignment[0].get("deadlineTime") or "23:59")
            try:
                parse_deadline(deadline, deadline_time)
                directory = get_storage_directory(task_id, owner)
                files = (
                    get_submissions(directory, deadline, deadline_time)
                    if directory.exists()
                    else []
                )
            except ValueError as error:
                send_json(self, 400, {"error": str(error)})
                return
            send_json(self, 200, {"files": files})
            return

        if parsed_url.path == "/api/file":
            user = get_session_user(self)
            query = parse_qs(parsed_url.query)
            task_id = query.get("task_id", [""])[0]
            owner = query.get("owner", [""])[0]
            stored_name = query.get("file", [""])[0]
            if not has_task_access(self, user, task_id, owner):
                send_json(self, 403, {"error": "Bạn chỉ được tải bài nộp của mình."})
                return
            try:
                directory = get_storage_directory(task_id, owner)
            except ValueError as error:
                send_json(self, 400, {"error": str(error)})
                return
            if not SAFE_STORED_NAME.fullmatch(stored_name):
                send_json(self, 400, {"error": "Tên file không hợp lệ."})
                return
            file_path = (directory / stored_name).resolve()
            if not file_path.is_relative_to(directory) or not file_path.is_file():
                send_json(self, 404, {"error": "Không tìm thấy file."})
                return
            self.send_response(200)
            self.send_header("Content-Type", "application/octet-stream")
            self.send_header(
                "Content-Disposition",
                "attachment; filename*=UTF-8''" + quote(
                    unquote(stored_name.split("-", 2)[-1]),
                    safe="",
                ),
            )
            self.send_header("Content-Length", str(file_path.stat().st_size))
            self.send_header("X-Content-Type-Options", "nosniff")
            self.end_headers()
            with file_path.open("rb") as file_stream:
                shutil.copyfileobj(file_stream, self.wfile)
            return

        static_files = {
            "/": ("index.html", "text/html; charset=utf-8"),
            "/index.html": ("index.html", "text/html; charset=utf-8"),
            "/manifest.webmanifest": ("manifest.webmanifest", "application/manifest+json; charset=utf-8"),
        }
        if parsed_url.path in static_files:
            file_name, content_type = static_files[parsed_url.path]
            page_path = ROOT / file_name
            body = page_path.read_bytes()
            self.send_response(200)
            self.send_header("Content-Type", content_type)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("X-Content-Type-Options", "nosniff")
            self.end_headers()
            self.wfile.write(body)
            return

        send_json(self, 404, {"error": "Không tìm thấy trang."})

    def do_POST(self):
        path = urlsplit(self.path).path
        if path.startswith("/api/auth/") or path.startswith("/api/creators/") or path in (
            "/api/group/data",
            "/api/assignment",
            "/api/roster/import",
            "/api/projects",
            "/api/projects/select",
        ):
            if not request_is_same_origin(self):
                send_json(self, 403, {"error": "Chỉ nhận yêu cầu từ trang web này."})
                return

        if path in ("/api/projects", "/api/projects/select"):
            user = get_session_user(self)
            if not is_creator(user):
                send_json(self, 403, {"error": "Chỉ người quản lý được quản lý dự án."})
                return
            try:
                payload = read_request_json(self, 16 * 1024)
            except ValueError as error:
                send_json(self, 400, {"error": str(error)})
                return
            with GROUP_DATA_LOCK:
                group_data = read_group_data()
                projects = [
                    project for project in group_data.get("projects", [])
                    if isinstance(project, dict)
                    and str(project.get("creator_email", "")).casefold() == str(user["email"]).casefold()
                ]
                if path == "/api/projects/select":
                    project_id = str(payload.get("project_id", "")).strip()
                    selected = next((project for project in projects if project.get("id") == project_id), None)
                    if not selected:
                        send_json(self, 404, {"error": "Không tìm thấy dự án."})
                        return
                    group_data["active_project_id"] = project_id
                    write_group_data(group_data)
                    cookie_header = self.headers.get("Cookie", "")
                    with AUTH_LOCK:
                        for session_token, session in AUTH_SESSIONS.items():
                            for part in cookie_header.split(";"):
                                key, separator, value = part.strip().partition("=")
                                if separator and key == "group_session" and hmac.compare_digest(value, session_token):
                                    session["active_project_id"] = project_id
                                    break
                    send_json(self, 200, {
                        "ok": True,
                        "active_project_id": project_id,
                        "pin": str(selected.get("pin", "")).strip(),
                    })
                    return

                name = " ".join(str(payload.get("name", "")).split())[:120]
                if not name:
                    send_json(self, 400, {"error": "Nhập tên dự án."})
                    return
                existing_project_ids = {
                    str(project.get("id", ""))
                    for project in group_data.get("projects", [])
                    if isinstance(project, dict)
                }
                project_id = "project-" + secrets.token_hex(8)
                while project_id in existing_project_ids:
                    project_id = "project-" + secrets.token_hex(8)
                pin = create_unique_group_pin(group_data)
                projects.append({
                    "id": project_id,
                    "name": name,
                    "pin": pin,
                    "creator_email": str(user["email"]).lower(),
                    "creator_name": str(user.get("name", "")),
                    "created_at": datetime.now().astimezone().isoformat(timespec="seconds"),
                })
                all_projects = [
                    project for project in group_data.get("projects", [])
                    if isinstance(project, dict)
                ]
                all_projects.extend([project for project in projects if project not in all_projects])
                group_data["projects"] = all_projects
                group_data["active_project_id"] = project_id
                write_group_data(group_data)
                cookie_header = self.headers.get("Cookie", "")
                with AUTH_LOCK:
                    for session_token, session in AUTH_SESSIONS.items():
                        for part in cookie_header.split(";"):
                            key, separator, value = part.strip().partition("=")
                            if separator and key == "group_session" and hmac.compare_digest(value, session_token):
                                session["active_project_id"] = project_id
                                break
            send_json(self, 200, {
                "ok": True,
                "project": {
                    "id": project_id,
                    "name": name,
                    "pin": pin,
                    "creator_email": str(user["email"]).lower(),
                },
            })
            return

        if path == "/api/auth/join":
            try:
                payload = read_request_json(self, 16 * 1024)
            except ValueError as error:
                send_json(self, 400, {"error": str(error)})
                return
            client_ip = self.client_address[0]
            challenge_token = str(payload.get("ticket", "")).strip()
            if not challenge_token:
                pin = str(payload.get("pin", "")).strip()
                if not allow_group_pin_attempt(client_ip):
                    send_json(self, 429, {
                        "error": "Đã thử quá nhiều lần. Hãy đợi 10 phút rồi thử lại."
                    })
                    return
                with GROUP_DATA_LOCK:
                    group_data = read_group_data()
                    matching_project = next((
                        project for project in group_data.get("projects", [])
                        if isinstance(project, dict)
                        and str(project.get("pin", "")).strip() == pin
                    ), None)
                    saved_pin = str(matching_project.get("pin", "")).strip() if matching_project else ""
                    project_id = str(matching_project.get("id", "")).strip() if matching_project else ""
                if (
                    not re.fullmatch(r"[0-9]{6}", pin)
                    or not saved_pin
                    or not project_id
                ):
                    send_json(self, 401, {"error": "Mã PIN nhóm không đúng."})
                    return
                challenge_token = secrets.token_urlsafe(32)
                with AUTH_LOCK:
                    expired_challenges = [
                        key for key, value in GROUP_PIN_CHALLENGES.items()
                        if value["created_at"] + AUTH_CODE_TTL_SECONDS < time.time()
                    ]
                    for key in expired_challenges:
                        del GROUP_PIN_CHALLENGES[key]
                    GROUP_PIN_CHALLENGES[challenge_token] = {
                        "pin": saved_pin,
                        "project_id": project_id,
                        "ip": client_ip,
                        "created_at": time.time(),
                        "attempts": 0,
                    }
                send_json(self, 200, {"ok": True, "ticket": challenge_token})
                return

            with AUTH_LOCK:
                challenge = GROUP_PIN_CHALLENGES.get(challenge_token)
            if (
                not challenge
                or challenge["ip"] != client_ip
                or challenge["created_at"] + AUTH_CODE_TTL_SECONDS < time.time()
            ):
                with AUTH_LOCK:
                    GROUP_PIN_CHALLENGES.pop(challenge_token, None)
                send_json(self, 401, {
                    "error": "Phiên nhập PIN đã hết hạn. Hãy nhập lại mã PIN nhóm."
                })
                return
            with GROUP_DATA_LOCK:
                group_data = read_group_data()
                active_project_id = str(challenge["project_id"]).strip()
                project = next((
                    item for item in group_data.get("projects", [])
                    if isinstance(item, dict)
                    and str(item.get("id", "")) == active_project_id
                    and hmac.compare_digest(str(item.get("pin", "")), challenge["pin"])
                ), None)
                if not project:
                    with AUTH_LOCK:
                        GROUP_PIN_CHALLENGES.pop(challenge_token, None)
                    send_json(self, 401, {"error": "PIN hoặc dự án không còn tồn tại."})
                    return
                if not hmac.compare_digest(
                    challenge["pin"],
                    str(project.get("pin", "")),
                ):
                    with AUTH_LOCK:
                        GROUP_PIN_CHALLENGES.pop(challenge_token, None)
                    send_json(self, 401, {
                        "error": "PIN nhóm vừa được đổi. Hãy nhập mã mới."
                    })
                    return
                email = str(payload.get("email", "")).strip().lower()
                if not EMAIL_PATTERN.fullmatch(email):
                    send_json(self, 400, {"error": "Nhập email hợp lệ."})
                    return
                member = next((
                    item for item in group_data["members"]
                    if isinstance(item, dict)
                    and str(item.get("projectId", active_project_id)) == active_project_id
                    and str(item.get("email", "")).casefold() == email
                ), None)
                if not member:
                    with AUTH_LOCK:
                        challenge["attempts"] += 1
                        if challenge["attempts"] >= AUTH_CODE_MAX_ATTEMPTS:
                            GROUP_PIN_CHALLENGES.pop(challenge_token, None)
                    send_json(self, 403, {
                        "error": (
                            "Email chưa có trong danh sách thành viên. Hãy kiểm tra email hoặc nhờ người quản lý thêm."
                            if challenge["attempts"] < AUTH_CODE_MAX_ATTEMPTS
                            else "Email sai quá nhiều lần. Hãy nhập lại PIN nhóm."
                        ),
                        "retry_pin": challenge["attempts"] >= AUTH_CODE_MAX_ATTEMPTS,
                    })
                    return
                name = str(member["name"])
            with AUTH_LOCK:
                GROUP_PIN_CHALLENGES.pop(challenge_token, None)
            token = secrets.token_urlsafe(32)
            with AUTH_LOCK:
                AUTH_SESSIONS[token] = {
                    "name": name,
                    "email": email,
                    "role": "group_pin_member",
                    "join_pin": challenge["pin"],
                    "active_project_id": active_project_id,
                    "is_primary_creator": False,
                    "expires_at": time.time() + AUTH_SESSION_TTL_SECONDS,
                }
            clear_group_pin_attempts(client_ip)
            secure_cookie = "; Secure" if self.headers.get("X-Forwarded-Proto", "").lower() == "https" else ""
            self.send_response(200)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header(
                "Set-Cookie",
                "group_session=%s; Path=/; HttpOnly; SameSite=Lax; Max-Age=%s%s"
                % (token, AUTH_SESSION_TTL_SECONDS, secure_cookie),
            )
            body = json.dumps({
                "ok": True,
                "user": {
                    "name": name,
                    "email": email,
                    "role": "member",
                    "group_pin_access": True,
                    "is_primary_creator": False,
                    "active_project_id": active_project_id,
                    "join_pin": challenge["pin"],
                },
            }, ensure_ascii=False).encode("utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return

        if path == "/api/auth/change-pin":
            user = get_session_user(self)
            if not is_creator(user):
                send_json(self, 403, {"error": "Chỉ người quản lý được đổi mã PIN nhóm."})
                return
            with GROUP_DATA_LOCK:
                group_data = read_group_data()
                active_project_id = str(user.get("active_project_id") or group_data.get("active_project_id", "")).strip()
                project = next((
                    item for item in group_data.get("projects", [])
                    if isinstance(item, dict) and str(item.get("id", "")) == active_project_id
                ), None)
                if not project:
                    send_json(self, 404, {"error": "Không tìm thấy dự án hiện tại."})
                    return
                pin = create_group_pin(str(project.get("pin", "")))
                project["pin"] = pin
                group_data["join_pin"] = pin
                write_group_data(group_data)
            send_json(self, 200, {"ok": True, "join_pin": pin})
            return

        if path == "/api/auth/request-code":
            try:
                payload = read_request_json(self, 16 * 1024)
            except ValueError as error:
                send_json(self, 400, {"error": str(error)})
                return
            name = " ".join(str(payload.get("name", "")).split())[:80]
            email = str(payload.get("email", "")).strip().lower()
            purpose = str(payload.get("purpose", "login"))
            project_id = str(payload.get("project_id", "")).strip()
            if not name or not EMAIL_PATTERN.fullmatch(email):
                send_json(self, 400, {"error": "Nhập tên và email hợp lệ."})
                return
            if purpose not in ("login", "creator-recovery"):
                send_json(self, 400, {"error": "Mục đích xác minh không hợp lệ."})
                return
            if purpose == "creator-recovery" and not is_loopback_request(self):
                send_json(self, 403, {
                    "error": "Chỉ có thể khôi phục quyền người quản lý trên máy đang chạy máy chủ.",
                    "retry_required": True,
                })
                return
            if not email_is_configured():
                send_json(self, 503, {"error": "Máy chủ chưa cấu hình dịch vụ gửi mã xác minh."})
                return
            with GROUP_DATA_LOCK:
                group_data = read_group_data()
                owned_projects = [
                    project for project in group_data.get("projects", [])
                    if isinstance(project, dict)
                    and str(project.get("creator_email", "")).casefold() == email.casefold()
                ]
                if purpose == "creator-recovery":
                    project_id = str(group_data.get("active_project_id", "")).strip()
                elif project_id:
                    selected_project = next((
                        project for project in group_data.get("projects", [])
                        if isinstance(project, dict)
                        and str(project.get("id", "")) == project_id
                        and str(project.get("creator_email", "")).casefold() == email.casefold()
                    ), None)
                    if not selected_project:
                        send_json(self, 403, {
                            "error": "Dự án không thuộc tài khoản người quản lý này."
                        })
                        return
                elif owned_projects:
                    project_id = str(owned_projects[0].get("id", "")).strip()
                elif (
                    not group_data.get("primary_creator_email")
                    or email.casefold() == str(group_data.get("primary_creator_email", "")).casefold()
                ):
                    project_id = str(group_data.get("active_project_id", "")).strip()
                else:
                    project_id = ""
            is_new_manager = bool(
                purpose == "login"
                and not owned_projects
                and (
                    not group_data.get("primary_creator_email")
                    or email.casefold()
                    != str(group_data.get("primary_creator_email", "")).casefold()
                )
            )
            if not allow_email_send(self.client_address[0], email):
                send_json(self, 429, {"error": "Đã gửi quá nhiều email gần đây. Vui lòng thử lại sau."})
                return
            code = "%06d" % secrets.randbelow(1000000)
            with AUTH_LOCK:
                previous = AUTH_CODES.get(email)
                if previous and time.time() - previous["created_at"] < 45:
                    send_json(self, 429, {"error": "Đợi một chút trước khi yêu cầu mã mới."})
                    return
                AUTH_CODES[email] = {
                    "code": code,
                    "name": name,
                    "created_at": time.time(),
                    "ip": self.client_address[0],
                    "attempts": 0,
                    "purpose": purpose,
                    "project_id": project_id,
                }
            try:
                verification_title, verification_body = format_verification_email(name, code)
                if is_new_manager:
                    verification_body += (
                        "\n\nMã lớp: Mã lớp riêng sẽ được cấp sau khi xác minh email."
                    )
                send_email(
                    email,
                    verification_title,
                    verification_body,
                    project_id=project_id,
                    include_class_code=not is_new_manager,
                )
            except RuntimeError as error:
                with AUTH_LOCK:
                    AUTH_CODES.pop(email, None)
                send_json(self, 502, {"error": str(error)})
                return
            send_json(self, 200, {"ok": True, "message": "Đã gửi mã xác minh tới email."})
            return

        if path == "/api/auth/verify-code":
            try:
                payload = read_request_json(self, 16 * 1024)
            except ValueError as error:
                send_json(self, 400, {"error": str(error)})
                return
            name = " ".join(str(payload.get("name", "")).split())[:80]
            email = str(payload.get("email", "")).strip().lower()
            code = str(payload.get("code", "")).strip()
            project_id = str(payload.get("project_id", "")).strip()
            project_pin = str(payload.get("project_pin", "")).strip()
            with AUTH_LOCK:
                challenge = AUTH_CODES.get(email)
                if not challenge or challenge["created_at"] + AUTH_CODE_TTL_SECONDS < time.time():
                    AUTH_CODES.pop(email, None)
                    send_json(self, 401, {
                        "error": "Mã đã hết hạn hoặc phiên xác minh đã được làm mới. Hãy gửi mã mới.",
                        "retry_required": True,
                    })
                    return
                if challenge["name"] != name:
                    send_json(self, 400, {
                        "error": "Tên phải giống với tên đã nhập khi yêu cầu mã xác minh."
                    })
                    return
                if not hmac.compare_digest(challenge["code"], code):
                    challenge["attempts"] += 1
                    if challenge["attempts"] >= AUTH_CODE_MAX_ATTEMPTS:
                        AUTH_CODES.pop(email, None)
                        send_json(self, 401, {
                            "error": "Bạn đã nhập sai mã quá nhiều lần. Hãy gửi mã mới.",
                            "retry_required": True,
                        })
                        return
                    send_json(self, 401, {
                        "error": "Mã xác minh chưa đúng. Bạn còn %s lần thử."
                        % (AUTH_CODE_MAX_ATTEMPTS - challenge["attempts"])
                    })
                    return
                purpose = challenge.get("purpose", "login")
                if purpose == "creator-recovery" and not is_loopback_request(self):
                    send_json(self, 403, {
                        "error": "Chỉ có thể khôi phục quyền người quản lý trên máy đang chạy máy chủ."
                    })
                    return
                if purpose == "login":
                    project_id = str(challenge.get("project_id", project_id)).strip()
                del AUTH_CODES[email]
            with GROUP_DATA_LOCK:
                group_data = read_group_data()
                all_projects = [
                    project for project in group_data.get("projects", [])
                    if isinstance(project, dict)
                ]
                primary_email = str(group_data.get("primary_creator_email", "")).casefold()
                is_primary_email = email.casefold() == primary_email
                projects = [
                    project for project in all_projects
                    if str(project.get("creator_email", "")).casefold() == email.casefold()
                ]
                if purpose == "creator-recovery":
                    previous_primary_email = str(group_data.get("primary_creator_email", "")).casefold()
                    selected_project = next((
                        project for project in all_projects
                        if str(project.get("id", "")) == project_id
                    ), None)
                    if not selected_project:
                        selected_project = next((
                            project for project in all_projects
                            if str(project.get("id", ""))
                            == str(group_data.get("active_project_id", ""))
                        ), None)
                    if not selected_project:
                        send_json(self, 404, {"error": "Không tìm thấy dự án cần khôi phục."})
                        return
                    group_data["primary_creator_email"] = email
                    group_data["creator_emails"] = [email]
                    for project in all_projects:
                        if (
                            str(project.get("creator_email", "")).casefold()
                            == previous_primary_email
                            or not str(project.get("creator_email", "")).strip()
                        ):
                            project["creator_email"] = email
                            project.setdefault("creator_name", name)
                    selected_project["creator_email"] = email
                    selected_project["creator_name"] = name
                    project_id = str(selected_project["id"])
                    member = next((
                        item for item in group_data["members"]
                        if isinstance(item, dict)
                        and str(item.get("email", "")).casefold() == email
                    ), None)
                    if not member:
                        member = {
                            "id": secrets.token_hex(8),
                            "name": name,
                            "email": email,
                            "projectId": project_id,
                            "points": None,
                        }
                        group_data["members"].append(member)
                    name = str(selected_project.get("creator_name", member.get("name", name)))
                    group_data["revision"] += 1
                    write_group_data(group_data)
                    role = "creator"
                    is_primary_creator = True
                else:
                    selected_project = next((
                        project for project in projects
                        if str(project.get("id", "")) == project_id
                    ), None) if project_id else None
                    if not selected_project and project_id and (
                        not primary_email or is_primary_email
                    ):
                        selected_project = next((
                            project for project in all_projects
                            if str(project.get("id", "")) == project_id
                            and not str(project.get("creator_email", "")).strip()
                        ), None)
                    if not selected_project and not project_id and projects:
                        selected_project = projects[0]
                        project_id = str(selected_project.get("id", ""))
                    if not selected_project and not primary_email:
                        active_project_id = str(group_data.get("active_project_id", "")).strip()
                        selected_project = next((
                            project for project in all_projects
                            if str(project.get("id", "")) == active_project_id
                            and not str(project.get("creator_email", "")).strip()
                        ), None)
                        if selected_project:
                            project_id = str(selected_project.get("id", ""))
                    if not selected_project and is_primary_email:
                        active_project_id = str(group_data.get("active_project_id", "")).strip()
                        selected_project = next((
                            project for project in all_projects
                            if str(project.get("id", "")) == active_project_id
                            and not str(project.get("creator_email", "")).strip()
                        ), None)
                        if selected_project:
                            project_id = str(selected_project.get("id", ""))
                    if selected_project and project_pin:
                        saved_project_pin = str(selected_project.get("pin", "")).strip()
                        if (
                            not re.fullmatch(r"[0-9]{6}", project_pin)
                            or not hmac.compare_digest(project_pin, saved_project_pin)
                        ):
                            send_json(self, 403, {"error": "Mã PIN dự án không đúng."})
                            return

                if purpose == "creator-recovery":
                    pass
                elif purpose == "login" and not primary_email:
                    group_data["primary_creator_email"] = email
                    group_data["creator_emails"] = [email]
                    if not selected_project:
                        project_id = "project-" + secrets.token_hex(8)
                        selected_project = {
                            "id": project_id,
                            "name": "Dự án chính",
                            "pin": create_unique_group_pin(group_data),
                            "creator_email": email,
                            "creator_name": name,
                            "created_at": datetime.now().astimezone().isoformat(timespec="seconds"),
                        }
                        group_data["projects"].append(selected_project)
                    else:
                        selected_project["creator_email"] = email
                        selected_project["pin"] = create_unique_group_pin(
                            group_data,
                            str(selected_project.get("pin", "")),
                        )
                    selected_project["creator_name"] = get_project_creator_name(
                        selected_project,
                        group_data["members"],
                        name,
                    )
                    name = selected_project["creator_name"]
                    group_data["join_pin"] = str(selected_project["pin"])
                    role = "creator"
                    is_primary_creator = True
                    if not any(
                        isinstance(member, dict)
                        and str(member.get("email", "")).casefold() == email
                        and str(member.get("projectId", project_id)) == project_id
                        for member in group_data["members"]
                    ):
                        group_data["members"].append({
                            "id": secrets.token_hex(8),
                            "name": name,
                            "email": email,
                            "projectId": project_id,
                            "points": None,
                        })
                    write_group_data(group_data)
                elif purpose == "login" and selected_project:
                    changed = False
                    if not str(selected_project.get("creator_email", "")).strip():
                        selected_project["creator_email"] = email
                        changed = True
                    creator_name = get_project_creator_name(
                        selected_project,
                        group_data["members"],
                        name,
                    )
                    if str(selected_project.get("creator_name", "")).strip() != creator_name:
                        selected_project["creator_name"] = creator_name
                        changed = True
                    name = creator_name
                    role = "creator"
                    is_primary_creator = is_primary_email
                    if is_primary_email and not projects:
                        group_data["creator_emails"] = [email]
                        changed = True
                    if changed:
                        write_group_data(group_data)
                else:
                    if not selected_project:
                        project_id = "project-" + secrets.token_hex(8)
                        existing_project_ids = {
                            str(project.get("id", "")) for project in all_projects
                        }
                        while project_id in existing_project_ids:
                            project_id = "project-" + secrets.token_hex(8)
                        project_pin = create_unique_group_pin(group_data)
                        selected_project = {
                            "id": project_id,
                            "name": "Dự án chính",
                            "pin": project_pin,
                            "creator_email": email,
                            "creator_name": name,
                            "created_at": datetime.now().astimezone().isoformat(timespec="seconds"),
                        }
                        group_data["projects"].append(selected_project)
                        role = "creator"
                        is_primary_creator = False
                        write_group_data(group_data)
                    else:
                        send_json(self, 403, {
                            "error": "Email này không sở hữu dự án đã chọn."
                        })
                        return
            if role == "creator" and project_id:
                group_data["active_project_id"] = project_id
                write_group_data(group_data)
            token = secrets.token_urlsafe(32)
            session = {
                "name": name,
                "email": email,
                "role": role,
                "is_primary_creator": is_primary_creator,
                "active_project_id": project_id if role == "creator" else "",
                "expires_at": time.time() + AUTH_SESSION_TTL_SECONDS,
            }
            with AUTH_LOCK:
                AUTH_SESSIONS[token] = session
            secure_cookie = "; Secure" if self.headers.get("X-Forwarded-Proto", "").lower() == "https" else ""
            self.send_response(200)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header(
                "Set-Cookie",
                "group_session=%s; Path=/; HttpOnly; SameSite=Lax; Max-Age=%s%s"
                % (token, AUTH_SESSION_TTL_SECONDS, secure_cookie),
            )
            body = json.dumps({
                "ok": True,
                "user": {
                    "name": name,
                    "email": email,
                    "role": role,
                    "is_primary_creator": is_primary_creator,
                    "active_project_id": project_id if role == "creator" else "",
                    **({
                        "join_pin": str(
                            selected_project.get("pin", group_data.get("join_pin", ""))
                            if role == "creator" and selected_project else group_data.get("join_pin", "")
                        ).strip()
                    } if role == "creator" else {}),
                },
            }, ensure_ascii=False).encode("utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return

        if path == "/api/auth/logout":
            token = ""
            for part in self.headers.get("Cookie", "").split(";"):
                key, separator, value = part.strip().partition("=")
                if separator and key == "group_session":
                    token = value
                    break
            with AUTH_LOCK:
                AUTH_SESSIONS.pop(token, None)
            self.send_response(200)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Set-Cookie", "group_session=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0")
            body = b'{"ok":true}'
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return

        if path == "/api/creators/request":
            user = get_session_user(self)
            send_json(self, 403, {"error": "Hệ thống chỉ có một trưởng nhóm duy nhất."})
            return

        if path == "/api/creators/approve":
            send_json(self, 403, {"error": "Không thể tạo hoặc duyệt người quản lý thứ hai."})
            return

        if path == "/api/group/data":
            user = get_session_user(self)
            if not is_creator(user):
                send_json(self, 403, {"error": "Chỉ người quản lý được cập nhật dữ liệu nhóm."})
                return
            try:
                payload = read_request_json(self, MAX_GROUP_DATA_SIZE)
            except ValueError as error:
                send_json(self, 400, {"error": str(error)})
                return
            submitted_data = payload.get("data")
            with GROUP_DATA_LOCK:
                group_data = read_group_data()
                if (
                    not isinstance(submitted_data, dict)
                    or not isinstance(submitted_data.get("members"), list)
                    or not isinstance(submitted_data.get("tasks"), list)
                    or not isinstance(submitted_data.get("evaluations", []), list)
                ):
                    send_json(self, 400, {"error": "Dữ liệu nhóm không đúng định dạng."})
                    return
                try:
                    base_revision = max(0, int(payload.get("revision", 0)))
                except (TypeError, ValueError):
                    base_revision = 0
                active_project_id = str(user.get("active_project_id") or group_data.get("active_project_id", "")).strip()
                task_ids_in_other_projects = {
                    str(task.get("id", ""))
                    for task in group_data.get("tasks", [])
                    if isinstance(task, dict)
                    and str(task.get("projectId", active_project_id)) != active_project_id
                }
                if any(
                    isinstance(task, dict)
                    and str(task.get("id", "")) in task_ids_in_other_projects
                    for task in submitted_data["tasks"]
                ):
                    send_json(self, 409, {
                        "error": "Mã công việc đã được sử dụng trong một dự án khác."
                    })
                    return
                submitted_members = []
                for member in submitted_data["members"]:
                    if isinstance(member, dict):
                        member["projectId"] = active_project_id
                        submitted_members.append(member)
                submitted_emails = {
                    str(member.get("email", "")).casefold()
                    for member in submitted_members
                    if isinstance(member, dict) and member.get("email")
                }
                for member in group_data["members"]:
                    if (
                        isinstance(member, dict)
                        and str(member.get("projectId", active_project_id)) == active_project_id
                        and isinstance(member.get("joined_revision"), int)
                        and not isinstance(member.get("joined_revision"), bool)
                        and member["joined_revision"] > base_revision
                        and str(member.get("email", "")).casefold() not in submitted_emails
                    ):
                        submitted_members.append(member)
                group_data["members"] = [
                    member for member in group_data["members"]
                    if not (
                        isinstance(member, dict)
                        and str(member.get("projectId", active_project_id)) == active_project_id
                    )
                ] + submitted_members
                submitted_tasks = []
                for task in submitted_data["tasks"]:
                    if isinstance(task, dict):
                        task["projectId"] = active_project_id
                        submitted_tasks.append(task)
                submitted_evaluations = []
                for evaluation in submitted_data.get("evaluations", []):
                    if isinstance(evaluation, dict):
                        evaluation["projectId"] = active_project_id
                        submitted_evaluations.append(evaluation)
                group_data["tasks"] = [
                    task for task in group_data.get("tasks", [])
                    if not (
                        isinstance(task, dict)
                        and str(task.get("projectId", active_project_id)) == active_project_id
                    )
                ] + submitted_tasks
                group_data["evaluations"] = [
                    evaluation for evaluation in group_data.get("evaluations", [])
                    if not (
                        isinstance(evaluation, dict)
                        and str(evaluation.get("projectId", active_project_id)) == active_project_id
                    )
                ] + submitted_evaluations
                used_tokens = set()
                task_tokens = {}
                for task in group_data["tasks"]:
                    if not isinstance(task, dict) or not SAFE_ID.fullmatch(str(task.get("id", ""))):
                        continue
                    if str(task.get("projectId", active_project_id)) != active_project_id:
                        share_token = task.get("shareToken", "")
                        if (
                            isinstance(share_token, str)
                            and SAFE_ASSIGNMENT_TOKEN.fullmatch(share_token)
                        ):
                            used_tokens.add(share_token)
                        continue
                    share_token = task.get("shareToken", "")
                    if (
                        not isinstance(share_token, str)
                        or not SAFE_ASSIGNMENT_TOKEN.fullmatch(share_token)
                        or share_token in used_tokens
                    ):
                        share_token = secrets.token_urlsafe(32)
                        task["shareToken"] = share_token
                    used_tokens.add(share_token)
                    task_tokens[task["id"]] = share_token
                group_data["revision"] += 1
                write_group_data(group_data)
                revision = group_data["revision"]
            send_json(self, 200, {
                "ok": True,
                "revision": revision,
                "members": [
                    member for member in group_data["members"]
                    if isinstance(member, dict)
                    and str(member.get("projectId", active_project_id)) == active_project_id
                ],
                "task_tokens": task_tokens,
            })
            return

        if path == "/api/assignment":
            try:
                payload = read_request_json(self, 256 * 1024)
            except ValueError as error:
                send_json(self, 400, {"error": str(error)})
                return
            task_id = str(payload.get("task_id", ""))
            user = get_session_user(self)
            pin_member_access = bool(user and user.get("group_pin_access"))
            assignment = get_shared_assignment(self, task_id)
            if not assignment:
                send_json(self, 403, {"error": "Liên kết công việc không hợp lệ hoặc đã bị thu hồi."})
                return
            try:
                progress_value = payload.get("progress")
                if isinstance(progress_value, bool) or str(progress_value) not in ("0", "50", "100"):
                    raise ValueError
                progress = int(payload.get("progress"))
            except (TypeError, ValueError):
                send_json(self, 400, {"error": "Tiến độ công việc không hợp lệ."})
                return
            link_submissions = payload.get("linkSubmissions")
            if progress not in (0, 50, 100) or not isinstance(link_submissions, list) or len(link_submissions) > 200:
                send_json(self, 400, {"error": "Tiến độ hoặc danh sách liên kết bài nộp không hợp lệ."})
                return
            clean_submissions = []
            used_attempts = set()
            for submission in link_submissions:
                if not isinstance(submission, dict):
                    send_json(self, 400, {"error": "Một liên kết bài nộp không hợp lệ."})
                    return
                try:
                    attempt = int(submission.get("attempt"))
                    submitted_url = str(submission.get("url", ""))
                    parsed_submission_url = urlsplit(submitted_url)
                except (TypeError, ValueError):
                    send_json(self, 400, {"error": "Thông tin liên kết bài nộp không hợp lệ."})
                    return
                if (
                    not 1 <= attempt <= 9999
                    or attempt in used_attempts
                    or parsed_submission_url.scheme not in ("http", "https")
                    or not parsed_submission_url.netloc
                    or len(submitted_url) > 2048
                    or submission.get("saved") not in (True, False)
                ):
                    send_json(self, 400, {"error": "Thông tin liên kết bài nộp không hợp lệ."})
                    return
                used_attempts.add(attempt)
                clean_submissions.append({
                    "attempt": attempt,
                    "url": submitted_url,
                    "saved": submission["saved"],
                })
            with GROUP_DATA_LOCK:
                group_data = read_group_data()
                task = next((
                    item for item in group_data["tasks"]
                    if isinstance(item, dict)
                    and item.get("id") == task_id
                    and (
                        (
                            pin_member_access
                            and user_can_access_task(
                                user, task_id, str(item.get("owner", ""))
                            )
                        )
                        or (
                            isinstance(item.get("shareToken"), str)
                            and hmac.compare_digest(
                                item["shareToken"],
                                self.headers.get("X-Assignment-Token", ""),
                            )
                        )
                    )
                ), None)
                if not task:
                    send_json(self, 403, {"error": "Liên kết công việc không hợp lệ hoặc đã bị thu hồi."})
                    return
                previous_links = task.get("linkSubmissions", [])
                if not isinstance(previous_links, list):
                    previous_links = []
                previous_by_attempt = {
                    item.get("attempt"): item
                    for item in previous_links
                    if isinstance(item, dict) and isinstance(item.get("attempt"), int)
                }
                if any(
                    item.get("saved") is True
                    and not any(
                        submitted["attempt"] == item.get("attempt")
                        and submitted["url"] == item.get("url")
                        for submitted in clean_submissions
                    )
                    for item in previous_links
                    if isinstance(item, dict)
                ):
                    send_json(self, 409, {"error": "Liên kết bài nộp đã lưu cố định không thể xóa."})
                    return
                try:
                    task_deadline = str(task.get("deadline", ""))
                    task_deadline_time = str(task.get("deadlineTime") or "23:59")
                    deadline_at = parse_deadline(task_deadline, task_deadline_time)
                    directory = get_storage_directory(task_id, str(task.get("owner", "")))
                    existing_files = (
                        get_submissions(directory, task_deadline, task_deadline_time)
                        if directory.exists()
                        else []
                    )
                except ValueError as error:
                    send_json(self, 400, {"error": str(error)})
                    return
                next_attempt = max(
                    [
                        *(file["attempt"] for file in existing_files),
                        *previous_by_attempt.keys(),
                    ],
                    default=0,
                ) + 1
                saved_submissions = []
                submitted_at = datetime.now().astimezone().isoformat(timespec="seconds")
                for submission in clean_submissions:
                    old_submission = previous_by_attempt.get(submission["attempt"])
                    if old_submission and old_submission.get("url") == submission["url"]:
                        if old_submission.get("saved") is True and submission["saved"] is not True:
                            send_json(self, 409, {"error": "Liên kết bài nộp đã lưu cố định không thể xóa."})
                            return
                        saved_submissions.append({
                            **submission,
                            "submitted_at": old_submission.get("submitted_at"),
                            "late": old_submission.get("late") is True,
                            "saved": old_submission.get("saved") is True or submission["saved"],
                        })
                        continue
                    if old_submission and old_submission.get("saved") is True:
                        send_json(self, 409, {"error": "Liên kết bài nộp đã lưu cố định không thể thay đổi."})
                        return
                    if old_submission is None and submission["attempt"] != next_attempt:
                        send_json(self, 409, {"error": "Lượt nộp mới phải tiếp nối lượt nộp hiện tại."})
                        return
                    if old_submission is None:
                        next_attempt += 1
                    saved_submissions.append({
                        **submission,
                        "submitted_at": submitted_at,
                        "late": datetime.fromisoformat(submitted_at) > deadline_at,
                    })
                if (
                    previous_links != saved_submissions
                    or payload.get("reviewStatus") == "pending"
                ):
                    task["reviewStatus"] = "pending"
                    task.pop("completed", None)
                task["progress"] = progress
                task["linkSubmissions"] = saved_submissions
                group_data["revision"] += 1
                write_group_data(group_data)
                newly_saved_links = []
                for submission in saved_submissions:
                    if submission.get("saved") is not True:
                        continue
                    old_submission = previous_by_attempt.get(submission["attempt"])
                    if old_submission and old_submission.get("saved") is True:
                        continue
                    if old_submission is None or old_submission.get("saved") is not True:
                        newly_saved_links.append(submission)
                for submission in newly_saved_links:
                    submitter_name = str(user.get("name", task.get("owner", "Người nộp"))) if user else str(task.get("owner", "Người nộp"))
                    submitter_email = str(user.get("email", "")).strip() if user else str(task.get("ownerEmail", "")).strip()
                    sent, notification_error = notify_submission_saved(
                        task,
                        submitter_name,
                        submitter_email,
                        "liên kết bài làm",
                        submission,
                    )
                    if not sent:
                        print("Không gửi được email thông báo bài nộp liên kết: %s" % notification_error)
                response_task = dict(task)
                response_task.pop("shareToken", None)
                evaluations = [
                    evaluation for evaluation in group_data.get("evaluations", [])
                    if isinstance(evaluation, dict) and evaluation.get("taskId") == task_id
                ]
            send_json(self, 200, {
                "ok": True,
                "task": response_task,
                "evaluations": evaluations,
            })
            return

        if path == "/api/roster/import":
            user = get_session_user(self)
            if not is_creator(user):
                send_json(self, 403, {"error": "Chỉ người quản lý được nhập danh sách lớp."})
                return
            try:
                roster_root = get_roster_upload_root(user)
            except ValueError as error:
                send_json(self, 400, {"error": str(error)})
                return
            try:
                content_length = int(self.headers.get("Content-Length", "0"))
            except ValueError:
                send_json(self, 400, {"error": "Kích thước tệp không hợp lệ."})
                return
            if content_length <= 0 or content_length > ROSTER_UPLOAD_LIMIT:
                send_json(self, 413, {"error": "Tệp danh sách phải nhỏ hơn hoặc bằng 5 MB."})
                return
            file_name = unquote(self.headers.get("X-File-Name", "")).lower()
            file_bytes = self.rfile.read(content_length)
            try:
                if file_name.endswith(".xlsx"):
                    imported_members = roster_from_xlsx(file_bytes)
                elif file_name.endswith(".docx"):
                    imported_members = roster_from_docx(file_bytes)
                elif file_name.endswith(".csv"):
                    imported_members = roster_from_csv(file_bytes)
                else:
                    raise ValueError("Chỉ nhận tệp .xlsx, .docx hoặc .csv.")
            except (ValueError, IndexError) as error:
                send_json(self, 400, {"error": str(error)})
                return
            if not imported_members:
                send_json(self, 400, {"error": "Không tìm thấy dòng tên và email hợp lệ trong tệp."})
                return
            try:
                roster_file = store_roster_file(
                    file_bytes,
                    unquote(self.headers.get("X-File-Name", "")),
                    roster_root,
                )
            except ValueError as error:
                send_json(self, 400, {"error": str(error)})
                return
            except OSError as error:
                print("Không thể lưu tệp danh sách lớp: %s" % error)
                send_json(self, 500, {"error": "Không lưu được tệp danh sách lớp trên máy chủ."})
                return
            try:
                with GROUP_DATA_LOCK:
                    group_data = read_group_data()
                    active_project_id = str(user.get("active_project_id") or group_data.get("active_project_id", "")).strip()
                    by_email = {
                        str(member.get("email", "")).casefold(): member
                        for member in group_data["members"]
                        if isinstance(member, dict)
                        and member.get("email")
                        and str(member.get("projectId", active_project_id)) == active_project_id
                    }
                    for imported in imported_members:
                        existing = by_email.get(imported["email"])
                        if existing:
                            existing["projectId"] = active_project_id
                            previous_name = str(existing.get("name", ""))
                            existing["name"] = imported["name"]
                            if previous_name != imported["name"]:
                                for task in group_data["tasks"]:
                                    if not isinstance(task, dict):
                                        continue
                                    task_email = str(task.get("ownerEmail", "")).casefold()
                                    task_owner = str(task.get("owner", "")).casefold()
                                    if (
                                        task_email == imported["email"].casefold()
                                        or (not task_email and task_owner == previous_name.casefold())
                                    ) and str(task.get("projectId", active_project_id)) == active_project_id:
                                        task["owner"] = imported["name"]
                        else:
                            imported["id"] = secrets.token_hex(8)
                            imported["projectId"] = active_project_id
                            group_data["members"].append(imported)
                    group_data["revision"] += 1
                    write_group_data(group_data)
            except (OSError, RuntimeError) as error:
                try:
                    remove_roster_file(roster_file["stored_name"], roster_root)
                except (OSError, ValueError, FileNotFoundError, PermissionError) as cleanup_error:
                    print("Không thể dọn tệp danh sách chưa nhập: %s" % cleanup_error)
                print("Không thể cập nhật danh sách thành viên: %s" % error)
                send_json(self, 500, {"error": "Không cập nhật được danh sách thành viên."})
                return
            send_json(self, 200, {
                "ok": True,
                "imported": len(imported_members),
                "members": [
                    member for member in group_data["members"]
                    if isinstance(member, dict)
                    and str(member.get("projectId", active_project_id)) == active_project_id
                ],
                "tasks": [
                    task for task in group_data["tasks"]
                    if isinstance(task, dict)
                    and str(task.get("projectId", active_project_id)) == active_project_id
                ],
                "evaluations": [
                    evaluation for evaluation in group_data["evaluations"]
                    if isinstance(evaluation, dict)
                    and str(evaluation.get("projectId", active_project_id)) == active_project_id
                ],
                "file": roster_file,
            })
            return

        notification_paths = ("/api/notifications/send", "/api/notifications/schedules")
        if path in notification_paths:
            if not request_is_same_origin(self):
                send_json(self, 403, {"error": "Chỉ nhận yêu cầu gửi email từ trang web này."})
                return
            user = get_session_user(self)
            if not user:
                if path != "/api/notifications/send":
                    send_json(self, 401, {"error": "Đăng nhập trước khi gửi email."})
                    return
            if not email_is_configured():
                send_json(self, 503, {"error": "Máy chủ chưa cấu hình SMTP để gửi email."})
                return
            try:
                content_length = int(self.headers.get("Content-Length", "0"))
            except ValueError:
                send_json(self, 400, {"error": "Kích thước dữ liệu không hợp lệ."})
                return
            if content_length <= 0 or content_length > 256 * 1024:
                send_json(self, 413, {"error": "Dữ liệu thông báo vượt quá giới hạn."})
                return
            try:
                payload = json.loads(self.rfile.read(content_length).decode("utf-8"))
            except (UnicodeDecodeError, json.JSONDecodeError):
                send_json(self, 400, {"error": "Dữ liệu JSON không hợp lệ."})
                return
            if not isinstance(payload, dict):
                send_json(self, 400, {"error": "Dữ liệu email phải là một đối tượng JSON."})
                return

            if path == "/api/notifications/send":
                email = str(payload.get("email", "")).strip().lower()
                title = str(payload.get("title", "")).strip()
                body = str(payload.get("body", "")).strip()
                task_id = str(payload.get("task_id", ""))
                if (
                    not EMAIL_PATTERN.fullmatch(email)
                    or not SAFE_ID.fullmatch(task_id)
                    or not title
                    or not body
                    or "\r" in title
                    or "\n" in title
                    or len(title) > 120
                    or len(body) > 1000
                ):
                    send_json(self, 400, {"error": "Email hoặc nội dung thông báo không hợp lệ."})
                    return
                with GROUP_DATA_LOCK:
                    group_data = read_group_data()
                    active_project_id = str(user.get("active_project_id", "")).strip() if user else ""
                    task = next((
                        item for item in group_data.get("tasks", [])
                        if isinstance(item, dict)
                        and item.get("id") == task_id
                        and (
                            not is_creator(user)
                            or str(item.get("projectId", active_project_id)) == active_project_id
                        )
                    ), None)
                if not task:
                    send_json(self, 404, {"error": "Không tìm thấy công việc để gửi thông báo."})
                    return
                owner_email = str(task.get("ownerEmail", "")).strip().lower()
                if not owner_email:
                    with GROUP_DATA_LOCK:
                        owner_member = next((
                            item for item in read_group_data().get("members", [])
                            if isinstance(item, dict)
                            and str(item.get("projectId", task.get("projectId", "")))
                            == str(task.get("projectId", ""))
                            and str(item.get("name", "")).casefold() == str(task.get("owner", "")).casefold()
                        ), None)
                    owner_email = str(owner_member.get("email", "")).strip().lower() if owner_member else ""
                with GROUP_DATA_LOCK:
                    owner_member = next((
                        item for item in read_group_data().get("members", [])
                        if isinstance(item, dict)
                        and str(item.get("projectId", task.get("projectId", "")))
                        == str(task.get("projectId", ""))
                        and str(item.get("name", "")).casefold() == str(task.get("owner", "")).casefold()
                    ), None)
                member_email = str(owner_member.get("email", "")).strip().lower() if owner_member else ""
                if email not in (owner_email, member_email):
                    send_json(self, 403, {"error": "Chỉ được gửi email cho người quản lý hoặc người nộp của công việc."})
                    return
                if not is_creator(user):
                    if user:
                        authorized = user_can_access_task(user, task_id, str(task.get("owner", "")))
                    else:
                        assignment = get_shared_assignment(self, task_id)
                        authorized = bool(assignment and assignment[0].get("id") == task_id)
                    if not authorized:
                        send_json(self, 403, {"error": "Bạn không có quyền gửi thông báo cho công việc này."})
                        return
                if not allow_email_send(self.client_address[0], email):
                    send_json(self, 429, {
                        "error": "Đã gửi quá nhiều email gần đây. Vui lòng thử lại sau."
                    })
                    return
                try:
                    send_email(
                        email,
                        title,
                        body,
                        project_id=task.get("projectId"),
                    )
                except RuntimeError as error:
                    send_json(self, 502, {"error": str(error)})
                    return
                send_json(self, 200, {"ok": True, "email_sent": True})
                return

            if not is_creator(user):
                send_json(self, 403, {"error": "Chỉ người quản lý được đồng bộ lịch email."})
                return
            schedules = payload.get("schedules")
            if not isinstance(schedules, list) or len(schedules) > 1000:
                send_json(self, 400, {"error": "Danh sách lịch nhắc không hợp lệ."})
                return
            clean_schedules = []
            active_project_id = str(user.get("active_project_id", "")).strip()
            with GROUP_DATA_LOCK:
                group_data = read_group_data()
                project_tasks = {
                    str(task.get("id", "")): task
                    for task in group_data.get("tasks", [])
                    if isinstance(task, dict)
                    and str(task.get("projectId", active_project_id)) == active_project_id
                }
                project_members = [
                    member for member in group_data.get("members", [])
                    if isinstance(member, dict)
                    and str(member.get("projectId", active_project_id)) == active_project_id
                ]
            for schedule in schedules:
                if not isinstance(schedule, dict):
                    send_json(self, 400, {"error": "Một lịch nhắc không hợp lệ."})
                    return
                task_id = str(schedule.get("id", ""))
                email = str(schedule.get("email", "")).strip().lower()
                try:
                    deadline_text = str(schedule.get("deadline_at", ""))
                    if deadline_text.endswith("Z"):
                        deadline_text = deadline_text[:-1] + "+00:00"
                    deadline_at = datetime.fromisoformat(deadline_text)
                except ValueError:
                    send_json(self, 400, {"error": "Thời hạn trong lịch nhắc không hợp lệ."})
                    return
                if (
                    not SAFE_ID.fullmatch(task_id)
                    or not EMAIL_PATTERN.fullmatch(email)
                    or deadline_at.tzinfo is None
                    or len(str(schedule.get("task_name", ""))) > 120
                    or len(str(schedule.get("owner", ""))) > 80
                ):
                    send_json(self, 400, {"error": "Thông tin người nhận/lịch nhắc không hợp lệ."})
                    return
                task = project_tasks.get(task_id)
                if not task:
                    send_json(self, 404, {
                        "error": "Lịch nhắc chứa công việc không thuộc dự án hiện tại."
                    })
                    return
                task_owner_email = str(task.get("ownerEmail", "")).strip().lower()
                if not task_owner_email:
                    owner_member = next((
                        member for member in project_members
                        if str(member.get("name", "")).casefold()
                        == str(task.get("owner", "")).casefold()
                    ), None)
                    task_owner_email = (
                        str(owner_member.get("email", "")).strip().lower()
                        if owner_member else ""
                    )
                if email != task_owner_email:
                    send_json(self, 403, {
                        "error": "Email nhắc bài phải thuộc người phụ trách công việc."
                    })
                    return
                clean_schedules.append({
                    "id": task_id,
                    "email": email,
                    "task_name": str(task.get("name", schedule.get("task_name", "Công việc"))),
                    "owner": str(task.get("owner", schedule.get("owner", "Thành viên"))),
                    "deadline_at": deadline_at.isoformat(),
                    "project_id": active_project_id,
                    "completed": schedule.get("completed") is True
                    or schedule.get("has_on_time_submission") is True,
                })
            with EMAIL_SCHEDULE_LOCK:
                previous = read_email_schedules()
                for item in previous:
                    if (
                        isinstance(item, dict)
                        and not item.get("project_id")
                        and str(item.get("id", "")) in project_tasks
                    ):
                        item["project_id"] = active_project_id
                previous_by_key = {
                    (str(item.get("project_id", "")), item.get("id"), item.get("deadline_at")): item
                    for item in previous
                    if isinstance(item, dict)
                }
                for schedule in clean_schedules:
                    previous_item = previous_by_key.get((
                        active_project_id,
                        schedule["id"],
                        schedule["deadline_at"],
                    ))
                    schedule["sent"] = previous_item.get("sent", []) if previous_item else []
                other_project_schedules = [
                    item for item in previous
                    if isinstance(item, dict)
                    and str(item.get("project_id", "")) != active_project_id
                ]
                write_json_file(
                    EMAIL_SCHEDULES_FILE,
                    other_project_schedules + clean_schedules,
                )
            send_json(self, 200, {"ok": True, "schedules": len(clean_schedules)})
            return

        if path != "/api/upload":
            send_json(self, 404, {"error": "Không tìm thấy chức năng nộp bài."})
            return
        user = get_session_user(self)

        try:
            content_length = int(self.headers.get("Content-Length", "0"))
        except ValueError:
            send_json(self, 400, {"error": "Kích thước file không hợp lệ."})
            return
        if content_length <= 0 or content_length > MAX_UPLOAD_SIZE:
            send_json(self, 413, {"error": "File phải nhỏ hơn hoặc bằng 25 MB."})
            return

        task_id = self.headers.get("X-Task-Id", "")
        owner = unquote(self.headers.get("X-Owner", ""))
        original_name = unquote(self.headers.get("X-File-Name", ""))
        deadline = self.headers.get("X-Deadline", "")
        deadline_time = self.headers.get("X-Deadline-Time", "")
        requested_attempt = self.headers.get("X-Attempt", "")
        if not has_task_access(self, user, task_id, owner):
            send_json(self, 403, {"error": "Bạn chỉ được nộp bài cho công việc của mình."})
            return
        assignment = get_shared_assignment(self, task_id)
        if assignment:
            deadline = str(assignment[0].get("deadline", ""))
            deadline_time = str(assignment[0].get("deadlineTime") or "23:59")
        if requested_attempt and (
            not requested_attempt.isdecimal()
            or not 1 <= int(requested_attempt) <= 9999
        ):
            send_json(self, 400, {"error": "Lượt nộp không hợp lệ."})
            return
        try:
            deadline_at = parse_deadline(deadline, deadline_time)
            directory = get_storage_directory(task_id, owner)
        except ValueError as error:
            send_json(self, 400, {"error": str(error)})
            return

        safe_name = original_name.replace("\\", "/").rsplit("/", 1)[-1]
        safe_name = "".join(
            character for character in safe_name
            if character.isalnum() or character in "._- "
        ).strip(" .")
        if not safe_name or len(safe_name) > 180:
            send_json(self, 400, {"error": "Tên file không hợp lệ hoặc quá dài."})
            return
        encoded_name = quote(safe_name, safe="._-")
        if len(encoded_name) > 220:
            send_json(self, 400, {"error": "Tên file sau khi mã hóa quá dài."})
            return

        try:
            directory.mkdir(parents=True, exist_ok=True)
            current_submissions = get_submissions(directory, deadline, deadline_time)
            next_file_attempt = max(
                (submission["attempt"] for submission in current_submissions),
                default=0,
            ) + 1
            attempt = int(requested_attempt) if requested_attempt else next_file_attempt
            if attempt < next_file_attempt:
                send_json(self, 409, {"error": "Lượt nộp này đã được sử dụng. Hãy tải lại trang."})
                return
            stored_name = "lan-%04d-%s" % (
                attempt,
                encoded_name,
            )
            file_path = directory / stored_name
            with file_path.open("xb") as file_stream:
                remaining = content_length
                while remaining > 0:
                    chunk = self.rfile.read(min(64 * 1024, remaining))
                    if not chunk:
                        raise OSError("Kết nối bị ngắt giữa lúc tải file.")
                    file_stream.write(chunk)
                    remaining -= len(chunk)
            pending_marker = get_pending_marker(directory, stored_name)
            with pending_marker.open("xb"):
                pass
            submitted_at = datetime.now().astimezone()
            result = {
                "attempt": attempt,
                "stored_name": stored_name,
                "original_name": safe_name,
                "submitted_at": submitted_at.isoformat(timespec="seconds"),
                "late": submitted_at > deadline_at,
                "size": content_length,
                "saved": False,
            }
        except OSError as error:
            if "file_path" in locals() and file_path.exists():
                try:
                    file_path.unlink()
                except OSError as cleanup_error:
                    print("Không thể dọn file tải lên chưa hoàn tất: %s" % cleanup_error)
            if "pending_marker" in locals() and pending_marker.exists():
                try:
                    pending_marker.unlink()
                except OSError as cleanup_error:
                    print("Không thể dọn trạng thái file tải lên: %s" % cleanup_error)
            print("Không thể lưu file bài nộp: %s" % error)
            send_json(self, 500, {"error": "Không lưu được file vào thư mục nộp bài."})
            return

        send_json(self, 201, result)

    def do_DELETE(self):
        parsed_url = urlsplit(self.path)
        if parsed_url.path == "/api/projects":
            if not request_is_same_origin(self):
                send_json(self, 403, {"error": "Chỉ nhận yêu cầu từ trang web này."})
                return
            user = get_session_user(self)
            if not is_creator(user):
                send_json(self, 403, {"error": "Chỉ người quản lý được xóa dự án."})
                return
            query = parse_qs(parsed_url.query)
            project_id = str(query.get("project_id", [""])[0]).strip()
            with GROUP_DATA_LOCK:
                group_data = read_group_data()
                projects = group_data.get("projects", [])
                project = next((
                    item for item in projects
                    if isinstance(item, dict)
                    and item.get("id") == project_id
                    and str(item.get("creator_email", "")).casefold() == str(user["email"]).casefold()
                ), None)
                if not project:
                    send_json(self, 404, {"error": "Không tìm thấy dự án."})
                    return
                owned_projects = [
                    item for item in projects
                    if isinstance(item, dict)
                    and str(item.get("creator_email", "")).casefold() == str(user["email"]).casefold()
                ]
                is_last_project = len(owned_projects) == 1
                deleted_tasks = [
                    task for task in group_data.get("tasks", [])
                    if isinstance(task, dict)
                    and str(task.get("projectId", project_id)) == project_id
                ]
                deleted_task_ids = {
                    str(task.get("id", ""))
                    for task in deleted_tasks
                    if task.get("id")
                }
                other_project_task_ids = {
                    str(task.get("id", ""))
                    for task in group_data.get("tasks", [])
                    if isinstance(task, dict)
                    and str(task.get("projectId", project_id)) != project_id
                }
                if deleted_task_ids.intersection(other_project_task_ids):
                    send_json(self, 409, {
                        "error": "Không thể dọn tệp vì mã công việc bị trùng giữa các dự án."
                    })
                    return
                try:
                    roster_root = get_roster_upload_root_for_project(project_id, group_data)
                    remove_task_uploads(deleted_tasks)
                    clear_roster_files(roster_root)
                except (OSError, ValueError) as error:
                    print("Không thể dọn toàn bộ dữ liệu dự án: %s" % error)
                    send_json(self, 500, {
                        "error": "Không xóa được toàn bộ tệp của dự án. Dữ liệu chưa được làm sạch."
                    })
                    return
                if is_last_project:
                    project["name"] = "Dự án chính"
                    project["pin"] = create_unique_group_pin(group_data)
                    group_data["members"] = [
                        member for member in group_data.get("members", [])
                        if not (
                            isinstance(member, dict)
                            and str(member.get("projectId", project_id)) == project_id
                        )
                    ]
                    group_data["join_pin"] = (
                        project["pin"]
                        if str(group_data.get("active_project_id", "")) == project_id
                        else group_data.get("join_pin", "")
                    )
                else:
                    group_data["projects"] = [
                        item for item in projects
                        if not (isinstance(item, dict) and item.get("id") == project_id)
                    ]
                    group_data["members"] = [
                        member for member in group_data.get("members", [])
                        if not (
                            isinstance(member, dict)
                            and str(member.get("projectId", project_id)) == project_id
                        )
                    ]
                group_data["tasks"] = [
                    task for task in group_data.get("tasks", [])
                    if not (
                        isinstance(task, dict)
                        and str(task.get("projectId", project_id)) == project_id
                    )
                ]
                group_data["evaluations"] = [
                    evaluation for evaluation in group_data.get("evaluations", [])
                    if not (
                        isinstance(evaluation, dict)
                        and str(evaluation.get("projectId", project_id)) == project_id
                    )
                ]
                if not is_last_project and str(group_data.get("active_project_id", "")) == project_id:
                    remaining = next((
                        item for item in group_data["projects"]
                        if isinstance(item, dict)
                        and str(item.get("creator_email", "")).casefold() == str(user["email"]).casefold()
                    ), None)
                    group_data["active_project_id"] = remaining["id"] if remaining else ""
                group_data["revision"] = int(group_data.get("revision", 0)) + 1
                write_group_data(group_data)
                cookie_header = self.headers.get("Cookie", "")
                active_project_id = (
                    str(user.get("active_project_id") or project_id).strip()
                    if is_last_project
                    else str(group_data.get("active_project_id", "")).strip()
                )
                if not is_last_project:
                    with AUTH_LOCK:
                        for session_token, session in AUTH_SESSIONS.items():
                            for part in cookie_header.split(";"):
                                key, separator, value = part.strip().partition("=")
                                if separator and key == "group_session" and hmac.compare_digest(value, session_token):
                                    session["active_project_id"] = active_project_id
                                    break
            try:
                with EMAIL_SCHEDULE_LOCK:
                    schedules = read_email_schedules()
                    write_json_file(
                        EMAIL_SCHEDULES_FILE,
                        [
                            schedule for schedule in schedules
                            if not (
                                isinstance(schedule, dict)
                                and (
                                    str(schedule.get("project_id", "")) == project_id
                                    or (
                                        not schedule.get("project_id")
                                        and str(schedule.get("id", "")) in deleted_task_ids
                                    )
                                )
                            )
                        ],
                    )
            except OSError as error:
                print("Không thể xóa lịch nhắc của dự án: %s" % error)
                send_json(self, 500, {
                    "error": "Dữ liệu dự án đã được xóa nhưng không dọn được toàn bộ lịch nhắc."
                })
                return
            send_json(self, 200, {
                "ok": True,
                "active_project_id": active_project_id,
                "reset": is_last_project,
                **({"pin": str(project.get("pin", ""))} if is_last_project else {}),
            })
            return

        if parsed_url.path == "/api/roster/file":
            if not request_is_same_origin(self):
                send_json(self, 403, {"error": "Chỉ nhận yêu cầu từ trang web này."})
                return
            user = get_session_user(self)
            if not is_creator(user):
                send_json(self, 403, {"error": "Chỉ người quản lý được xóa tệp danh sách lớp."})
                return
            stored_name = parse_qs(parsed_url.query).get("file", [""])[0]
            try:
                remove_roster_file(stored_name, get_roster_upload_root(user))
            except ValueError as error:
                send_json(self, 400, {"error": str(error)})
                return
            except FileNotFoundError as error:
                send_json(self, 404, {"error": str(error)})
                return
            except PermissionError as error:
                send_json(self, 409, {"error": str(error)})
                return
            except OSError as error:
                print("Không thể xóa tệp danh sách lớp: %s" % error)
                send_json(self, 500, {"error": "Không xóa được tệp danh sách lớp."})
                return
            send_json(self, 200, {"ok": True})
            return

        if parsed_url.path != "/api/submission":
            send_json(self, 404, {"error": "Không tìm thấy chức năng xóa bài nộp."})
            return
        user = get_session_user(self)

        query = parse_qs(parsed_url.query)
        task_id = query.get("task_id", [""])[0]
        owner = query.get("owner", [""])[0]
        stored_name = query.get("file", [""])[0]
        if not has_task_access(self, user, task_id, owner):
            send_json(self, 403, {"error": "Bạn chỉ được xóa bài nộp của mình."})
            return
        try:
            directory = get_storage_directory(task_id, owner)
        except ValueError as error:
            send_json(self, 400, {"error": str(error)})
            return
        if not SAFE_STORED_NAME.fullmatch(stored_name):
            send_json(self, 400, {"error": "Tên file không hợp lệ."})
            return

        file_path = directory / stored_name
        if file_path.is_symlink():
            send_json(self, 400, {"error": "Không thể xóa đường dẫn file không hợp lệ."})
            return
        resolved_path = file_path.resolve()
        if not resolved_path.is_relative_to(directory) or not resolved_path.is_file():
            send_json(self, 404, {"error": "Không tìm thấy file bài nộp."})
            return
        pending_marker = get_pending_marker(directory, stored_name)
        if pending_marker.is_symlink() or not pending_marker.is_file():
            send_json(self, 409, {"error": "File đã được lưu cố định và không thể xóa."})
            return
        try:
            resolved_path.unlink()
            pending_marker.unlink()
        except OSError as error:
            print("Không thể xóa file bài nộp: %s" % error)
            send_json(self, 500, {"error": "Không xóa được file bài nộp."})
            return
        send_json(self, 200, {"ok": True})

    def do_PUT(self):
        parsed_url = urlsplit(self.path)
        if parsed_url.path == "/api/roster/file":
            if not request_is_same_origin(self):
                send_json(self, 403, {"error": "Chỉ nhận yêu cầu từ trang web này."})
                return
            user = get_session_user(self)
            if not is_creator(user):
                send_json(self, 403, {"error": "Chỉ người quản lý được lưu tệp danh sách lớp."})
                return
            stored_name = parse_qs(parsed_url.query).get("file", [""])[0]
            try:
                save_roster_file(stored_name, get_roster_upload_root(user))
            except ValueError as error:
                send_json(self, 400, {"error": str(error)})
                return
            except FileNotFoundError as error:
                send_json(self, 404, {"error": str(error)})
                return
            except OSError as error:
                print("Không thể lưu cố định tệp danh sách lớp: %s" % error)
                send_json(self, 500, {"error": "Không lưu cố định được tệp danh sách lớp."})
                return
            send_json(self, 200, {"ok": True, "saved": True})
            return

        if parsed_url.path != "/api/submission":
            send_json(self, 404, {"error": "Không tìm thấy chức năng lưu bài nộp."})
            return
        user = get_session_user(self)

        query = parse_qs(parsed_url.query)
        task_id = query.get("task_id", [""])[0]
        owner = query.get("owner", [""])[0]
        stored_name = query.get("file", [""])[0]
        if not has_task_access(self, user, task_id, owner):
            send_json(self, 403, {"error": "Bạn chỉ được lưu bài nộp của mình."})
            return
        try:
            directory = get_storage_directory(task_id, owner)
        except ValueError as error:
            send_json(self, 400, {"error": str(error)})
            return
        if not SAFE_STORED_NAME.fullmatch(stored_name):
            send_json(self, 400, {"error": "Tên file không hợp lệ."})
            return

        file_path = directory / stored_name
        if file_path.is_symlink():
            send_json(self, 400, {"error": "Đường dẫn file không hợp lệ."})
            return
        resolved_path = file_path.resolve()
        if not resolved_path.is_relative_to(directory) or not resolved_path.is_file():
            send_json(self, 404, {"error": "Không tìm thấy file bài nộp."})
            return
        pending_marker = get_pending_marker(directory, stored_name)
        if pending_marker.is_symlink():
            send_json(self, 400, {"error": "Trạng thái file không hợp lệ."})
            return
        if pending_marker.is_file():
            try:
                pending_marker.unlink()
            except OSError as error:
                print("Không thể lưu cố định file bài nộp: %s" % error)
                send_json(self, 500, {"error": "Không lưu cố định được file bài nộp."})
                return
            with GROUP_DATA_LOCK:
                group_data = read_group_data()
                task = next((
                    item for item in group_data["tasks"]
                    if isinstance(item, dict) and item.get("id") == task_id
                ), None)
            if task:
                submitter_name = str(user.get("name", task.get("owner", "Người nộp"))) if user else str(task.get("owner", "Người nộp"))
                submitter_email = str(user.get("email", "")).strip() if user else str(task.get("ownerEmail", "")).strip()
                submitted_at = datetime.fromtimestamp(resolved_path.stat().st_mtime).astimezone().isoformat(timespec="seconds")
                try:
                    deadline_at = datetime.fromisoformat(task["deadline"] + "T" + str(task.get("deadlineTime", "23:59")))
                except (KeyError, ValueError):
                    deadline_at = None
                submitted_dt = datetime.fromisoformat(submitted_at)
                if deadline_at is not None:
                    if submitted_dt.tzinfo is not None and deadline_at.tzinfo is None:
                        deadline_at = deadline_at.replace(tzinfo=submitted_dt.tzinfo)
                attempt_match = re.match(r"^lan-(\d{4})-", stored_name)
                attempt = int(attempt_match.group(1)) if attempt_match else 1
                submission = {
                    "attempt": attempt,
                    "submitted_at": submitted_at,
                    "late": deadline_at is not None and datetime.fromisoformat(submitted_at) > deadline_at,
                }
                sent, notification_error = notify_submission_saved(
                    task,
                    submitter_name,
                    submitter_email,
                    "file bài làm",
                    submission,
                )
                if not sent:
                    print("Không gửi được email thông báo bài nộp file: %s" % notification_error)
        send_json(self, 200, {"ok": True, "saved": True})


def main():
    UPLOAD_ROOT.mkdir(parents=True, exist_ok=True)
    address = (
        os.environ.get("HOST", "127.0.0.1"),
        int(os.environ.get("PORT", "8000")),
    )
    server = ThreadingHTTPServer(address, RequestHandler)
    print("Web group task management is running on port %s" % address[1])
    print("Submission directory: %s" % UPLOAD_ROOT)
    if email_is_configured():
        print("Email service is ready via %s." % get_email_provider())
        threading.Thread(target=run_notification_scheduler, daemon=True).start()
    else:
        print("Email is disabled: configure Resend API or SMTP.")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nĐang dừng máy chủ.")
    finally:
        server.server_close()

def open_project(db, app, project_id):
    # Tìm đúng dự án theo project_id
    proj = next((p for p in db["projects"] if p["id"] == project_id), None)

    if proj is None:
        return logout(app)
    else:
        # Làm mới hoàn toàn dữ liệu cũ trước khi nạp dự án mới
        app["current_project_id"] = proj["id"]
        app["tasks_view"] = []
        app["form_inputs"] = {"task_name": "", "member_name": "", "new_title": "", "new_pin": ""}

        # Nạp đúng tên, mã PIN và công việc của riêng dự án này (vd: Dự án 2 -> PIN 2)
        app["current_title"] = proj["title"]
        app["current_pin"] = proj["pin"]
        app["tasks_view"] = list(proj["tasks"])
        return proj


def create_project(db, app, title, pin):
    title = title.strip()
    pin = pin.strip()

    if not title or not pin:
        return {"ok": False, "message": "Vui lòng nhập tên dự án mới và mã PIN riêng."}
    else:
        new_proj = {
            "id": f"proj_{len(db['projects']) + 1}",
            "title": title,
            "pin": pin,
            "owner_email": app["email"],
            "tasks": []
        }
        db["projects"].append(new_proj)
        open_project(db, app, new_proj["id"])
        return {"ok": True, "project": new_proj}


def delete_project(db, app, confirmed):
    proj_id = app.get("current_project_id")
    proj = next((p for p in db["projects"] if p["id"] == proj_id), None)

    if proj is None or not confirmed:
        return {"ok": False, "message": "Chưa xác nhận hoặc không tìm thấy dự án."}
    else:
        db["projects"] = [p for p in db["projects"] if p["id"] != proj_id]
        remaining = [p for p in db["projects"] if p["owner_email"] == app["email"]]

        if len(remaining) > 0:
            open_project(db, app, remaining[0]["id"])
        else:
            logout(app)

        return {"ok": True, "deleted_id": proj_id}


def logout(app):
    app["current_project_id"] = None
    app["current_title"] = ""
    app["current_pin"] = ""
    app["tasks_view"] = []
    return None

if __name__ == "__main__":
    main()
