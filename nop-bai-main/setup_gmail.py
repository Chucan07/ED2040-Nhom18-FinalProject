import getpass
import json
import os
from pathlib import Path
import re
import tempfile


EMAIL_CONFIG_FILE = Path.home() / ".config" / "bai_tap_nhom" / "email.json"
EMAIL_PATTERN = re.compile(r"^[^@\s]{1,120}@[^@\s]{1,190}\.[^@\s]{2,}$")


def save_config(config):
    directory = EMAIL_CONFIG_FILE.parent
    directory.mkdir(parents=True, exist_ok=True, mode=0o700)
    os.chmod(directory, 0o700)
    file_descriptor, temporary_name = tempfile.mkstemp(
        prefix=".email-",
        suffix=".tmp",
        dir=directory,
    )
    temporary_path = Path(temporary_name)
    try:
        with os.fdopen(file_descriptor, "w", encoding="utf-8") as file_stream:
            json.dump(config, file_stream, ensure_ascii=False)
            file_stream.write("\n")
        os.chmod(temporary_path, 0o600)
        os.replace(temporary_path, EMAIL_CONFIG_FILE)
        os.chmod(EMAIL_CONFIG_FILE, 0o600)
    finally:
        if temporary_path.exists():
            temporary_path.unlink()


def main():
    print("Cấu hình Gmail SMTP (không gửi mật khẩu qua chat).")
    print("Tài khoản phải bật Xác minh 2 bước và dùng App Password của Google.")
    email = input("Địa chỉ Gmail gửi thông báo: ").strip().lower()
    if not EMAIL_PATTERN.fullmatch(email):
        raise ValueError("Địa chỉ email không hợp lệ.")

    app_password = "".join(getpass.getpass("App Password (nội dung sẽ được ẩn): ").split())
    if not re.fullmatch(r"[A-Za-z0-9]{16}", app_password):
        raise ValueError("App Password phải gồm 16 chữ cái hoặc chữ số.")
    confirmation = getpass.getpass("Nhập lại App Password: ")
    if "".join(confirmation.split()) != app_password:
        raise ValueError("Hai lần nhập App Password không khớp.")

    save_config({
        "SMTP_HOST": "smtp.gmail.com",
        "SMTP_PORT": 587,
        "SMTP_USERNAME": email,
        "SMTP_PASSWORD": app_password,
        "SMTP_FROM_EMAIL": email,
        "SMTP_FROM_NAME": "Quản lý bài tập nhóm",
        "SMTP_USE_SSL": False,
    })
    print("Đã lưu cấu hình riêng tư tại: %s" % EMAIL_CONFIG_FILE)
    print("Đóng máy chủ đang chạy rồi khởi động lại để áp dụng cấu hình.")


if __name__ == "__main__":
    main()
