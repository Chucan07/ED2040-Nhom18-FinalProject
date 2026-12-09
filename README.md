# Hệ thống Quản lý và Nhắc lịch Nộp Bài tập Nhóm (ED2040 - Nhóm 18)

## 1. Mục tiêu
- Xây dựng ứng dụng web bằng Python giúp tự động hóa việc quản lý bài tập nhóm: nhập danh sách lớp, giao việc (Riêng hoặc Chung), nhắc deadline qua email và tổng hợp điểm.
- Đơn giản hóa việc truy cập: Nhóm trưởng đăng nhập bằng Gmail + mã OTP; thành viên chỉ cần nhập *mã PIN 6 chữ số* hoặc mở *link nộp bài riêng* của từng công việc.

## 2. Thành viên nhóm 18
- Phạm Vũ Quỳnh Anh (MSSV: 202511885) – Trưởng nhóm: Backend (server.py), xử lý dữ liệu, kiểm thử.
- Đặng Chúc An (MSSV: 202511881) – Thành viên: Giao diện (index.html), xây dựng chương trình, kiểm thử, quản lý GitHub.

## 3. Cấu trúc thư mục
text
ED2040-Nhom18-FinalProject/
├── server.py               # Máy chủ web, xử lý API, đọc file danh sách & gửi email
├── setup_gmail.py          # Script cấu hình tài khoản Gmail SMTP
├── index.html              # Giao diện web chính
├── manifest.webmanifest    # Cấu hình web app
├── EMAIL_NOTIFICATIONS.md  # Hướng dẫn cài đặt gửi email
├── group_data.json         # Dữ liệu nhóm, thành viên, công việc & điểm
├── email_schedules.json    # Lịch gửi email nhắc hạn tự động
├── danh_sach_lop/          # Chứa file danh sách sinh viên mẫu
├── nop_bai/                # Thư mục lưu bài làm sinh viên nộp lên
└── tests/                  # Mã nguồn kiểm thử
