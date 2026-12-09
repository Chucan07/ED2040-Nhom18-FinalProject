from datetime import datetime

# 1. Tạo một danh sách rỗng để lưu các công việc
danh_sach_viec = []

while True:
    print("\n--- QUẢN LÝ BÀI TẬP NHÓM ---")
    print("1. Thêm công việc mới")
    print("2. Xem tất cả công việc & Nhắc lịch gấp")
    print("3. Thoát chương trình")

    chon = input("Nhập lựa chọn của bạn (1/2/3): ")

    # Chức năng 1: Nhập liệu
    if chon == "1":
        ten = input("Nhập tên công việc: ")
        nguoi_lam = input("Nhập tên người phụ trách: ")
        han_nop = input("Nhập hạn nộp (định dạng Năm-Tháng-Ngày, VD 2026-11-26): ")

        # Lưu công việc dưới dạng một từ điển (dictionary)
        viec_moi = {
            "ten": ten,
            "nguoi_lam": nguoi_lam,
            "han_nop": han_nop,
        }
        danh_sach_viec.append(viec_moi)
        print("-> Đã thêm công việc thành công!")

    # Chức năng 2: Hiển thị và tự động nhắc lịch
    elif chon == "2":
        print("\n=== DANH SÁCH CÔNG VIỆC ===")
        if len(danh_sach_viec) == 0:
            print("Chưa có công việc nào!")
        else:
            # Lấy ngày hôm nay dạng chuỗi 'YYYY-MM-DD' để so sánh trực tiếp
            hom_nay = datetime.now().strftime("%Y-%m-%d")

            for viec in danh_sach_viec:
                thong_bao = ""
                # So sánh chuỗi ngày tháng đơn giản
                if viec["han_nop"] < hom_nay:
                    thong_bao = " [CẢNH BÁO: ĐÃ QUÁ HẠN!]"
                elif viec["han_nop"] == hom_nay:
                    thong_bao = " [NHẮC LỊCH: HẠN NỘP HÔM NAY!]"

                print(
                    f"- {viec['ten']} | Phụ trách: {viec['nguoi_lam']} | Hạn: {viec['han_nop']}{thong_bao}"
                )

    # Chức năng 3: Thoát
    elif chon == "3":
        print("Đã thoát chương trình.")
        break
    else:
        print("Lựa chọn không hợp lệ, vui lòng nhập lại!")
        