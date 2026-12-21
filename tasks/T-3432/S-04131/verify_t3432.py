import json

X = -0xD201000000010000
P_KNOWN = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB


def main():
    x = X
    r = x ** 4 - x ** 2 + 1
    three_p = (x - 1) ** 2 * r + 3 * x
    assert three_p % 3 == 0
    p = three_p // 3
    assert p == P_KNOWN and p.bit_length() == 381
    assert 4 * three_p == 3 * (x + 1) ** 2 + (x - 1) ** 2 * (2 * x * x - 1) ** 2
    t = x + 1
    w = (x - 1) * (2 * x * x - 1)
    assert w % 3 == 0
    v = w // 3
    assert 4 * p == t * t + 3 * v * v
    assert 12 * p == 3 * t * t + w * w
    assert p % 3 == 1
    assert 4 * (p + 1 - t) == (t - 2) ** 2 + 3 * v * v
    assert (p + 1 - t) * 3 == (x - 1) ** 2 * r
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "p_bits": p.bit_length(), "t_bits": abs(t).bit_length(), "v_bits": abs(v).bit_length(), "cornacchia_4p_eq_t2_plus_3v2": True, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
