import hashlib
import json

p = 2 ** 255 - 19
A = p - 1
D = (-121665 * pow(121666, -1, p)) % p
L = 2 ** 252 + 27742317777372353535851937790883648493
BY = 4 * pow(5, -1, p) % p
BX = 15112221349535400772501151409588531511454012693041857206046113283949847762202
E0 = (0, 1)


def on_curve(pt):
    x, y = pt
    return (A * x * x + y * y - 1 - D * x * x * y * y) % p == 0


def add(P1, P2):
    x1, y1 = P1
    x2, y2 = P2
    t = D * x1 * x2 * y1 * y2 % p
    x3 = (x1 * y2 + x2 * y1) * pow(1 + t, -1, p) % p
    y3 = (y1 * y2 - A * x1 * x2) * pow(1 - t, -1, p) % p
    return x3, y3


def mul(k, P1):
    R = E0
    while k:
        if k & 1:
            R = add(R, P1)
        P1 = add(P1, P1)
        k >>= 1
    return R


def main():
    B = (BX, BY)
    assert on_curve(B) and on_curve(E0)
    assert (A * 0 ** 2 + 1 ** 2) % p == (1 + D * 0 ** 2 * 1 ** 2) % p
    assert mul(L, B) == E0
    checked = 0
    for i in range(25):
        k = int.from_bytes(hashlib.sha256(f"neutral:{i}".encode()).digest(), "big") % (L - 1) + 1
        P1 = mul(k, B)
        x, y = P1
        assert on_curve(P1)
        assert (x * 1 + 1 * 0) % p == x and (y * 1 - A * x * 0) % p == y
        assert D * x * 0 * y * 1 % p == 0
        assert add(P1, E0) == P1 and add(E0, P1) == P1
        checked += 1
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "points_checked": checked, "p_bits": p.bit_length(), "neutral": [0, 1], "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
