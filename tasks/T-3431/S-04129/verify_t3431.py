import json

X = -0xD201000000010000
P_KNOWN = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
R_KNOWN = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
G1 = (0x17F1D3A73197D7942695638C4FA9AC0FC3688C4F9774B905A14E3A3F171BAC586C55E83FF97A1AEFFB3AF00ADB22C6BB,
      0x08B3F481E3AAA0F1A09E30ED741D8AE4FCF5E095D5D00AF600DB18CB2C04B3EDD03CC744A2888AE40CAA232946C5E7E1)


def is_probable_prime(n):
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        y = pow(a, d, n)
        if y in (1, n - 1):
            continue
        for _ in range(s - 1):
            y = y * y % n
            if y == n - 1:
                break
        else:
            return False
    return True


def ec_add(A, B, p):
    if A is None:
        return B
    if B is None:
        return A
    if A[0] == B[0]:
        if (A[1] + B[1]) % p == 0:
            return None
        lam = 3 * A[0] * A[0] * pow(2 * A[1], -1, p) % p
    else:
        lam = (B[1] - A[1]) * pow(B[0] - A[0], -1, p) % p
    x = (lam * lam - A[0] - B[0]) % p
    return (x, (lam * (A[0] - x) - A[1]) % p)


def ec_mul(k, A, p):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R


def main():
    x = X
    r = x ** 4 - x ** 2 + 1
    num = (x - 1) ** 2 * r
    assert num % 3 == 0
    p = num // 3 + x
    t = x + 1
    assert p == P_KNOWN and r == R_KNOWN
    assert p.bit_length() == 381 and r.bit_length() == 255
    assert is_probable_prime(p) and is_probable_prime(r)
    order = p + 1 - t
    assert 3 * (p + 1 - t) == (x - 1) ** 2 * r
    assert order == num // 3
    assert order % r == 0
    h1 = order // r
    assert 3 * h1 == (x - 1) ** 2
    assert (G1[1] ** 2 - G1[0] ** 3 - 4) % p == 0
    assert ec_mul(r, G1, p) is None
    assert ec_mul(order, G1, p) is None
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "p_bits": p.bit_length(), "r_bits": r.bit_length(), "r_divides_group_order": True, "cofactor_h1": hex(h1), "generator_order_r": True, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
