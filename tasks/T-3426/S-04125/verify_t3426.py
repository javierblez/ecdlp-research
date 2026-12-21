import json

X = 0x44E992B44A6909F1
P_KNOWN = 0x30644E72E131A029B85045B68181585D97816A916871CA8D3C208C16D87CFD47
N_KNOWN = 0x30644E72E131A029B85045B68181585D2833E84879B9709143E1F593F0000001


def is_probable_prime(n):
    if n < 2:
        return False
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
    p = 36 * x ** 4 + 36 * x ** 3 + 24 * x ** 2 + 6 * x + 1
    n = 36 * x ** 4 + 36 * x ** 3 + 18 * x ** 2 + 6 * x + 1
    t = 6 * x ** 2 + 1
    q = 36 * x ** 4 - 36 * x ** 3 + 18 * x ** 2 - 6 * x + 1
    assert p == P_KNOWN and n == N_KNOWN
    assert p.bit_length() == 254 and n.bit_length() == 254
    assert is_probable_prime(p) and is_probable_prime(n)
    assert p + 1 - t == n
    phi12 = (t - 1) ** 4 - (t - 1) ** 2 + 1
    assert phi12 == n * q
    assert phi12 % n == 0
    assert pow(p, 12, n) == 1
    assert all(pow(p, k, n) != 1 for k in (1, 2, 3, 4, 6))
    assert (pow(p, 4, n) - pow(p, 2, n) + 1) % n == 0
    G = (1, 2)
    assert (G[1] ** 2 - G[0] ** 3 - 3) % p == 0
    assert ec_mul(n, G, p) is None
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "p_bits": p.bit_length(), "n_bits": n.bit_length(), "phi12_divisible_by_n": True, "embedding_degree": 12, "generator_order_n": True, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
