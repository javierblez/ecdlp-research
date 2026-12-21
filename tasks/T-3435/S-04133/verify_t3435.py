import hashlib
import json

p, A, B = 10009, 1, 8
N = 10099


def ec_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    if P[0] == Q[0]:
        if (P[1] + Q[1]) % p == 0:
            return None
        lam = (3 * P[0] * P[0] + A) * pow(2 * P[1], -1, p) % p
    else:
        lam = (Q[1] - P[1]) * pow(Q[0] - P[0], -1, p) % p
    x = (lam * lam - P[0] - Q[0]) % p
    return (x, (lam * (P[0] - x) - P[1]) % p)


def mul(k, P):
    k %= N
    R = None
    T = P
    while k:
        if k & 1:
            R = ec_add(R, T)
        T = ec_add(T, T)
        k >>= 1
    return R


def is_prime(n):
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return n > 1


def Hh(s):
    return int.from_bytes(hashlib.sha256(s.encode()).digest()[:4], "big")


def main():
    assert is_prime(N)
    G = next((x, y) for x in range(p) for y in range(p) if (y * y - x ** 3 - A * x - B) % p == 0 and x > 0)
    assert mul(N, G) is None
    recovered = 0
    for i in range(25):
        h = Hh(f"h:{i}") % (N - 1) + 1
        Hp = mul(h, G)
        m1, r1, m2 = (Hh(f"{n}:{i}") % N for n in ("m1", "r1", "m2"))
        r2 = (m1 - m2 + r1 * h) * pow(h, -1, N) % N
        assert (r2 - r1) % N != 0
        assert ec_add(mul(m1, G), mul(r1, Hp)) == ec_add(mul(m2, G), mul(r2, Hp))
        inv = pow(r2 - r1, -1, N)
        q = ((r2 - r1) * inv - 1) // N
        assert (r2 - r1) * inv == 1 + N * q
        k = (m1 - m2) * inv
        assert mul(k, G) == Hp
        assert k % N == h
        recovered += 1
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "group_order": N, "recovered": recovered, "total": 25, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
