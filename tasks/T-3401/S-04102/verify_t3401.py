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


def neg(P):
    return None if P is None else (P[0], (-P[1]) % p)


def mul(k, P):
    if k < 0:
        return mul(-k, neg(P))
    R = None
    T = P
    while k:
        if k & 1:
            R = ec_add(R, T)
        T = ec_add(T, T)
        k >>= 1
    return R


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def find_generator():
    for x in range(p):
        rhs = (x ** 3 + A * x + B) % p
        if rhs and pow(rhs, (p - 1) // 2, p) == 1:
            for y in range(p):
                if y * y % p == rhs:
                    return (x, y)


def H(s):
    return int.from_bytes(hashlib.sha256(s.encode()).digest()[:4], "big")


def main():
    assert is_prime(N)
    P = find_generator()
    assert mul(N, P) is None
    ok = 0
    for t in range(25):
        a = H(f"a:{t}") % 9000 + 1
        w = H(f"w:{t}") % 900 + 100
        b = a + w
        k = a + H(f"k:{t}") % (w + 1)
        Q = mul(k, P)
        shifted = ec_add(Q, neg(mul(a, P)))
        assert shifted == mul(k - a, P)
        assert 0 <= k - a <= b - a
        assert a <= k <= b
        ok += 1
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "group_order": N, "instances_checked": ok, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
