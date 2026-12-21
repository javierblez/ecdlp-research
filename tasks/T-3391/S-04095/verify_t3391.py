import hashlib
import json
import math

p, A, B = 10009, 1, 8
N = 10099


def ec_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def neg(P):
    return None if P is None else (P[0], (-P[1]) % p)


def mul(k, P):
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


def count_points():
    sq = {}
    for y in range(p):
        sq[y * y % p] = sq.get(y * y % p, 0) + 1
    return 1 + sum(sq.get((x ** 3 + A * x + B) % p, 0) for x in range(p))


def bsgs(P, Q, n):
    m = math.isqrt(n - 1) + 1
    baby = {}
    T = None
    for j in range(m):
        baby.setdefault(T, j)
        T = ec_add(T, P)
    giant = neg(mul(m, P))
    R = Q
    for i in range(m + 1):
        if R in baby:
            k = (i * m + baby[R]) % n
            if mul(k, P) == Q:
                return k
        R = ec_add(R, giant)
    return None


def main():
    assert (4 * A ** 3 + 27 * B * B) % p != 0
    order = count_points()
    assert order == N and is_prime(N) and abs(order - (p + 1)) <= 2 * math.sqrt(p)
    P = None
    for x in range(p):
        rhs = (x ** 3 + A * x + B) % p
        ys = [y for y in range(p) if y * y % p == rhs] if rhs and pow(rhs, (p - 1) // 2, p) == 1 else []
        if ys:
            P = (x, ys[0])
            break
    assert mul(N, P) is None and P is not None
    ok = 0
    for t in range(30):
        k = int.from_bytes(hashlib.sha256(f"bsgs:{t}".encode()).digest()[:4], "big") % (N - 1) + 1
        Q = mul(k, P)
        assert bsgs(P, Q, N) == k
        ok += 1
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "group_order": order, "order_prime": True, "recovered": ok, "total": 30, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
