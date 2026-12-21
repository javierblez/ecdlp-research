import hashlib
import json
import math

p, A, B = 10009, 1, 8
N = 10099
JUMPS = [1 << i for i in range(7)]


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


def jump_index(X):
    return 0 if X is None else X[0] % len(JUMPS)


def kangaroo(P, Q, lo, w, tame_len=400, wild_len=2500, max_retry=40):
    hi = lo + w
    jp = [mul(j, P) for j in JUMPS]
    tame = {}
    X = mul(hi, P)
    d = 0
    tame[X] = d
    for _ in range(tame_len):
        i = jump_index(X)
        X = ec_add(X, jp[i])
        d += JUMPS[i]
        tame[X] = d
    for r in range(max_retry):
        dW = r * 3
        Wp = ec_add(Q, mul(dW, P))
        for _ in range(wild_len):
            if Wp in tame:
                dT = tame[Wp]
                k = hi + dT - dW
                if lo <= k <= hi and mul(k, P) == Q:
                    return k, dT, dW
                break
            i = jump_index(Wp)
            Wp = ec_add(Wp, jp[i])
            dW += JUMPS[i]
    return None


def main():
    assert is_prime(N)
    P = find_generator()
    assert mul(N, P) is None
    ok = 0
    for t in range(25):
        lo = int.from_bytes(hashlib.sha256(f"lo:{t}".encode()).digest()[:4], "big") % 5000
        w = 2000
        k = lo + int.from_bytes(hashlib.sha256(f"k:{t}".encode()).digest()[:4], "big") % (w + 1)
        Q = mul(k, P)
        res = kangaroo(P, Q, lo, w)
        assert res is not None and res[0] == k
        T = mul(lo + w + res[1], P)
        W = ec_add(Q, mul(res[2], P))
        assert T == W
        ok += 1
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "group_order": N, "recovered": ok, "total": 25, "interval_width": 2000, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
