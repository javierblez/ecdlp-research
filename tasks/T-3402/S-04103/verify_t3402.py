import hashlib
import json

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


def main():
    assert is_prime(N)
    P = find_generator()
    assert mul(N, P) is None
    jp = [mul(j, P) for j in JUMPS]
    runs = 0
    total_steps = 0
    for t in range(20):
        start = int.from_bytes(hashlib.sha256(f"start:{t}".encode()).digest()[:4], "big") % 3000
        X = mul(start, P)
        d = 0
        seen = {X: d}
        for _ in range(300):
            i = 0 if X is None else X[0] % len(JUMPS)
            s = JUMPS[i]
            assert s >= 1
            X = ec_add(X, jp[i])
            nd = d + s
            assert d < nd
            d = nd
            assert d < N
            assert X not in seen
            seen[X] = d
            total_steps += 1
        assert len(seen) == 301
        runs += 1
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "group_order": N, "runs": runs, "steps_checked": total_steps, "self_cycles": 0, "no_sub_sqrt_claim": True}, separators=(",", ":")))


main()
