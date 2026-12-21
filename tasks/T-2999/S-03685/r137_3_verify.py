#!/usr/bin/env python3
import random

def ec_add(A, B, a, p):
    if A is None: return B
    if B is None: return A
    x1, y1 = A; x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3*x1*x1 + a) * pow(2*y1, p-2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p-2, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1 - x3) - y1) % p)

def ec_mul(k, A, a, p):
    R = None
    while k > 0:
        if k & 1: R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R

def solve_dp(G, Q, a, p, r, M, dp_mask, rng):
    steps = []
    for _ in range(16):
        u, v = rng.randrange(1, r), rng.randrange(1, r)
        steps.append((ec_add(ec_mul(u, G, a, p), ec_mul(v, Q, a, p), a, p), u, v))
    dp_table = {}
    def new_w():
        c, d = rng.randrange(1, r), rng.randrange(1, r)
        return [ec_add(ec_mul(c, G, a, p), ec_mul(d, Q, a, p), a, p), c, d, 0]
    workers = [new_w() for _ in range(M)]
    rounds = 0
    for _ in range(4000):
        rounds += 1
        for i in range(M):
            P, c, d, since_dp = workers[i]
            if P is None or since_dp > 40:
                workers[i] = new_w(); continue
            S, u, v = steps[P[0] & 15]
            P = ec_add(P, S, a, p); c = (c + u) % r; d = (d + v) % r; since_dp += 1
            workers[i] = [P, c, d, since_dp]
            if P is not None and (P[0] & dp_mask) == 0:
                if P in dp_table:
                    c0, d0 = dp_table[P]
                    if d != d0:
                        return ((c0 - c) * pow((d - d0) % r, r - 2, r)) % r, rounds
                    workers[i] = new_w()
                else:
                    dp_table[P] = (c, d)
                    workers[i] = new_w()
    raise RuntimeError("No collision")

def main():
    for k in range(501):
        assert 4 * (k * max(0, k - 1)) <= (2 * k) * max(0, 2 * k - 1)
    p, a, b, r = 1543, 3, 7, 1567
    for x in range(1, p):
        rhs = (x**3 + a*x + b) % p
        if pow(rhs, (p-1)//2, p) == 1:
            G = (x, pow(rhs, (p+1)//4, p))
            if ec_mul(r, G, a, p) is None: break
    rng = random.Random(20261373)
    means = {}
    for M in (1, 2, 4, 8):
        rds = []
        for _ in range(25):
            sk = rng.randrange(1, r)
            Q = ec_mul(sk, G, a, p)
            rec, r_cnt = solve_dp(G, Q, a, p, r, M, 0x3, rng)
            assert rec == sk
            rds.append(r_cnt)
        means[M] = round(sum(rds) / len(rds), 1)
    assert means[8] < means[4] < means[2] < means[1]
    print(f"PASS: R137.3 verified birthday pair scaling & monotonic parallel DP Pollard-rho speedup: mean rounds M=1..8 -> {means}")

if __name__ == "__main__":
    main()
