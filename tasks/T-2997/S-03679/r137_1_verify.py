#!/usr/bin/env python3
import random

# Real parallel distinguished-point (DP) Pollard-rho ECDLP solver (M=4 simulated workers, DP mask = 0x7 -> theta = 1/8)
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

def solve_parallel_dp_rho(G, Q, a, p, r, M=4, dp_mask=0x7, rng=None):
    # Precompute 16 r-adding walk steps R_i = u_i*G + v_i*Q
    steps = []
    for _ in range(16):
        u, v = rng.randrange(1, r), rng.randrange(1, r)
        steps.append((ec_add(ec_mul(u, G, a, p), ec_mul(v, Q, a, p), a, p), u, v))
    dp_table = {}
    workers = []
    for _ in range(M):
        c, d = rng.randrange(1, r), rng.randrange(1, r)
        workers.append([ec_add(ec_mul(c, G, a, p), ec_mul(d, Q, a, p), a, p), c, d])
    total_steps = 0
    for _ in range(5000):
        for w in workers:
            P, c, d = w
            if P is None:
                c, d = rng.randrange(1, r), rng.randrange(1, r)
                w[0], w[1], w[2] = ec_add(ec_mul(c, G, a, p), ec_mul(d, Q, a, p), a, p), c, d
                continue
            idx = P[0] & 15
            S, u, v = steps[idx]
            P = ec_add(P, S, a, p)
            c = (c + u) % r; d = (d + v) % r
            w[0], w[1], w[2] = P, c, d
            total_steps += 1
            if P is not None and (P[0] & dp_mask) == 0:
                if P in dp_table:
                    c0, d0 = dp_table[P]
                    if d != d0:
                        return ((c0 - c) * pow((d - d0) % r, r - 2, r)) % r, total_steps
                else:
                    dp_table[P] = (c, d)
    raise RuntimeError("Failed to find DP collision")

def main():
    p, a, b, r = 1543, 3, 7, 1567
    for x in range(1, p):
        rhs = (x**3 + a*x + b) % p
        if pow(rhs, (p-1)//2, p) == 1:
            G = (x, pow(rhs, (p+1)//4, p))
            if ec_mul(r, G, a, p) is None: break
    rng = random.Random(20261371)
    steps_list = []
    for _ in range(30):
        sk = rng.randrange(1, r)
        Q = ec_mul(sk, G, a, p)
        rec, st = solve_parallel_dp_rho(G, Q, a, p, r, M=4, dp_mask=0x7, rng=rng)
        assert rec == sk
        steps_list.append(st)
    mean_st = sum(steps_list) / len(steps_list)
    print(f"PASS: R137.1 solved 30/30 real ECDLP instances via M=4 parallel DP Pollard-rho (p={p}, r={r}, mean total steps={mean_st:.1f}, sqrt(pi*r/2)={((3.14159*r/2)**0.5):.1f})")

if __name__ == "__main__":
    main()
