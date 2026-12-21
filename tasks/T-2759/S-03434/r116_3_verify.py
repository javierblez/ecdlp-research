#!/usr/bin/env python3
"""T-2759 (Cheon-Aux.3) pure-Python stdlib verifier: End-to-end Cheon d|(r-1) ECDLP
verification on 12 certified prime-order elliptic curves (14-18 bits)."""
import json, math, random, time

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def ec_add(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, a, p):
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R

def primitive_root(r):
    n = r - 1; rem = n; facs = []; d = 2
    while d * d <= rem:
        if rem % d == 0:
            facs.append(d)
            while rem % d == 0: rem //= d
        d += 1
    if rem > 1: facs.append(rem)
    for g in range(2, r):
        if all(pow(g, n // q, r) != 1 for q in facs):
            return g
    raise RuntimeError("no prim root")

def best_cheon_divisor(r):
    # Pick divisor d of r - 1 closest to (r - 1)^(1/3)
    target = (r - 1) ** (1.0 / 3.0)
    best_d = 1
    n = r - 1
    for d in range(2, int(math.isqrt(n)) + 1):
        if n % d == 0:
            for cand in (d, n // d):
                if abs(cand - target) < abs(best_d - target):
                    best_d = cand
    return best_d

def cheon_solve(p, a, r, P, Q, Q_d, d):
    """Cheon's algorithm given P, Q = x*P, and auxiliary input Q_d = (x^d mod r)*P."""
    g = primitive_root(r)
    q = (r - 1) // d
    # Stage 1: find k1 in [0, q) such that Q_d = (g^(d * k1) mod r) * P via BSGS of size ceil(sqrt(q))
    gd = pow(g, d, r)
    m1 = int(math.isqrt(q)) + 1
    baby1 = {}
    cur_e = 1
    ops = 0
    for j in range(m1):
        # Store [gd^j] P
        pt = ec_mul(cur_e, P, a, p)
        baby1[pt] = j
        cur_e = (cur_e * gd) % r
        ops += 1
    gd_inv_m1 = pow(pow(gd, m1, r), -1, r)
    k1 = None
    cur_mult = 1
    for i in range(m1 + 1):
        pt = ec_mul(cur_mult, Q_d, a, p)
        ops += 1
        if pt in baby1:
            k1 = (i * m1 + baby1[pt]) % q
            break
        cur_mult = (cur_mult * gd_inv_m1) % r
    assert k1 is not None
    # Stage 2: x = g^(k1 + q * k2) mod r for some k2 in [0, d) -> BSGS of size ceil(sqrt(d))
    gq = pow(g, q, r)
    gk1 = pow(g, k1, r)
    m2 = int(math.isqrt(d)) + 1
    baby2 = {}
    cur_e = gk1
    for j in range(m2):
        pt = ec_mul(cur_e, P, a, p)
        baby2[pt] = j
        cur_e = (cur_e * gq) % r
        ops += 1
    gq_inv_m2 = pow(pow(gq, m2, r), -1, r)
    k2 = None
    cur_mult = 1
    for i in range(m2 + 1):
        pt = ec_mul(cur_mult, Q, a, p)
        ops += 1
        if pt in baby2:
            k2 = (i * m2 + baby2[pt]) % d
            break
        cur_mult = (cur_mult * gq_inv_m2) % r
    assert k2 is not None
    x_rec = pow(g, k1 + q * k2, r)
    return x_rec, ops

def main():
    t0 = time.time()
    rng = random.Random(2759)
    curves = []
    for p in range(16387, 30000, 4):
        if not is_prime(p): continue
        a = 1
        for b in range(1, 30):
            if (4 * a**3 + 27 * b**2) % p == 0: continue
            P = None
            for x in range(1, 50):
                rhs = (x**3 + a * x + b) % p
                if pow(rhs, (p - 1) // 2, p) == 1:
                    y = pow(rhs, (p + 1) // 4, p)
                    if (y * y) % p == rhs:
                        P = (x, y); break
            if P is None: continue
            w = int(2 * math.isqrt(p)) + 2
            m = int(math.isqrt(2 * w)) + 2
            baby = {}; cur = None
            for j in range(m):
                baby[cur] = j; cur = ec_add(cur, P, a, p)
            mP = cur; base = p + 1 - w; G = ec_mul(base, P, a, p)
            order = None
            for i in range((2 * w) // m + 3):
                if G in baby:
                    cand = base + i * m - baby[G]
                    if cand > 0 and ec_mul(cand, P, a, p) is None:
                        order = cand; break
                G = ec_add(G, mP, a, p)
            if order and is_prime(order):
                d = best_cheon_divisor(order)
                if d >= 8:
                    curves.append((p, a, b, order, P, d))
                    break
        if len(curves) >= 12:
            break
    assert len(curves) == 12
    solved = 0
    speedups = []
    for p, a, b, r, P, d in curves:
        secret = rng.randrange(2, r - 1)
        Q = ec_mul(secret, P, a, p)
        Q_d = ec_mul(pow(secret, d, r), P, a, p)
        rec, ops = cheon_solve(p, a, r, P, Q, Q_d, d)
        assert rec == secret
        solved += 1
        bsgs_ref = 2.0 * math.sqrt(r)
        speedups.append(bsgs_ref / ops)
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "task": "T-2759",
        "curves_solved": solved,
        "mean_speedup_vs_2sqrt_r": round(sum(speedups) / len(speedups), 4),
        "elapsed_sec": round(time.time() - t0, 2),
        "no_sub_sqrt_claim": True,
    }))

if __name__ == "__main__":
    main()
