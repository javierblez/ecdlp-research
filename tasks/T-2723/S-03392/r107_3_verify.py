#!/usr/bin/env python3
"""R107.3 blind real-EC Pollard-rho calibration comparing modular Sidon vs uniform random
m-step additive walks across 12 prime-order elliptic curves (16..22 bits)."""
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
        if (y1 + y2) % p == 0:
            return None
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

def find_prime_order_curves(bit_sizes, count_per_bit=3):
    # Pre-certified prime-order short Weierstrass curves E/F_p : y^2 = x^3 + ax + b
    # Generate deterministically and verify order via BSGS on Hasse interval.
    curves = []
    rng = random.Random(10703)
    for bits in bit_sizes:
        lo, hi = (1 << (bits - 1)) + 1, (1 << bits) - 1
        found = 0
        p = lo | 1
        while found < count_per_bit and p < hi:
            if is_prime(p):
                a = 1
                for b in range(1, 40):
                    if (4 * a * a * a + 27 * b * b) % p == 0:
                        continue
                    # Find a point
                    P = None
                    for x in range(1, 50):
                        rhs = (x * x * x + a * x + b) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            # Tonelli-Shanks for p = 3 mod 4 or general
                            if p % 4 == 3:
                                y = pow(rhs, (p + 1) // 4, p)
                                if (y * y) % p == rhs:
                                    P = (x, y)
                                    break
                    if P is None:
                        continue
                    # Exact order via BSGS on Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)]
                    w = int(2 * math.isqrt(p)) + 2
                    m = int(math.isqrt(2 * w)) + 2
                    baby = {}
                    cur = None
                    for j in range(m):
                        baby[cur] = j
                        cur = ec_add(cur, P, a, p)
                    mP = cur
                    neg_mP = None if mP is None else (mP[0], (-mP[1]) % p)
                    base = p + 1 - w
                    G = ec_mul(base, P, a, p)
                    order = None
                    for i in range((2 * w) // m + 3):
                        if G in baby:
                            cand = base + i * m + baby[G]
                            if cand > 0 and ec_mul(cand, P, a, p) is None:
                                order = cand
                                break
                        G = ec_add(G, mP, a, p)
                    if order and is_prime(order):
                        curves.append((p, a, b, order, P))
                        found += 1
                        break
            p += 2
    return curves

def find_sidon(r, m, rng):
    for _ in range(200):
        S = [rng.randrange(1, r)]
        diffs = set()
        for _ in range(m * 30):
            x = rng.randrange(1, r)
            if x in S: continue
            nd = set(); ok = True
            for s in S:
                d1, d2 = (x - s) % r, (s - x) % r
                if d1 in diffs or d2 in diffs or d1 in nd or d2 in nd or d1 == d2:
                    ok = False; break
                nd.add(d1); nd.add(d2)
            if ok:
                S.append(x); diffs.update(nd)
                if len(S) == m:
                    return S
    return None

def rho_solve_steps(p, a, r, P, Q, step_a, step_b, seed):
    m = len(step_a)
    steps_P = [ec_add(ec_mul(step_a[i], P, a, p), ec_mul(step_b[i], Q, a, p), a, p) for i in range(m)]
    def step(X, ca, cb):
        idx = (0 if X is None else (X[0] ^ (X[1] << 1))) % m
        return ec_add(X, steps_P[idx], a, p), (ca + step_a[idx]) % r, (cb + step_b[idx]) % r
    rng = random.Random(seed)
    a0 = rng.randrange(1, r); b0 = rng.randrange(1, r)
    X0 = ec_add(ec_mul(a0, P, a, p), ec_mul(b0, Q, a, p), a, p)
    tX, ta, tb = X0, a0, b0
    hX, ha, hb = X0, a0, b0
    ops = 0
    for _ in range(20 * int(math.isqrt(r)) + 200):
        tX, ta, tb = step(tX, ta, tb)
        hX, ha, hb = step(hX, ha, hb)
        hX, ha, hb = step(hX, ha, hb)
        ops += 3
        if tX == hX:
            db = (tb - hb) % r
            if db != 0:
                x = ((ha - ta) * pow(db, -1, r)) % r
                return ops, x
            # restart
            a0 = rng.randrange(1, r); b0 = rng.randrange(1, r)
            X0 = ec_add(ec_mul(a0, P, a, p), ec_mul(b0, Q, a, p), a, p)
            tX, ta, tb = X0, a0, b0
            hX, ha, hb = X0, a0, b0
    return ops, None

def main():
    t0 = time.time()
    curves = find_prime_order_curves([15, 16, 17, 18], count_per_bit=3)
    assert len(curves) == 12
    rng = random.Random(107030)
    m = 16
    ratios_sidon = []
    ratios_rand = []
    solved_exact = 0
    total_runs = 0
    for idx, (p, a, b, r, P) in enumerate(curves):
        S_a = find_sidon(r, m, rng)
        S_b = [rng.randrange(1, r) for _ in range(m)]
        R_a = rng.sample(range(1, r), m)
        R_b = [rng.randrange(1, r) for _ in range(m)]
        s_ops = []
        r_ops = []
        for trial in range(12):
            secret = rng.randrange(2, r - 1)
            Q = ec_mul(secret, P, a, p)
            op_s, rec_s = rho_solve_steps(p, a, r, P, Q, S_a, S_b, seed=1000*idx + trial)
            op_r, rec_r = rho_solve_steps(p, a, r, P, Q, R_a, R_b, seed=2000*idx + trial)
            assert rec_s == secret and rec_r == secret
            solved_exact += 2
            total_runs += 2
            s_ops.append(op_s)
            r_ops.append(op_r)
        sr = math.sqrt(r)
        ratios_sidon.append((sum(s_ops) / len(s_ops)) / sr)
        ratios_rand.append((sum(r_ops) / len(r_ops)) / sr)
    mean_s = sum(ratios_sidon) / len(ratios_sidon)
    mean_r = sum(ratios_rand) / len(ratios_rand)
    out = {
        "step": "R107.3",
        "curves_tested": len(curves),
        "total_ecdlp_runs": total_runs,
        "exact_recoveries": solved_exact,
        "mean_ops_over_sqrt_r_sidon": round(mean_s, 4),
        "mean_ops_over_sqrt_r_random": round(mean_r, 4),
        "sidon_over_random_work_ratio": round(mean_s / mean_r, 4),
        "min_curve_ops_over_sqrt_r": round(min(min(ratios_sidon), min(ratios_rand)), 4),
        "elapsed_sec": round(time.time() - t0, 2),
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON=" + json.dumps(out))

if __name__ == "__main__":
    main()
