#!/usr/bin/env python3
"""
T-2724: Pollard-rho step-set Sidon bias at 18-22 bits:
20 certified prime-order elliptic curves (5 each at 18, 19, 20, 21 bits),
50 paired Pollard-rho solves per curve (1,000 Sidon + 1,000 random = 2,000 exact ECDLP recoveries),
m = 16 step sets, 95% bootstrap CI on pooled Sidon/random mean-ops ratio.
100% pure-Python stdlib verifier (< 60s).
"""
import json, math, random, time

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    if n % 3 == 0: return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0: return False
        d += 6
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

def find_prime_curves():
    curves = []
    for bits in [18, 19, 20, 21]:
        found = 0
        p = (1 << (bits - 1)) + 3
        while found < 5:
            if p % 4 == 3 and is_prime(p):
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
                        curves.append((bits, p, a, b, order, P))
                        found += 1
                        break
            p += 4
    return curves

def is_sidon_mod(S, r):
    diffs = set()
    for i, a in enumerate(S):
        for j, b in enumerate(S):
            if i != j:
                d = (a - b) % r
                if d in diffs: return False
                diffs.add(d)
    return True

def find_sidon(r, m, rng):
    for _ in range(100):
        S = [rng.randrange(1, r)]
        diffs = set()
        for _ in range(m * 20):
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
                    assert is_sidon_mod(S, r)
                    return S
    raise RuntimeError("no sidon")

def rho_solve(p, a, r, P, Q, step_a, step_b, seed):
    m = len(step_a)
    steps_P = [ec_add(ec_mul(step_a[i], P, a, p), ec_mul(step_b[i], Q, a, p), a, p) for i in range(m)]
    rng = random.Random(seed)
    a0 = rng.randrange(1, r); b0 = rng.randrange(1, r)
    X0 = ec_add(ec_mul(a0, P, a, p), ec_mul(b0, Q, a, p), a, p)
    tX, ta, tb = X0, a0, b0
    hX, ha, hb = X0, a0, b0
    ops = 0
    while True:
        # Tortoise
        idx = (0 if tX is None else (tX[0] ^ (tX[1] << 1))) & 15
        tX = ec_add(tX, steps_P[idx], a, p)
        ta = (ta + step_a[idx]) % r; tb = (tb + step_b[idx]) % r
        # Hare x2
        idx = (0 if hX is None else (hX[0] ^ (hX[1] << 1))) & 15
        hX = ec_add(hX, steps_P[idx], a, p)
        ha = (ha + step_a[idx]) % r; hb = (hb + step_b[idx]) % r
        idx = (0 if hX is None else (hX[0] ^ (hX[1] << 1))) & 15
        hX = ec_add(hX, steps_P[idx], a, p)
        ha = (ha + step_a[idx]) % r; hb = (hb + step_b[idx]) % r
        ops += 3
        if tX == hX:
            db = (tb - hb) % r
            if db != 0:
                return ops, ((ha - ta) * pow(db, -1, r)) % r
            a0 = rng.randrange(1, r); b0 = rng.randrange(1, r)
            X0 = ec_add(ec_mul(a0, P, a, p), ec_mul(b0, Q, a, p), a, p)
            tX, ta, tb = X0, a0, b0
            hX, ha, hb = X0, a0, b0

def main():
    t0 = time.time()
    curves = find_prime_curves()
    assert len(curves) == 20
    rng = random.Random(27242026)
    m = 16
    sidon_norm = []
    rand_norm = []
    by_bits = {18: ([], []), 19: ([], []), 20: ([], []), 21: ([], [])}
    total_solves = 0
    for c_idx, (bits, p, a, b, r, P) in enumerate(curves):
        sr = math.sqrt(r)
        S_a = find_sidon(r, m, rng)
        S_b = [rng.randrange(1, r) for _ in range(m)]
        R_a = rng.sample(range(1, r), m)
        R_b = [rng.randrange(1, r) for _ in range(m)]
        for tr in range(50):
            secret = rng.randrange(2, r - 1)
            Q = ec_mul(secret, P, a, p)
            op_s, rec_s = rho_solve(p, a, r, P, Q, S_a, S_b, 10000 * c_idx + tr)
            op_r, rec_r = rho_solve(p, a, r, P, Q, R_a, R_b, 20000 * c_idx + tr)
            assert rec_s == secret and rec_r == secret
            total_solves += 2
            ns = op_s / sr; nr = op_r / sr
            sidon_norm.append(ns); rand_norm.append(nr)
            by_bits[bits][0].append(ns); by_bits[bits][1].append(nr)

    mean_s = sum(sidon_norm) / len(sidon_norm)
    mean_r = sum(rand_norm) / len(rand_norm)
    ratio = mean_s / mean_r
    # 1,000-replicate paired bootstrap 95% CI on pooled ratio
    boot_rng = random.Random(9992724)
    n_pairs = len(sidon_norm)
    boot_ratios = []
    for _ in range(1000):
        ss = 0.0; rr = 0.0
        for _ in range(n_pairs):
            i = boot_rng.randrange(n_pairs)
            ss += sidon_norm[i]; rr += rand_norm[i]
        boot_ratios.append(ss / rr)
    boot_ratios.sort()
    ci_lo, ci_hi = boot_ratios[25], boot_ratios[975]

    if ratio <= 0.95 and ci_hi < 0.98:
        verdict = "supports"
    elif ratio >= 0.98 and ci_lo > 0.95:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    strata = {}
    for b, (sl, rl) in by_bits.items():
        ms = sum(sl) / len(sl); mr = sum(rl) / len(rl)
        strata[f"{b}b"] = {
            "mean_sidon_over_sqrt_r": round(ms, 4),
            "mean_rand_over_sqrt_r": round(mr, 4),
            "ratio": round(ms / mr, 4),
        }

    out = {
        "task": "T-2724",
        "no_sub_sqrt_claim": True,
        "verdict": verdict,
        "curves_tested": len(curves),
        "total_ecdlp_solves": total_solves,
        "mean_ops_over_sqrt_r_sidon": round(mean_s, 4),
        "mean_ops_over_sqrt_r_random": round(mean_r, 4),
        "pooled_sidon_over_random_ratio": round(ratio, 4),
        "bootstrap_95_ci": [round(ci_lo, 4), round(ci_hi, 4)],
        "by_bits": strata,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    print("ECDLP_RESULT_JSON=" + json.dumps(out))

if __name__ == "__main__":
    main()
