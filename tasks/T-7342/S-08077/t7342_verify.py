#!/usr/bin/env python3
# T-7342: pure-stdlib test of the non-anomalous p-adic minimal-x Hensel-lift barrier.
# Complete homogeneous projective addition over Z/p^2 on Y^2 Z = X^3 + a X Z^2 + b Z^3.
import json, math, random, time

SEED, N_CURVES, N_SCALARS = 80801, 12, 500

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    if n % 3 == 0: return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0: return False
        d += 6
    return True

# E(F_p): affine group law
def padd(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def pneg(P, p): return None if P is None else (P[0], (-P[1]) % p)

def pmul(n, P, a, p):
    R, Q = None, P
    while n:
        if n & 1: R = padd(R, Q, a, p)
        Q = padd(Q, Q, a, p); n >>= 1
    return R

def point_from_x(x, a, b, p):
    rhs = (x * x % p * x + a * x + b) % p
    if rhs == 0: return None
    y = pow(rhs, (p + 1) // 4, p)  # p == 3 mod 4
    return (x, y) if y * y % p == rhs else None

def hasse_bsgs_prime_order(P, a, p):
    # Any prime m in [L,U] with [m]P=O divides #E; for 18-bit p, 2L>U so #E=m.
    s = math.isqrt(p)
    L, U = max(1, p + 1 - 2 * s - 2), p + 1 + 2 * s + 2
    W = U - L; S = math.isqrt(W) + 1
    baby, cur = {}, None
    for j in range(S):
        if cur not in baby: baby[cur] = j
        cur = padd(cur, P, a, p)
    step, A = cur, pmul(L, P, a, p)
    for i in range(W // S + 2):
        j = baby.get(pneg(A, p))
        if j is not None:
            m = L + i * S + j
            if L <= m <= U and is_prime(m) and pmul(m, P, a, p) is None:
                return m
        A = padd(A, step, a, p)
    return None

# E(Z/p^2 Z), normalized homogeneous (X:Y:Z): affine (x:y:1), kernel/identity (p*u:1:0).
def padd_p2(P, Q, a, p):
    m = p * p; X1, Y1, Z1 = P; X2, Y2, Z2 = Q
    if Z1 == 0 and Z2 == 0:
        return ((X1 + X2) % m, 1, 0)
    if Z1 == 0:
        x, y, Xd = X2, Y2, X1 % m
        return ((x - 2 * y * Xd) % m, (y - (3 * x * x + a) * Xd) % m, 1)
    if Z2 == 0:
        return padd_p2(Q, P, a, p)
    x1, y1, x2, y2 = X1, Y1, X2, Y2
    if (x2 - x1) % p != 0:
        lam = (y2 - y1) * pow((x2 - x1) % m, -1, m) % m
        x3 = (lam * lam - x1 - x2) % m
        return (x3, (lam * (x1 - x3) - y1) % m, 1)
    if (y2 - y1) % p != 0:
        return ((-(x2 - x1) * pow((y2 - y1) % m, -1, m)) % m, 1, 0)
    if (x2 - x1) % m == 0 and (y2 - y1) % m == 0:
        return pdouble_p2(P, a, p)
    Xd = (-(x2 - x1) * pow((y2 + y1) % m, -1, m)) % m
    return padd_p2((Xd, 1, 0), pdouble_p2(P, a, p), a, p)

def pneg_p2(P, p):
    X, Y, Z = P; m = p * p
    return ((-X) % m, 1, 0) if Z == 0 else (X, (-Y) % m, 1)

def pdouble_p2(P, a, p):
    m = p * p; X, Y, Z = P
    if Z == 0: return ((2 * X) % m, 1, 0)
    lam = (3 * X * X + a) * pow((2 * Y) % m, -1, m) % m
    x3 = (lam * lam - 2 * X) % m
    return (x3, (lam * (X - x3) - Y) % m, 1)

def pmul_p2(n, P, a, p):
    R, Q = (0, 1, 0), P
    while n:
        if n & 1: R = padd_p2(R, Q, a, p)
        Q = padd_p2(Q, Q, a, p); n >>= 1
    return R

def on_curve_p2(P, a, b, p):
    m = p * p; X, Y, Z = P
    return (Y * Y * Z - X * X * X - a * X * Z * Z - b * Z * Z * Z) % m == 0

def psi_projective(P, p):
    X, Y, Z = P
    assert X % p == 0 and Z % p == 0 and Y % p != 0 and 0 <= X < p * p
    return (-(X // p) * pow(Y % p, -1, p)) % p

def lift_min_x(P, a, b, p):
    x, y = P; m = p * p
    rhs = (x * x * x + a * x + b) % m
    diff = (rhs - y * y) % m
    assert diff % p == 0
    c = (diff // p) * pow((2 * y) % p, -1, p) % p
    yl = (y + p * c) % m
    assert yl * yl % m == rhs and yl % p == y
    return (x % m, yl, 1)

def pearson(xs, ys):
    n = len(xs); mx = sum(xs) / n; my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / math.sqrt(sxx * syy)

def gammaincc(a, x):
    if x <= 0.0: return 1.0
    eps = 1e-15
    if x < a + 1.0:
        ap, term, total = a, 1.0 / a, 1.0 / a
        for _ in range(2000):
            ap += 1.0; term *= x / ap; total += term
            if abs(term) < abs(total) * eps: break
        return max(0.0, min(1.0, 1.0 - total * math.exp(-x + a * math.log(x) - math.lgamma(a))))
    tiny = 1e-300; b = x + 1.0 - a; c = 1.0 / tiny; d = 1.0 / b; h = d
    for i in range(1, 2000):
        an = -i * (i - a); b += 2.0; d = an * d + b
        if abs(d) < tiny: d = tiny
        c = b + an / c
        if abs(c) < tiny: c = tiny
        d = 1.0 / d; de = d * c; h *= de
        if abs(de - 1.0) < eps: break
    return max(0.0, min(1.0, math.exp(-x + a * math.log(x) - math.lgamma(a)) * h))

def generate_curves(rng):
    curves, attempts = [], 0
    while len(curves) < N_CURVES:
        attempts += 1
        p = rng.randrange(1 << 17, 1 << 18)
        if p % 4 != 3 or not is_prime(p): continue
        a, b = rng.randrange(p), rng.randrange(p)
        if (4 * a * a * a + 27 * b * b) % p == 0: continue
        P = next((pt for x in range(p) for pt in [point_from_x(x, a, b, p)] if pt is not None), None)
        if P is None: continue
        r = hasse_bsgs_prime_order(P, a, p)
        if r is None or r == p: continue
        assert p % 4 == 3 and p.bit_length() == 18
        assert abs(r - (p + 1)) ** 2 <= 4 * p
        assert pmul(r, P, a, p) is None
        curves.append({"p": p, "a": a, "b": b, "r": r, "P": P})
    return curves, attempts

def main():
    t0 = time.time(); rng = random.Random(SEED)
    curves, attempts = generate_curves(rng)
    canonical_vanished = alt_independent = 0
    rows, pooled = [], []
    for idx, c in enumerate(curves):
        p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
        P0 = lift_min_x(P, a, b, p); assert on_curve_p2(P0, a, b, p)
        s = pow(p, -1, r); mcan = p * s
        Pcan = pmul_p2(mcan, P0, a, p)
        assert Pcan[2] == 1 and Pcan[0] % p == P[0] and Pcan[1] % p == P[1]
        assert on_curve_p2(Pcan, a, b, p)
        Rcan = pmul_p2(r, Pcan, a, p); assert on_curve_p2(Rcan, a, b, p)
        psi_can = psi_projective(Rcan, p)
        canonical_vanished += (psi_can == 0)
        Palt = padd_p2((p, 1, 0), P0, a, p)
        alt_independent += (pmul_p2(mcan, Palt, a, p) == Pcan)
        ks, psis = [], []
        for _ in range(N_SCALARS):
            k = rng.randrange(1, r); Q = pmul(k, P, a, p)
            assert Q is not None
            Q0 = lift_min_x(Q, a, b, p); assert on_curve_p2(Q0, a, b, p)
            Rq = pmul_p2(r, Q0, a, p); assert on_curve_p2(Rq, a, b, p)
            assert Rq[2] == 0 and Rq[0] % p == 0 and Rq[1] % p != 0
            ks.append(k); psis.append(psi_projective(Rq, p))
        rr = pearson(ks, psis)
        pooled.append((p, psis))
        rows.append({"index": idx, "p": p, "a": a, "b": b, "r": r, "P": [P[0], P[1]],
                     "psi_Pcan_r": psi_can, "pearson_r": rr})
    n_total = N_CURVES * N_SCALARS
    obs, exp = [0] * 16, [0.0] * 16
    for p, psis in pooled:
        sizes = [((j + 1) * p + 15) // 16 - (j * p + 15) // 16 for j in range(16)]
        for j in range(16): exp[j] += N_SCALARS * sizes[j] / p
        for v in psis:
            j = (v * 16) // p; assert 0 <= j < 16; obs[j] += 1
    chi2 = sum((o - e) ** 2 / e for o, e in zip(obs, exp))
    p_chi2 = gammaincc(7.5, chi2 / 2.0)
    n_lt012 = sum(abs(row["pearson_r"]) < 0.12 for row in rows)
    n_ge018 = sum(abs(row["pearson_r"]) >= 0.18 for row in rows)
    max_abs_r = max(abs(row["pearson_r"]) for row in rows)
    if canonical_vanished == N_CURVES and n_lt012 >= 10 and p_chi2 > 0.01:
        verdict = "supports"
    elif n_ge018 >= 3:
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    result = {"task": "T-7342", "seed": SEED, "curves": N_CURVES,
              "scalars_per_curve": N_SCALARS, "samples_total": n_total,
              "canonical_vanished": canonical_vanished,
              "alt_initial_lift_independent": alt_independent,
              "pearson_abs_lt_0.12": n_lt012, "pearson_abs_ge_0.18": n_ge018,
              "max_abs_pearson_r": max_abs_r, "pooled_chi2": chi2,
              "pooled_chi2_df": 15, "pooled_chi2_p": p_chi2,
              "pooled_bin_counts": obs,
              "pooled_bin_expected": [round(e, 6) for e in exp],
              "verdict": verdict, "no_sub_sqrt_claim": True,
              "elapsed_s": round(time.time() - t0, 3),
              "curve_rows": rows, "generation_attempts": attempts}
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))

if __name__ == "__main__":
    main()
