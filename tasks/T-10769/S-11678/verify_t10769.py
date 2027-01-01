#!/usr/bin/env python3
# T-10769 verification: sumset doubling, additive energy, and Balog-Szemeredi-Gowers
# Cauchy-Schwarz ratio pseudorandomness of inversion-symmetric low-x subsets on
# six certified prime-order curves E_p / F_p : y^2 = x^3 + x + b_p.
#
# Pure Python 3 stdlib. Bit-exact integer arithmetic for all algebraic identities.
# Designed to finish well under 90 s (typical runtime < 10 s).

import json
import math
import random
import time

CURVES = [
    # (p, b_p, r_p)
    (1009, 14, 1013),
    (1511, 22, 1571),
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (4001, 27, 4019),
]
SEED_BASE = 20270101
N_CONTROLS = 60
Z_PER_CURVE_LIMIT = 3.0
Z_POOLED_LIMIT = 2.5
OBS_NAMES = ("sumset", "energy", "rho_bsg")


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    ls = pow(a, (p - 1) // 2, p)
    if ls == 1:
        return 1
    if ls == p - 1:
        return -1
    return 0


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def sqrt_mod_p(a, p):
    # Tonelli-Shanks square root modulo odd prime p; returns None if not a QR.
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def ec_add(P1, P2, p):
    # Affine addition on y^2 = x^3 + x + b over F_p; None is the point at infinity.
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p):
    # Double-and-add scalar multiplication (independent sanity check of dlogs).
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def build_curve(p, b, r_exp):
    # 1) Exact point count: #E(F_p) = 1 + sum_x (1 + legendre(f(x))) .
    count = 1
    for x in range(p):
        f = (x * x * x + x + b) % p
        ls = pow(f, (p - 1) // 2, p)
        if ls == 1:
            count += 2
    assert count == r_exp, (p, count, r_exp)
    assert is_prime(r_exp), (p, r_exp)

    # 2) Minimal generator: since r_exp is prime the group is cyclic of order r_exp,
    #    so every non-identity point generates; pick minimal x0 then minimal y0.
    #    f(x) == 0 is impossible (that would give 2-torsion, but #E = r_exp is odd).
    x0 = None
    for x in range(p):
        f = (x * x * x + x + b) % p
        if f != 0 and pow(f, (p - 1) // 2, p) == 1:
            y = sqrt_mod_p(f, p)
            x0, y0 = x, min(y, p - y)
            break
    assert x0 is not None
    P = (x0, y0)

    # 3) Exact discrete-log table: iterate Q = [n]P for n = 1..r-1.
    dlog = {}
    Q = P
    for n in range(1, r_exp):
        dlog[Q] = n
        Q = ec_add(Q, P, p)
    assert Q is None  # [r]P = O confirms exact order r_exp
    return P, dlog


def low_x_subset(p, b, r, m, dlog):
    # S_p: dlog image of the 2m affine points from the m smallest x with
    # f(x) a nonzero quadratic residue; inversion symmetric since -(x,y) = (x,-y).
    xs = []
    for x in range(p):
        f = (x * x * x + x + b) % p
        if f != 0 and pow(f, (p - 1) // 2, p) == 1:
            xs.append(x)
            if len(xs) == m:
                break
    assert len(xs) == m
    S = set()
    for x in xs:
        f = (x * x * x + x + b) % p
        y = sqrt_mod_p(f, p)
        for pt in ((x, y), (x, (p - y) % p)):
            n = dlog[pt]
            # Independent verification of the discrete log by double-and-add.
            assert ec_mul(n, P_gen_cache[0], p) == pt, (p, x, n)
            S.add(n)
    assert 0 not in S and len(S) == 2 * m
    return sorted(S)


# Cache of the generator per curve for the dlog sanity checks inside low_x_subset.
P_gen_cache = [None]


def random_control(r, m, seed):
    # m distinct inverse pairs {k, r-k}, k = 1..(r-1)/2, seeded deterministically.
    pairs = [(k, r - k) for k in range(1, (r + 1) // 2)]
    rng = random.Random(seed)
    chosen = rng.sample(pairs, m)
    A = set()
    for u, v in chosen:
        A.add(u)
        A.add(v)
    assert len(A) == 2 * m and 0 not in A
    return sorted(A)


def observables(A, r):
    # Exact convolution c_A(g) = #{(u,v) in A^2 : u + v = g mod r}, ordered pairs.
    n = len(A)
    c = [0] * r
    for u in A:
        for v in A:
            c[(u + v) % r] += 1
    violations = 0
    if sum(c) != n * n:
        violations += 1  # mass conservation
    if c[0] != n:
        violations += 1  # inversion symmetry: c_A(0) = |A|
    half = (r - 1) // 2
    for g in range(1, half + 1):
        if c[g] != c[r - g]:
            violations += 1  # inversion symmetry: c_A(g) = c_A(-g)
    support = sum(1 for v in c if v > 0)
    energy = 0
    for v in c:
        energy += v * v
    # Cauchy-Schwarz / BSG inequality |A+A| * E2(A) >= |A|^4 (exact integers).
    if support * energy < n ** 4:
        violations += 1
    rho = support * energy / (n ** 4)
    return support, energy, rho, violations, sum(c)


def mean_std(vals):
    n = len(vals)
    mu = sum(vals) / n
    var = sum((v - mu) ** 2 for v in vals) / n  # population variance, ddof = 0
    return mu, math.sqrt(var)


def main():
    t0 = time.time()
    results = []
    total_violations = 0
    z_scores = {name: [] for name in OBS_NAMES}
    for (p, b, r) in CURVES:
        P, dlog = build_curve(p, b, r)
        P_gen_cache[0] = P
        m = int(0.75 * math.sqrt(r))  # floor(0.75 * sqrt(r_p)) as specified
        S = low_x_subset(p, b, r, m, dlog)
        controls = [random_control(r, m, SEED_BASE + p + j) for j in range(N_CONTROLS)]

        row = {
            "p": p, "b": b, "r": r, "generator": list(P), "m": m,
            "subset_size": len(S),
        }
        for name in OBS_NAMES:
            s_supp, s_en, s_rho, v1, _ = observables(S, r)
            ctrl = [observables(A, r) for A in controls]
            violations = v1 + sum(c[3] for c in ctrl)
            total_violations += violations
            if name == "sumset":
                s_val = s_supp
                c_vals = [c[0] for c in ctrl]
            elif name == "energy":
                s_val = s_en
                c_vals = [c[1] for c in ctrl]
            else:
                s_val = s_rho
                c_vals = [c[2] for c in ctrl]
            mu, sigma = mean_std(c_vals)
            if sigma > 0:
                z = (s_val - mu) / sigma
            else:
                z = 0.0 if s_val == mu else float("inf")
            z_scores[name].append(z)
            row[name] = {
                "S_p": s_val,
                "mu_ctrl": mu,
                "sigma_ctrl": sigma,
                "z_p": z,
                "violations": violations,
            }
        results.append(row)

    pooled = {name: sum(z_scores[name]) / math.sqrt(len(CURVES)) for name in OBS_NAMES}
    max_z = max(abs(z) for name in OBS_NAMES for z in z_scores[name])
    max_zpool = max(abs(v) for v in pooled.values())
    supported = (total_violations == 0) and (max_z <= Z_PER_CURVE_LIMIT) and (max_zpool <= Z_POOLED_LIMIT)
    elapsed = time.time() - t0

    out = {
        "task": "T-10769",
        "ok": True,
        "n_subsets": 6 + N_CONTROLS * len(CURVES),
        "identity_violations": total_violations,
        "max_abs_z_p": max_z,
        "max_abs_Z_pool": max_zpool,
        "Z_pool": {k: round(v, 6) for k, v in pooled.items()},
        "z_p": {k: [round(z, 6) for z in z_scores[k]] for k in OBS_NAMES},
        "curves": results,
        "verdict": "supports" if supported else "refutes",
        "runtime_sec": round(elapsed, 2),
    }
    with open("result.json", "w") as fh:
        json.dump(out, fh, indent=2)
    print(json.dumps(out))
    if not supported:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
