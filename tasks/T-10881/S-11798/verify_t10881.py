#!/usr/bin/env python3
# T-10881 verification: Sumset-difference asymmetry and additive energy pseudorandomness
# of low-x half-plane subsets on prime-order E(F_p).
#
# Pure Python 3 stdlib. Bit-exact integer arithmetic for all algebraic identities.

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
K_CONTROLS = 400
Z_PER_CURVE_LIMIT = 3.0
Z_POOLED_LIMIT = 2.5
OBS_NAMES = ("S_plus", "S_minus", "E2")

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

def low_x_halfplane_subset(p, b, r, M, dlog):
    # A_p^+: M smallest x with f(x) nonzero QR, take unique point (x,y) with 1 <= y <= (p-1)/2.
    # This gives |A_p^+| = M and A_p^+ ∩ (-A_p^+) = ∅.
    xs = []
    for x in range(p):
        f = (x * x * x + x + b) % p
        if f != 0 and pow(f, (p - 1) // 2, p) == 1:
            xs.append(x)
            if len(xs) == M:
                break
    assert len(xs) == M
    S = []
    for x in xs:
        f = (x * x * x + x + b) % p
        y = sqrt_mod_p(f, p)
        # Choose the unique point with 1 <= y <= (p-1)/2
        if y > (p - 1) // 2:
            y = p - y
        pt = (x, y)
        n = dlog[pt]
        # Independent verification of the discrete log by double-and-add.
        assert ec_mul(n, P_gen_cache[0], p) == pt, (p, x, n)
        S.append(n)
    assert 0 not in S and len(S) == M
    # Verify asymmetry: S ∩ (-S mod r) = ∅
    S_set = set(S)
    for n in S:
        assert (r - n) % r not in S_set, (p, n)
    return S

P_gen_cache = [None]

def random_asymmetric_control(r, M, seed):
    # M distinct inverse pairs {u, r-u}, u = 1..(r-1)/2, seeded deterministically.
    # Pick u or r-u uniformly at random for each chosen pair.
    pairs = [(u, r - u) for u in range(1, (r + 1) // 2)]
    rng = random.Random(seed)
    chosen_pairs = rng.sample(pairs, M)
    A = []
    for u, v in chosen_pairs:
        A.append(rng.choice([u, v]))
    assert len(A) == M and 0 not in A
    # Verify asymmetry
    A_set = set(A)
    for n in A:
        assert (r - n) % r not in A_set, (r, n)
    return A

def observables_asymmetric(A, r):
    # A is a list of M discrete logs in [1, r-1], asymmetric: A ∩ (-A) = ∅.
    M = len(A)
    r_plus = [0] * r
    r_minus = [0] * r
    for u in A:
        for v in A:
            r_plus[(u + v) % r] += 1
            r_minus[(u - v) % r] += 1
    
    violations = 0
    # Mass conservation
    if sum(r_plus) != M * M:
        violations += 1
    if sum(r_minus) != M * M:
        violations += 1
    # r_+(O) = 0
    if r_plus[0] != 0:
        violations += 1
    # r_-(O) = M
    if r_minus[0] != M:
        violations += 1
    # Additive energy equality
    E2_plus = sum(c * c for c in r_plus)
    E2_minus = sum(c * c for c in r_minus)
    if E2_plus != E2_minus:
        violations += 1
    E2 = E2_plus  # = E2_minus
    
    S_plus = sum(1 for v in r_plus if v > 0)
    S_minus = sum(1 for v in r_minus if v > 0)
    
    # Cauchy-Schwarz bounds
    if E2 * S_plus < M ** 4:
        violations += 1
    if E2 * S_minus < M ** 4:
        violations += 1
    
    return S_plus, S_minus, E2, violations, r_plus, r_minus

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
        M = int(math.sqrt(r))  # floor(sqrt(r_p))
        S = low_x_halfplane_subset(p, b, r, M, dlog)
        controls = [random_asymmetric_control(r, M, SEED_BASE + p + j) for j in range(K_CONTROLS)]
        
        row = {
            "p": p, "b": b, "r": r, "generator": list(P), "M": M,
            "subset_size": len(S),
        }
        for name in OBS_NAMES:
            s_sp, s_sm, s_e2, v1, r_plus_S, r_minus_S = observables_asymmetric(S, r)
            ctrl = [observables_asymmetric(A, r) for A in controls]
            violations = v1 + sum(c[3] for c in ctrl)
            total_violations += violations
            
            if name == "S_plus":
                s_val = s_sp
                c_vals = [c[0] for c in ctrl]
            elif name == "S_minus":
                s_val = s_sm
                c_vals = [c[1] for c in ctrl]
            else:  # E2
                s_val = s_e2
                c_vals = [c[2] for c in ctrl]
            
            mu, sigma = mean_std(c_vals)
            if sigma > 0:
                z = (s_val - mu) / sigma
            else:
                z = 0.0 if s_val == mu else float("inf")
            z_scores[name].append(z)
            
            row[name] = {
                "A_p_plus": s_val,
                "mu_ctrl": mu,
                "sigma_ctrl": sigma,
                "z_p": z,
                "violations": violations,
            }
        
        # Verify S_- > S_+ on this curve
        if not (row["S_minus"]["A_p_plus"] > row["S_plus"]["A_p_plus"]):
            total_violations += 1
            row["asymmetry_check"] = "FAIL"
        else:
            row["asymmetry_check"] = "PASS"
        
        results.append(row)
    
    pooled = {name: sum(z_scores[name]) / math.sqrt(len(CURVES)) for name in OBS_NAMES}
    max_z = max(abs(z) for name in OBS_NAMES for z in z_scores[name])
    max_zpool = max(abs(v) for v in pooled.values())
    
    supported = (total_violations == 0) and (max_z <= Z_PER_CURVE_LIMIT) and (max_zpool <= Z_POOLED_LIMIT)
    elapsed = time.time() - t0
    
    out = {
        "task": "T-10881",
        "ok": True,
        "n_subsets": 6 + K_CONTROLS * len(CURVES),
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