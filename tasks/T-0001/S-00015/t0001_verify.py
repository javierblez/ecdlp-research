#!/usr/bin/env python3
"""
T-0001 Reproducible Verification & Benchmark Suite:
General ECDLP over prime fields E/F_p: y^2 = x^3 + ax + b, prime-order subgroup <P> of order r.

Verifies:
  1. Classical vOW Distinguished-Points Pollard-rho (standard Teske walk vs negation-map {P, -P}
     walk with 2-cycle lookahead and trail-timeout fruitless-cycle escape) across growing
     prime-order curves (14 to 24 bits), with 100% dlog correctness verification, exact memory
     accounting, and log-log OLS scaling exponent fit.
  2. Exact Semaev S_3 and S_4 vanishing identities and exact monomial supports/degrees in both
     raw x-coordinates and elementary symmetric coordinates (e_1, ..., e_m), for both generic
     (a != 0, b != 0) curves and j=0 secp256k1-type (a = 0, b = 7) curves.
  3. Empirical small-x interval factor-base density and m-sum hit rates (m = 2, 3) vs proved
     counting upper bounds on both r ~= p (h = 1) and r < p (h = 4, 8) curves.
  4. Exact F_p-rank verification of Theorem 2 (Ideal-Lattice Coppersmith Barrier) across simplex,
     box, and random non-convex monomial sets M for S_3_sym and S_4_sym, plus exact secp256k1 audit.

Pure Python 3 standard library only (deterministic seed 20260401).
Final stdout line is a single-line JSON object matching reproduce.expected.
"""

import json
import math
import random
import time


# ---------------------------------------------------------------------------
# Basic Number Theory & Elliptic Curve Arithmetic over F_p
# ---------------------------------------------------------------------------

def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, a, p):
    if k < 0:
        k = -k
        P = ec_neg(P, p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def bsgs_order_in_hasse(P, a, p):
    s = math.isqrt(p) + 1
    M = math.isqrt(4 * s) + 2
    baby = {}
    cur = None
    for j in range(M):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, a, p)
    C = ec_mul(p + 1, P, a, p)
    step = ec_mul(M, P, a, p)
    neg_step = ec_neg(step, p)
    candidates = []
    max_k = (2 * s) // M + 2
    gp = C
    gn = C
    for k in range(max_k + 1):
        if gp in baby:
            n1 = (p + 1) + k * M - baby[gp]
            if n1 > 0 and ec_mul(n1, P, a, p) is None:
                candidates.append(n1)
        if k > 0 and gn in baby:
            n2 = (p + 1) - k * M - baby[gn]
            if n2 > 0 and ec_mul(n2, P, a, p) is None:
                candidates.append(n2)
        gp = ec_add(gp, step, a, p)
        gn = ec_add(gn, neg_step, a, p)
    if not candidates:
        return None
    N = min(candidates)
    ord_p = N
    d = 2
    temp = N
    while d * d <= temp:
        while temp % d == 0:
            temp //= d
            if ec_mul(ord_p // d, P, a, p) is None:
                ord_p //= d
        d += 1 if d == 2 else 2
    if temp > 1 and ec_mul(ord_p // temp, P, a, p) is None:
        ord_p //= temp
    return ord_p


def find_curve(bits, rng, target_cofactor=1):
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    while True:
        p = rng.randrange(lo | 1, hi, 2)
        if not is_probable_prime(p):
            continue
        for _ in range(30):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            P0 = None
            for x in range(1, 40):
                rhs = (x * x * x + a * x + b) % p
                y = tonelli_shanks(rhs, p)
                if y is not None and y != 0:
                    P0 = (x, y)
                    break
            if P0 is None:
                continue
            ord0 = bsgs_order_in_hasse(P0, a, p)
            if ord0 is None or ord0 % target_cofactor != 0:
                continue
            r = ord0 // target_cofactor
            if r > 10 and is_probable_prime(r) and abs(ord0 - (p + 1)) <= 2 * math.isqrt(p):
                ok_order = True
                for x2 in range(50, 58):
                    rhs2 = (x2 * x2 * x2 + a * x2 + b) % p
                    y2 = tonelli_shanks(rhs2, p)
                    if y2 is not None and ec_mul(ord0, (x2, y2), a, p) is not None:
                        ok_order = False
                        break
                if not ok_order:
                    continue
                P = ec_mul(target_cofactor, P0, a, p)
                if P is not None and ec_mul(r, P, a, p) is None:
                    return {"p": p, "a": a, "b": b, "N": ord0, "r": r, "h": target_cofactor, "P": P}


# ---------------------------------------------------------------------------
# Part 1: vOW Distinguished-Points Pollard Rho (Standard vs Negation-Map)
# ---------------------------------------------------------------------------

def choose_dp_mask(r):
    # Target DP spacing D ~= sqrt(r) / 64 (power of 2, >= 4) so DP tail overhead (~D) is ~1.5%
    target = max(4, int(math.isqrt(r) // 64))
    bit = 1
    while (bit << 1) <= target:
        bit <<= 1
    return bit - 1  # mask of low bits; density = 1 / bit


def vow_pollard_rho(P, Q, a, p, r, rng, use_negation=False, num_branches=64):
    """Distinguished-points Pollard-rho (Teske r-adding walk) with optional {X, -X}
    negation-map equivalence classes and immediate small-window fruitless-cycle abort.
    Returns (dlog, total_group_ops, dp_stored, fruitless_aborts)."""
    u_tab = [rng.randrange(1, r) for _ in range(num_branches)]
    v_tab = [rng.randrange(1, r) for _ in range(num_branches)]
    M_tab = [ec_add(ec_mul(u_tab[i], P, a, p), ec_mul(v_tab[i], Q, a, p), a, p) for i in range(num_branches)]
    mask = choose_dp_mask(r)
    D = mask + 1
    max_trail = 20 * D
    half_p = (p - 1) // 2
    branch_mask = num_branches - 1

    def canon(X, u, v):
        if use_negation and X is not None and X[1] > half_p:
            return (X[0], p - X[1]), (-u) % r, (-v) % r
        return X, u, v

    def branch_idx(X):
        if X is None:
            return 0
        h = (X[0] * 2654435761) >> 7
        if not use_negation:
            h ^= (X[1] & 1) * 17
        return h & branch_mask

    dp_table = {}
    total_ops = 0
    fruitless_aborts = 0

    for _trail in range(20000):
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        X, u, v = canon(ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p), u, v)
        steps = 0
        recent_x = []
        aborted = False
        while steps < max_trail:
            idx = branch_idx(X)
            X1, u1, v1 = canon(
                ec_add(X, M_tab[idx], a, p),
                (u + u_tab[idx]) % r,
                (v + v_tab[idx]) % r,
            )
            total_ops += 1
            steps += 1
            # Stateless 2-cycle escape (Wiener-Zuccherato): if X1 maps back to X under same branch,
            # replace transition with deterministic doubling 2*X (preserves stateless walk!).
            if use_negation and X1 is not None and X is not None and branch_idx(X1) == idx:
                X_chk = ec_add(X1, M_tab[idx], a, p)
                total_ops += 1
                if X_chk is not None and X_chk[0] == X[0]:
                    X1, u1, v1 = canon(ec_add(X, X, a, p), (2 * u) % r, (2 * v) % r)
                    total_ops += 1
            X, u, v = X1, u1, v1

            # Immediate small-cycle (4-cycle/6-cycle) abort on negation-map walk (zero EC ops)
            if use_negation and X is not None:
                if X[0] in recent_x:
                    fruitless_aborts += 1
                    aborted = True
                    break
                recent_x.append(X[0])
                if len(recent_x) > 16:
                    recent_x.pop(0)

            if X is not None and (X[0] & mask) == 0:
                if X in dp_table:
                    u0, v0 = dp_table[X]
                    du = (u - u0) % r
                    dv = (v0 - v) % r
                    if dv != 0:
                        n = (du * pow(dv, r - 2, r)) % r
                        if ec_mul(n, P, a, p) == Q:
                            return n, total_ops, len(dp_table), fruitless_aborts
                    break
                else:
                    dp_table[X] = (u, v)
                    break
        if not aborted and steps >= max_trail:
            fruitless_aborts += 1

    return None, total_ops, len(dp_table), fruitless_aborts


def ols_slope(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


# ---------------------------------------------------------------------------
# Part 2: Exact Semaev S_3, S_4 Symbolic & Empirical Verification
# ---------------------------------------------------------------------------

def S3_eval(x1, x2, x3, a, b, p):
    return (
        ((x1 - x2) ** 2) * (x3 ** 2)
        - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3
        + (x1 * x2 - a) ** 2
        - 4 * b * (x1 + x2)
    ) % p


def S4_eval(x1, x2, x3, x4, a, b, p):
    A2 = (x1 - x2) ** 2 % p
    A1 = (-2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b)) % p
    A0 = ((x1 * x2 - a) ** 2 - 4 * b * (x1 + x2)) % p
    B2 = (x3 - x4) ** 2 % p
    B1 = (-2 * ((x3 + x4) * (x3 * x4 + a) + 2 * b)) % p
    B0 = ((x3 * x4 - a) ** 2 - 4 * b * (x3 + x4)) % p
    t1 = (A2 * B0 - A0 * B2) % p
    t2 = (A2 * B1 - A1 * B2) % p
    t3 = (A1 * B0 - A0 * B1) % p
    return (t1 * t1 - t2 * t3) % p


def poly_add(P, Q, mod=None):
    R = dict(P)
    for k, v in Q.items():
        nv = R.get(k, 0) + v
        if mod is not None:
            nv %= mod
        if nv == 0:
            R.pop(k, None)
        else:
            R[k] = nv
    return R


def poly_sub(P, Q, mod=None):
    R = dict(P)
    for k, v in Q.items():
        nv = R.get(k, 0) - v
        if mod is not None:
            nv %= mod
        if nv == 0:
            R.pop(k, None)
        else:
            R[k] = nv
    return R


def poly_mul(P, Q, mod=None):
    R = {}
    for k1, v1 in P.items():
        for k2, v2 in Q.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            R[k] = R.get(k, 0) + v1 * v2
    if mod is not None:
        return {k: v % mod for k, v in R.items() if v % mod != 0}
    return {k: v for k, v in R.items() if v != 0}


def poly_pow(P, e, nvars, mod=None):
    res = {tuple([0] * nvars): 1}
    base = dict(P)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base, mod)
        e >>= 1
        if e > 0:
            base = poly_mul(base, base, mod)
    return res


def build_S3_sym(a_val, b_val, c_val, mod=None):
    P = {
        (0, 2): 1,
        (1, 1): -2 * c_val,
        (2, 0): c_val * c_val,
        (0, 1): -(4 * c_val * c_val + 2 * a_val),
        (1, 0): -(2 * a_val * c_val + 4 * b_val),
        (0, 0): a_val * a_val - 4 * b_val * c_val,
    }
    if mod is not None:
        return {k: v % mod for k, v in P.items() if v % mod != 0}
    return {k: v for k, v in P.items() if v != 0}


def build_S4_xyz(a_val, b_val, c_val, mod=None):
    x1 = {(1, 0, 0): 1}
    x2 = {(0, 1, 0): 1}
    x3 = {(0, 0, 1): 1}
    const = lambda v: {(0, 0, 0): v % mod if mod else v} if (v % mod if mod else v) != 0 else {}
    a, c = const(a_val), const(c_val)

    d12 = poly_sub(x1, x2, mod)
    A2 = poly_mul(d12, d12, mod)
    s12 = poly_add(x1, x2, mod)
    p12 = poly_mul(x1, x2, mod)
    A1 = poly_mul(const(-2), poly_add(poly_mul(s12, poly_add(p12, a, mod), mod), const(2 * b_val), mod), mod)
    t = poly_sub(p12, a, mod)
    A0 = poly_sub(poly_mul(t, t, mod), poly_mul(const(4 * b_val), s12, mod), mod)

    d3c = poly_sub(x3, c, mod)
    B2 = poly_mul(d3c, d3c, mod)
    s3c = poly_add(x3, c, mod)
    p3c = poly_mul(x3, c, mod)
    B1 = poly_mul(const(-2), poly_add(poly_mul(s3c, poly_add(p3c, a, mod), mod), const(2 * b_val), mod), mod)
    t3 = poly_sub(p3c, a, mod)
    B0 = poly_sub(poly_mul(t3, t3, mod), poly_mul(const(4 * b_val), s3c, mod), mod)

    t1 = poly_sub(poly_mul(A2, B0, mod), poly_mul(A0, B2, mod), mod)
    t2 = poly_sub(poly_mul(A2, B1, mod), poly_mul(A1, B2, mod), mod)
    t3p = poly_sub(poly_mul(A1, B0, mod), poly_mul(A0, B1, mod), mod)
    return poly_sub(poly_mul(t1, t1, mod), poly_mul(t2, t3p, mod), mod)


def to_elementary_symmetric_3(P, mod=None):
    e1 = {(1, 0, 0): 1, (0, 1, 0): 1, (0, 0, 1): 1}
    e2 = {(1, 1, 0): 1, (1, 0, 1): 1, (0, 1, 1): 1}
    e3 = {(1, 1, 1): 1}
    rem = dict(P)
    coeffs = {}
    while rem:
        lead = max(rem.keys())
        a, b, c = lead
        val = rem[lead]
        k1, k2, k3 = a - b, b - c, c
        coeffs[(k1, k2, k3)] = (coeffs.get((k1, k2, k3), 0) + val) % mod if mod else coeffs.get((k1, k2, k3), 0) + val
        term = poly_mul(
            poly_mul(poly_pow(e1, k1, 3, mod), poly_pow(e2, k2, 3, mod), mod),
            poly_pow(e3, k3, 3, mod),
            mod,
        )
        term = {k: (v * val) % mod if mod else v * val for k, v in term.items()}
        rem = poly_sub(rem, term, mod)
    return {k: v for k, v in coeffs.items() if v != 0}


# ---------------------------------------------------------------------------
# Part 3: Exact F_p-Rank Verification of Theorem 2
# ---------------------------------------------------------------------------

def fp_nullspace_dim(rows, ncols, p):
    pivots = {}
    for row in rows:
        r = {c: v % p for c, v in row.items() if v % p != 0}
        while r:
            col = min(r.keys())
            if col in pivots:
                piv = pivots[col]
                factor = r[col]
                for pc, pv in piv.items():
                    nv = (r.get(pc, 0) - factor * pv) % p
                    if nv == 0:
                        r.pop(pc, None)
                    else:
                        r[pc] = nv
            else:
                inv = pow(r[col], p - 2, p)
                pivots[col] = {c: (v * inv) % p for c, v in r.items()}
                break
    return len(pivots), ncols - len(pivots)


def exact_dim_Vr(F_poly, r_pow, M_set, nvars, p):
    Fr = poly_pow(F_poly, r_pow, nvars, p)
    max_M = [max(u[j] for u in M_set) for j in range(nvars)]
    deg_Fr = [max(u[j] for u in Fr.keys()) for j in range(nvars)]
    bounds_h = [max_M[j] - deg_Fr[j] for j in range(nvars)]
    if any(b < 0 for b in bounds_h):
        return 0
    H_monoms = [()]
    for b in bounds_h:
        H_monoms = [t + (i,) for t in H_monoms for i in range(b + 1)]
    H_idx = {v: i for i, v in enumerate(H_monoms)}
    outside_eqs = {}
    for v in H_monoms:
        vi = H_idx[v]
        for e, coef in Fr.items():
            w = tuple(v[j] + e[j] for j in range(nvars))
            if w not in M_set:
                eq = outside_eqs.setdefault(w, {})
                eq[vi] = (eq.get(vi, 0) + coef) % p
    _rank, nullity = fp_nullspace_dim(list(outside_eqs.values()), len(H_monoms), p)
    return nullity


def verify_theorem2_exact(rng):
    p_test = 10007
    S3s = build_S3_sym(7, 13, 19, mod=p_test)
    S4s = to_elementary_symmetric_3(build_S4_xyz(7, 13, 19, mod=p_test), mod=p_test)
    S3s_j0 = build_S3_sym(0, 7, 19, mod=p_test)
    S4s_j0 = to_elementary_symmetric_3(build_S4_xyz(0, 7, 19, mod=p_test), mod=p_test)

    results = {
        "S3_sym_generic_monomials": len(S3s),
        "S3_sym_j0_monomials": len(S3s_j0),
        "S4_sym_generic_monomials": len(S4s),
        "S4_sym_j0_monomials": len(S4s_j0),
        "S3_sym_j0_indiv_deg": [max(u[j] for u in S3s_j0) for j in range(2)],
        "S4_sym_j0_indiv_deg": [max(u[j] for u in S4s_j0) for j in range(3)],
        "S3_tests": [],
        "S4_tests": [],
        "all_bounds_hold": True,
    }

    s3_cases = []
    for k in range(1, 6):
        M = {(a, b) for a in range(2 * k + 1) for b in range(2 * k + 1 - a)}
        s3_cases.append((f"simplex_k{k}", k, M))
    for k in (1, 2, 3):
        M = {(a, b) for a in range(2 * k + 1) for b in range(2 * k + 1)}
        s3_cases.append((f"box_k{k}", k, M))
    for idx in range(5):
        k = 3
        full = [(a, b) for a in range(2 * k + 1) for b in range(2 * k + 1)]
        M = set(rng.sample(full, rng.randint(25, len(full) - 5)))
        s3_cases.append((f"random_nonconvex_{idx}", k, M))

    for name, k, M in s3_cases:
        S_exact = sum(exact_dim_Vr(S3s, r_pow, M, 2, p_test) for r_pow in range(1, k + 1))
        ub_0 = sum(u[0] // 2 for u in M)
        ub_1 = sum(u[1] // 2 for u in M)
        sum_w = sum(u[0] + 2 * u[1] for u in M)
        beta_exact = S_exact / sum_w if sum_w > 0 else 0.0
        ok = (S_exact <= ub_0) and (S_exact <= ub_1) and (beta_exact < 1.0 / 6.0)
        if not ok:
            results["all_bounds_hold"] = False
        results["S3_tests"].append({
            "case": name,
            "k": k,
            "dim_M": len(M),
            "S_exact": S_exact,
            "lex_ub": [ub_0, ub_1],
            "beta_exact": round(beta_exact, 6),
            "bound_1_over_6_holds": ok,
        })

    s4_cases = []
    for k in (1, 2):
        M = {
            (a, b, c)
            for a in range(4 * k + 1)
            for b in range(4 * k + 1 - a)
            for c in range(4 * k + 1 - a - b)
        }
        s4_cases.append((f"simplex_k{k}", k, M))
    full2 = sorted(s4_cases[1][2])
    for idx in range(2):
        M = set(rng.sample(full2, 110))
        s4_cases.append((f"random_nonconvex_{idx}", 2, M))

    for name, k, M in s4_cases:
        S_exact = sum(exact_dim_Vr(S4s, r_pow, M, 3, p_test) for r_pow in range(1, k + 1))
        ubs = [sum(u[j] // 4 for u in M) for j in range(3)]
        sum_w = sum(u[0] + 2 * u[1] + 3 * u[2] for u in M)
        beta_exact = S_exact / sum_w if sum_w > 0 else 0.0
        ok = all(S_exact <= ub for ub in ubs) and (beta_exact < 1.0 / 24.0)
        if not ok:
            results["all_bounds_hold"] = False
        results["S4_tests"].append({
            "case": name,
            "k": k,
            "dim_M": len(M),
            "S_exact": S_exact,
            "lex_ub": ubs,
            "beta_exact": round(beta_exact, 6),
            "bound_1_over_24_holds": ok,
        })

    return results


# ---------------------------------------------------------------------------
# Part 4: Empirical m-Sum Factor-Base Density & Hit-Rate Calibration
# ---------------------------------------------------------------------------

def empirical_factor_base_experiment(curve, rng, num_targets=400):
    p, a, b, r, P = curve["p"], curve["a"], curve["b"], curve["r"], curve["P"]
    pts = []
    cur = P
    for _ in range(r - 1):
        pts.append(cur)
        cur = ec_add(cur, P, a, p)
    assert cur is None

    s3_ok = 0
    s4_ok = 0
    for _ in range(100):
        P1, P2, P3 = rng.sample(pts, 3)
        R2 = ec_add(P1, P2, a, p)
        R3 = ec_add(R2, P3, a, p)
        if R2 is not None and S3_eval(P1[0], P2[0], R2[0], a, b, p) == 0:
            s3_ok += 1
        if R3 is not None and S4_eval(P1[0], P2[0], P3[0], R3[0], a, b, p) == 0:
            s4_ok += 1

    out = {"p": p, "r": r, "h": curve["h"], "s3_ok": s3_ok, "s4_ok": s4_ok}
    for m, mult in ((2, 1.2), (3, 1.5)):
        target_B = max(4, int(mult * (r ** (1.0 / m))))
        X = min(p, max(2, int(target_B * p / r)))
        F_pts = [pt for pt in pts if pt[0] < X]
        B = len(F_pts)
        if m == 2:
            sums = set()
            for i in range(B):
                for j in range(i, B):
                    S = ec_add(F_pts[i], F_pts[j], a, p)
                    if S is not None:
                        sums.add(S)
            comb = B * (B + 1) // 2
            emp_rho = len(sums) / r
            upper_bound = min(1.0, comb / r)
            obeys = emp_rho <= upper_bound + 1e-9
        else:
            pair_sums = set()
            for i in range(B):
                for j in range(i, B):
                    pair_sums.add(ec_add(F_pts[i], F_pts[j], a, p))
            # Exact enumeration over ALL r - 1 nonzero points of <P> (zero sampling error)
            hits = 0
            for R in pts:
                for T in F_pts:
                    if ec_add(R, ec_neg(T, p), a, p) in pair_sums:
                        hits += 1
                        break
            comb = B * (B + 1) * (B + 2) // 6
            emp_rho = hits / r
            upper_bound = min(1.0, comb / r)
            obeys = emp_rho <= upper_bound + 1e-9
        out[f"m{m}"] = {
            "X": X,
            "B_actual": B,
            "B_expected_equidist": round(r * X / p, 2),
            "emp_hit_rate": round(emp_rho, 4),
            "counting_upper_bound": round(upper_bound, 4),
            "poisson_pred": round(1.0 - math.exp(-comb / r), 4),
            "obeys_counting_bound": obeys,
        }
    return out


# ---------------------------------------------------------------------------
# Part 5: secp256k1 Concrete Parameter Audit
# ---------------------------------------------------------------------------

def audit_secp256k1():
    p = (1 << 256) - (1 << 32) - 977
    r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    a, b = 0, 7
    Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    on_curve = (Gy * Gy - (Gx * Gx * Gx + a * Gx + b)) % p == 0
    disc_nonzero = (4 * a**3 + 27 * b**2) % p != 0
    anomalous = (r == p)
    small_k = None
    pk = p % r
    cur = 1
    for k in range(1, 5001):
        cur = (cur * pk) % r
        if cur == 1:
            small_k = k
            break
    beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
    lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
    glv_ok = (pow(beta, 3, p) == 1 and beta != 1 and pow(lam, 3, r) == 1 and lam != 1)
    log2_p = math.log2(p)
    log2_r = math.log2(r)
    return {
        "on_curve": on_curve,
        "disc_nonzero": disc_nonzero,
        "anomalous": anomalous,
        "small_embedding_degree_le_5000": small_k,
        "glv_endomorphism_verified": glv_ok,
        "log2_p": round(log2_p, 4),
        "log2_r": round(log2_r, 4),
        "pollard_rho_expected_log2_ops": round(0.5 * math.log2(math.pi * r / 2.0), 3),
        "glv_negation_rho_expected_log2_ops": round(0.5 * math.log2(math.pi * r / 12.0), 3),
        "semaev_S3_sym_coppersmith_max_log2_X": round(log2_p / 6.0, 2),
        "semaev_S3_sym_single_relation_min_log2_trials": round(log2_r - log2_p / 3.0 - 2.0, 2),
        "semaev_S4_sym_coppersmith_max_log2_X": round(log2_p / 24.0, 2),
        "semaev_S4_sym_single_relation_min_log2_trials": round(log2_r - log2_p / 8.0 - 3.0, 2),
    }


def main():
    t0 = time.time()
    rng = random.Random(20260401)

    # 1. vOW Distinguished-Points Pollard Rho Benchmark (Standard vs Negation-Map)
    bit_sizes = [14, 16, 18, 20, 22, 24]
    trials_per_size = 40
    rho_bench = []
    all_dlogs_verified = True
    log_rs, log_std_ops, log_neg_ops = [], [], []

    for bits in bit_sizes:
        curve = find_curve(bits, rng, target_cofactor=1)
        p, a, b, r, P = curve["p"], curve["a"], curve["b"], curve["r"], curve["P"]
        std_ops, neg_ops, std_dps, neg_dps, neg_aborts = [], [], [], [], 0
        for _ in range(trials_per_size):
            secret = rng.randrange(2, r - 1)
            Q = ec_mul(secret, P, a, p)
            n1, ops1, dp1, _ = vow_pollard_rho(P, Q, a, p, r, rng, use_negation=False)
            n2, ops2, dp2, ab2 = vow_pollard_rho(P, Q, a, p, r, rng, use_negation=True)
            if n1 != secret or n2 != secret:
                all_dlogs_verified = False
            std_ops.append(ops1)
            neg_ops.append(ops2)
            std_dps.append(dp1)
            neg_dps.append(dp2)
            neg_aborts += ab2
        mean_std = sum(std_ops) / len(std_ops)
        mean_neg = sum(neg_ops) / len(neg_ops)
        theo_std = math.sqrt(math.pi * r / 2.0)
        theo_neg = math.sqrt(math.pi * r / 4.0)
        log_rs.append(math.log(r))
        log_std_ops.append(math.log(mean_std))
        log_neg_ops.append(math.log(mean_neg))
        rho_bench.append({
            "bits": bits,
            "p": p,
            "r": r,
            "trials": trials_per_size,
            "dp_spacing_D": choose_dp_mask(r) + 1,
            "mean_std_ops": round(mean_std, 1),
            "ratio_std_to_sqrt_pi_r_over_2": round(mean_std / theo_std, 3),
            "mean_std_dps": round(sum(std_dps) / len(std_dps), 1),
            "mean_neg_ops": round(mean_neg, 1),
            "ratio_neg_to_sqrt_pi_r_over_4": round(mean_neg / theo_neg, 3),
            "mean_neg_dps": round(sum(neg_dps) / len(neg_dps), 1),
            "speedup_std_over_neg": round(mean_std / mean_neg, 3),
            "neg_fruitless_aborts": neg_aborts,
        })

    slope_std = ols_slope(log_rs, log_std_ops)
    slope_neg = ols_slope(log_rs, log_neg_ops)
    mean_speedup = sum(row["speedup_std_over_neg"] for row in rho_bench) / len(rho_bench)

    # 2. Factor-base density & hit-rate calibration on h=1 and h>1 curves
    fb_curves = [
        find_curve(11, rng, target_cofactor=1),
        find_curve(13, rng, target_cofactor=1),
        find_curve(13, rng, target_cofactor=4),
        find_curve(14, rng, target_cofactor=8),
    ]
    fb_results = [empirical_factor_base_experiment(c, rng) for c in fb_curves]
    all_semaev_identities_ok = all(x["s3_ok"] == 100 and x["s4_ok"] == 100 for x in fb_results)
    all_counting_bounds_ok = all(
        x["m2"]["obeys_counting_bound"] and x["m3"]["obeys_counting_bound"] for x in fb_results
    )

    # 3. Exact F_p-rank verification of Theorem 2
    thm2_results = verify_theorem2_exact(rng)

    # 4. secp256k1 audit
    secp_audit = audit_secp256k1()

    elapsed_s = round(time.time() - t0, 2)
    summary = {
        "ok": (
            all_dlogs_verified
            and 0.45 <= slope_std <= 0.55
            and 0.45 <= slope_neg <= 0.55
            and all_semaev_identities_ok
            and all_counting_bounds_ok
            and thm2_results["all_bounds_hold"]
            and secp_audit["on_curve"]
            and secp_audit["glv_endomorphism_verified"]
            and secp_audit["small_embedding_degree_le_5000"] is None
        ),
        "all_dlogs_verified": all_dlogs_verified,
        "pollard_std_ols_exponent": round(slope_std, 4),
        "pollard_neg_ols_exponent": round(slope_neg, 4),
        "mean_negation_speedup": round(mean_speedup, 3),
        "all_semaev_identities_ok": all_semaev_identities_ok,
        "all_counting_bounds_ok": all_counting_bounds_ok,
        "theorem2_exact_rank_all_hold": thm2_results["all_bounds_hold"],
        "S3_sym_j0_indiv_deg": thm2_results["S3_sym_j0_indiv_deg"],
        "S4_sym_j0_indiv_deg": thm2_results["S4_sym_j0_indiv_deg"],
        "secp256k1_small_k_le_5000": secp_audit["small_embedding_degree_le_5000"],
        "elapsed_s": elapsed_s,
    }

    print("=== DETAILED RESULTS ===")
    print(json.dumps({
        "rho_bench": rho_bench,
        "factor_base_calibration": fb_results,
        "theorem2_verification": thm2_results,
        "secp256k1_audit": secp_audit,
    }, indent=2))
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
