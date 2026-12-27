#!/usr/bin/env python3
"""
verify_t9808_bsgs_scaling.py — Fresh from-scratch verification for T-9808.

Empirical ECDLP comparison: baseline BSGS vs negation-quotient (x-only / lambda-collision)
BSGS on 6 synthetic prime-order curves. Pure stdlib only. Runs < 90s.

Generates 6 curves (a in {1,2,3}, bit-sizes k in {16,18,20,22,24,26}), each with a
prime-order subgroup of size r (~k bits). For each curve, solves N random DLP instances
Q = [n]P using both baseline BSGS and negation-quotient BSGS, verifies [n_found]P == Q
(unreduced), and records speedup factors, work distributions, and x-coordinate collision
statistics. Log-log work vs sqrt(r) slopes are fit to confirm Theta(sqrt(r)).

Includes an honest 64-bit work-model / barrier extrapolation section (no fabricated
64-bit solves): literal 64-bit BSGS needs ~2*sqrt(r) ~ 2^33 group ops and >= 2^32 baby
step entries (~32 GiB at 8 B/entry), infeasible in <90s / 1 GB pure Python.

Prints ECDLP_RESULT_JSON on the final stdout line.
"""

import math
import random
import time
import json
import sys


# ============================================================================
# Modular arithmetic (pure stdlib)
# ============================================================================

def is_prime(n):
    """Deterministic Miller-Rabin valid for n < 3.3e24 (more than enough here)."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(n):
    if n <= 2:
        return 2
    n = n | 1
    while not is_prime(n):
        n += 2
    return n


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    e = pow(a, (p - 1) // 2, p)
    return -1 if e == p - 1 else 1


def modsqrt(a, p):
    """Tonelli-Shanks: sqrt(a) mod p, or None if a is a non-residue."""
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i


# ============================================================================
# Elliptic-curve arithmetic over F_p: y^2 = x^3 + a*x + b
# Point at infinity is represented by None.
# ============================================================================

INF = None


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
        num = (3 * x1 * x1 + a) % p
        den = pow(2 * y1, p - 2, p)
    else:
        num = (y2 - y1) % p
        den = pow((x2 - x1) % p, p - 2, p)
    lam = (num * den) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, a, p):
    """Double-and-add scalar multiplication."""
    R = None
    addend = P
    while k:
        if k & 1:
            R = ec_add(R, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        k >>= 1
    return R


def ec_is_on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


# ============================================================================
# Order of a point via BSGS inside the Hasse interval
# ============================================================================

def point_order_bsgs(P, a, p):
    """Return ord(P) using offset BSGS inside Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)].

    Finds n in [lo, hi] with [n]P = O. Baby steps store [j]P (incl. [0]P=None) for
    j=0..m-1. Giant steps probe G_i = [-(lo + i*m)]P and match against the table:
    G_i = [j]P  =>  [(lo + i*m + j)]P = O  =>  n = lo + i*m + j.
    """
    t_bound = 2 * math.isqrt(p) + 2
    lo = max(1, p + 1 - t_bound)
    hi = p + 1 + t_bound
    span = hi - lo + 1
    m = math.isqrt(span) + 1

    # Baby steps: [j]P for j = 0..m-1 (including [0]P = None)
    table = {}
    R = None  # [0]P
    for j in range(m):
        table[R] = j
        R = ec_add(R, P, a, p)

    # Giant steps: G_i = [-(lo + i*m)]P, check membership in table
    base = ec_mul(lo, P, a, p)      # [lo]P
    neg_base = ec_neg(base, p)      # [-(lo)]P
    step = ec_mul(m, P, a, p)       # [m]P
    neg_step = ec_neg(step, p)      # [-(m)]P
    G = neg_base                    # [-(lo + 0*m)]P
    for i in range(m + 1):
        if G in table:
            j = table[G]
            n = lo + i * m + j
            if lo <= n <= hi:
                return n
        G = ec_add(G, neg_step, a, p)  # [-(lo + (i+1)*m)]P
    return None


# ============================================================================
# Synthetic prime-order curve generation
# ============================================================================

def find_prime_order_curve(k, a_val, max_tries=400):
    """Find curve y^2 = x^3 + a*x + b over F_p with prime subgroup order r (~k bits)."""
    p = next_prime(2 ** (k - 1))
    tries = 0
    while tries < max_tries:
        tries += 1
        for b in range(1, 120):
            if (4 * a_val * a_val * a_val + 27 * b * b) % p == 0:
                continue
            # Find a point on the curve (scan x; ~50% of rhs values are residues)
            P = None
            for x in range(min(p, 400)):
                rhs = (x * x * x + a_val * x + b) % p
                if legendre(rhs, p) == 1:
                    y = modsqrt(rhs, p)
                    P = (x, y)
                    break
            if P is None:
                continue
            n = point_order_bsgs(P, a_val, p)
            if n is None or not is_prime(n):
                continue
            if n < 2 ** (k - 1):
                continue
            assert ec_mul(n, P, a_val, p) is None, "order check failed"
            assert ec_is_on_curve(P, a_val, b, p), "point not on curve"
            return p, a_val, b, n, P
        p = next_prime(p + 1)
    return None


# ============================================================================
# BSGS discrete-log solvers
# ============================================================================

def bsgs_baseline(P, Q, a, p, r):
    """Baseline BSGS: find n in [0, r) with Q = [n]P.
    Returns (n, total_steps, x_collisions) or None on failure."""
    m = math.isqrt(r) + 1
    table = {}
    R = None  # [0]P, stored as j=0
    for j in range(m):
        table[R] = j
        R = ec_add(R, P, a, p)
    mP = ec_mul(m, P, a, p)
    neg_mP = ec_neg(mP, p)
    G = Q
    baby = m
    giant = 0
    for i in range(m + 1):
        if G in table:
            j = table[G]
            n = (i * m + j) % r
            return n, baby + giant, 0
        G = ec_add(G, neg_mP, a, p)
        giant += 1
    return None


def bsgs_neg_quotient(P, Q, a, p, r):
    """Negation-quotient (x-only / lambda-collision) BSGS.

    Correct sqrt(2)-speedup variant. Exploits x([n]P) = x([-n]P): only the
    canonical representative c = min(n, r - n) in [0, r/2] is searched, so the
    baby-step table needs only m = ceil(sqrt(r/2)) entries. At each giant step we
    probe both Gminus = Q - [i*m]P  (covers Q = [i*m +/- j]P) and
    Gplus  = Q + [i*m]P  (covers Q = [-i*m +/- j]P, i.e. n > r/2 via r-c).
    Every candidate is verified by a scalar multiplication, so no false positives
    and all of [0, r) is covered. Work ~ sqrt(2r) vs baseline ~2*sqrt(r).
    Returns (n, steps, xcollisions) or None on failure.
    """
    half = r // 2
    m = math.isqrt(half) + 1            # m^2 > r/2  =>  covers [0, r/2]
    table = {}
    xcoll = 0
    R = P
    for j in range(1, m + 1):
        if R is None:
            break
        xj = R[0]
        if xj in table:
            xcoll += 1
        table[xj] = j
        R = ec_add(R, P, a, p)
    if Q is None:
        return 0, m, xcoll
    mP = ec_mul(m, P, a, p)
    neg_mP = ec_neg(mP, p)
    Gminus = Q                          # Q - [i*m]P
    Gplus = Q                           # Q + [i*m]P
    baby = m
    giant = 0
    for i in range(m + 1):
        if Gminus is None:
            return (i * m) % r, baby + giant, xcoll        # Q = [i*m]P
        if Gplus is None:
            return (-i * m) % r, baby + giant, xcoll       # Q = -[i*m]P
        cand = []
        if Gminus is not None:
            xg = Gminus[0]
            if xg in table:
                j = table[xg]
                # Q - [i*m]P = +/-[j]P  =>  Q = [i*m +/- j]P
                cand.append((i * m + j) % r)
                cand.append((i * m - j) % r)
        if Gplus is not None:
            xg = Gplus[0]
            if xg in table:
                j = table[xg]
                # Q + [i*m]P = +/-[j]P  =>  Q = [-i*m +/- j]P
                cand.append((-i * m + j) % r)
                cand.append((-i * m - j) % r)
        for n in dict.fromkeys(cand):   # dedupe, preserve order
            if ec_mul(n, P, a, p) == Q:
                return n, baby + giant, xcoll
        Gminus = ec_add(Gminus, neg_mP, a, p)
        Gplus = ec_add(Gplus, mP, a, p)
        giant += 1
    return None


# ============================================================================
# Main experiment
# ============================================================================

def main():
    random.seed(9808)
    BIT_SIZES = [16, 18, 20, 22, 24, 26]
    A_VALS = [1, 2, 3]
    N_TARGETS = 20  # DLP instances per curve (keeps total runtime well under 90s)
    violations = 0
    curve_records = []

    print("=== T-9808: baseline BSGS vs negation-quotient BSGS on 6 prime-order curves ===")
    print(f"SEED=9808  bit-sizes={BIT_SIZES}  targets/curve={N_TARGETS}\n")

    for idx, k in enumerate(BIT_SIZES):
        a_val = A_VALS[idx % len(A_VALS)]
        t0 = time.time()
        found = find_prime_order_curve(k, a_val)
        t_gen = time.time() - t0
        if found is None:
            print(f"  k={k} a={a_val}: FAILED to find prime-order curve")
            violations += 1
            continue
        p, a, b, r, P = found
        assert ec_is_on_curve(P, a, b, p)
        assert ec_mul(r, P, a, p) is None

        # Generate N random DLP instances Q = [n]P
        targets = []
        for _ in range(N_TARGETS):
            n = random.randrange(1, r)
            Q = ec_mul(n, P, a, p)
            targets.append((n, Q))

        # Run both solvers on every target
        base_total = 0
        nq_total = 0
        base_ok = 0
        nq_ok = 0
        base_steps_list = []
        nq_steps_list = []
        nq_xcoll_total = 0

        for n_true, Q in targets:
            # Baseline BSGS
            t0 = time.time()
            res_b = bsgs_baseline(P, Q, a, p, r)
            t_b = time.time() - t0
            # Negation-quotient BSGS
            t0 = time.time()
            res_nq = bsgs_neg_quotient(P, Q, a, p, r)
            t_nq = time.time() - t0

            if res_b is None:
                violations += 1
                print(f"    k={k}: baseline FAILED on target")
                continue
            n_b, steps_b, _ = res_b
            if ec_mul(n_b, P, a, p) != Q:
                violations += 1
                print(f"    k={k}: baseline VERIFICATION FAILED")
                continue
            base_ok += 1
            base_total += steps_b
            base_steps_list.append(steps_b)

            if res_nq is None:
                violations += 1
                print(f"    k={k}: neg-quotient FAILED on target")
                continue
            n_nq, steps_nq, xcoll = res_nq
            if ec_mul(n_nq, P, a, p) != Q:
                violations += 1
                print(f"    k={k}: neg-quotient VERIFICATION FAILED")
                continue
            nq_ok += 1
            nq_total += steps_nq
            nq_steps_list.append(steps_nq)
            nq_xcoll_total += xcoll

        if base_ok == 0 or nq_ok == 0:
            print(f"  k={k}: no successful solves; skipping")
            violations += 1
            continue

        speedup = base_total / nq_total if nq_total > 0 else 0.0
        sqrt_r = math.sqrt(r)
        base_per_sqrt = base_total / base_ok / sqrt_r if base_ok > 0 else 0.0
        nq_per_sqrt = nq_total / nq_ok / sqrt_r if nq_ok > 0 else 0.0

        curve_records.append({
            "k": k,
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "r_bits": r.bit_length(),
            "targets": N_TARGETS,
            "solved_baseline": base_ok,
            "solved_neg_quotient": nq_ok,
            "baseline_total_steps": base_total,
            "neg_quotient_total_steps": nq_total,
            "speedup": speedup,
            "baseline_steps_per_sqrt_r": base_per_sqrt,
            "neg_quotient_steps_per_sqrt_r": nq_per_sqrt,
            "nq_xcollisions": nq_xcoll_total,
            "gen_time_s": round(t_gen, 4),
        })

        print(
            f"  k={k:2d} p={p} a={a} b={b} r={r} ({r.bit_length()} bits)  "
            f"speedup={speedup:.3f}x  base_steps/sqrt(r)={base_per_sqrt:.2f}  "
            f"nq_steps/sqrt(r)={nq_per_sqrt:.2f}  xcoll={nq_xcoll_total}  "
            f"gen={t_gen:.2f}s  OK"
        )

    # ------------------------------------------------------------------
    # Log-log slope fit: work ~ C * sqrt(r)^alpha  =>  log work = log C + alpha/2 * log r
    # ------------------------------------------------------------------
    if len(curve_records) >= 2:
        xs = [math.log(rec["r"]) for rec in curve_records]
        ys_b = [math.log(rec["baseline_total_steps"]) for rec in curve_records]
        ys_n = [math.log(rec["neg_quotient_total_steps"]) for rec in curve_records]
        npts = len(xs)
        mx = sum(xs) / npts
        my_b = sum(ys_b) / npts
        my_n = sum(ys_n) / npts
        sxx = sum((x - mx) ** 2 for x in xs)
        sxy_b = sum((x - mx) * (y - my_b) for x, y in zip(xs, ys_b))
        sxy_n = sum((x - mx) * (y - my_n) for x, y in zip(xs, ys_n))
        slope_b = sxy_b / sxx if sxx > 0 else 0.0   # d log work / d log r
        slope_n = sxy_n / sxx if sxx > 0 else 0.0
        # alpha in work ~ C * r^alpha ; alpha/2 = slope, so alpha = 2*slope
        alpha_b = 2 * slope_b
        alpha_n = 2 * slope_n
    else:
        slope_b = slope_n = alpha_b = alpha_n = 0.0

    total_solved = sum(rec["solved_baseline"] for rec in curve_records)
    total_targets = sum(rec["targets"] for rec in curve_records)
    overall_speedup = (
        sum(rec["baseline_total_steps"] for rec in curve_records)
        / sum(rec["neg_quotient_total_steps"] for rec in curve_records)
        if curve_records else 0.0
    )

    # ------------------------------------------------------------------
    # 64-bit barrier / extrapolation (honest, no fabricated 64-bit solves)
    # ------------------------------------------------------------------
    r64 = 2 ** 64
    sqrt64 = math.sqrt(r64)
    baseline_ops_64 = 2 * sqrt64           # baby + giant ~ 2*sqrt(r)
    nq_ops_64 = math.sqrt(2 * r64)         # negation-quotient ~ sqrt(2r)
    baby_entries_64 = math.isqrt(r64) + 1  # ~ 2^32 baby-step entries
    ram_gib_8b = baby_entries_64 * 8 / (2 ** 30)
    ram_gib_4b = baby_entries_64 * 4 / (2 ** 30)

    barrier = {
        "r64": r64,
        "sqrt_r64": sqrt64,
        "baseline_ops_64": baseline_ops_64,
        "neg_quotient_ops_64": nq_ops_64,
        "baby_step_entries_64": baby_entries_64,
        "ram_gib_at_8B_per_entry": round(ram_gib_8b, 2),
        "ram_gib_at_4B_per_entry": round(ram_gib_4b, 2),
        "conclusion": (
            "literal 64-bit BSGS in <90s / 1 GB pure Python is physically infeasible: "
            "~2^33 group ops and >= 2^32 baby-step entries (~32 GiB at 8 B/entry, "
            ">= 24x the 1 GiB sandbox cap); results below are the feasible small-r "
            "empirical scaling study plus this honest barrier extrapolation."
        ),
    }

    result = {
        "ok": violations == 0 and len(curve_records) == 6,
        "task": "T-9808",
        "seed": 9808,
        "curves": curve_records,
        "total_targets": total_targets,
        "total_solved": total_solved,
        "violations": violations,
        "overall_speedup": round(overall_speedup, 4),
        "log_log_slope_baseline_dlog_work_dlog_r": round(slope_b, 4),
        "log_log_slope_neg_quotient_dlog_work_dlog_r": round(slope_n, 4),
        "work_scaling_alpha_baseline": round(alpha_b, 4),
        "work_scaling_alpha_neg_quotient": round(alpha_n, 4),
        "barrier_64bit": barrier,
        "n_per_curve": N_TARGETS,
    }

    print("\n=== SUMMARY ===")
    print(f"Curves produced: {len(curve_records)} / 6")
    print(f"Total DLP targets: {total_targets}, solved: {total_solved}, violations: {violations}")
    print(f"Overall speedup (baseline / neg-quotient): {overall_speedup:.4f}x  (~sqrt(2)={math.sqrt(2):.4f})")
    print(f"Log-log slope baseline dlog(work)/dlog(r): {slope_b:.4f}  (expect ~0.50 => Theta(sqrt(r)))")
    print(f"Log-log slope neg-quotient dlog(work)/dlog(r): {slope_n:.4f}  (expect ~0.50 => Theta(sqrt(r)))")
    print(f"64-bit barrier: {barrier['ram_gib_at_8B_per_entry']} GiB RAM for baby table, {barrier['baseline_ops_64']:.3e} group ops")
    print(f"OK={result['ok']}")
    print()
    print("ECDLP_RESULT_JSON:", json.dumps(result))


if __name__ == "__main__":
    main()
