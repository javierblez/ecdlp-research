#!/usr/bin/env python3
"""
Deterministic pure-Python benchmark for T-10367 (ECDLP.R1101.H3).

It implements Cheon's two-stage BSGS algorithm from Cheon (2006) for
DLP with auxiliary input [n^d]P on prime-order short-Weierstrass curves
E/F_p: y^2 = x^3 + a*x + b.  The auxiliary point is generated
synthetically from the secret scalar n as R = [n^d mod r]P.  The script
measures actual affine elliptic-curve additions/doublings and scalar
multiplications for Cheon's algorithm and for plain BSGS, verifies 100%
scalar recovery (Q = [n]P), and compares smooth r-1 orders with
safe-prime orders r = 2q + 1.  The smooth curves span 20--40 bits.

Pure Python standard library only; deterministic; well under 90 seconds.
"""
import json
import math

SEED = 20261230

# ----------------------------------------------------------------------
# Operation counters and elliptic-curve arithmetic over F_p.
# ----------------------------------------------------------------------
OPS = 0
SCALAR_MULS = 0


def reset_counters():
    global OPS, SCALAR_MULS
    OPS = 0
    SCALAR_MULS = 0


def ec_add(P, Q, a, p):
    """Affine point addition/doubling on y^2 = x^3 + a*x + b. Counts one
    affine group operation whenever both inputs are finite points."""
    global OPS
    if P is None:
        return Q
    if Q is None:
        return P
    OPS += 1
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2 and y1 == y2:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    """Binary scalar multiplication, counted in affine operations."""
    global SCALAR_MULS
    SCALAR_MULS += 1
    if k == 0 or P is None:
        return None
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, a, p)
        k >>= 1
        if k:
            A = ec_add(A, A, a, p)
    return R


def isqrt_ceil(n):
    s = math.isqrt(n)
    return s if s * s == n else s + 1


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def distinct_prime_factors(n):
    factors = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors.append(n)
    return factors


def primitive_root_prime(r):
    """Primitive root of F_r^*; r is prime."""
    factors = distinct_prime_factors(r - 1)
    for g in range(2, r):
        if all(pow(g, (r - 1) // q, r) != 1 for q in factors):
            return g
    raise ValueError("no primitive root found")


# ----------------------------------------------------------------------
# Plain BSGS and Cheon's two-stage algorithm.
# ----------------------------------------------------------------------
def bsgs(P, Q, r, a, p):
    reset_counters()
    m = isqrt_ceil(r)
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, a, p)
    mP = ec_mul(m, P, a, p)
    neg_mP = None if mP is None else (mP[0], (-mP[1]) % p)
    cur = Q
    found = None
    for i in range(m + 1):
        if cur in baby:
            cand = (i * m + baby[cur]) % r
            if ec_mul(cand, P, a, p) == Q:
                found = cand
                break
        cur = ec_add(cur, neg_mP, a, p)
    recovery_ops = OPS
    recovery_scalars = SCALAR_MULS
    ok = (found is not None and ec_mul(found, P, a, p) == Q)
    return {
        "n": found,
        "ok": ok,
        "m": m,
        "recovery_ops": recovery_ops,
        "total_ops": OPS,
        "scalar_mults": SCALAR_MULS,
    }


def cheon_two_stage(P, Q, R, r, d, a, p):
    """Cheon (2006) Algorithm 1 with BSGS in both stages.

    Inputs: P of prime order r, Q = [n]P, R = [n^d]P, d | (r - 1).
    Let zeta generate F_r^*, d' = (r - 1)/d.  Write n = zeta^k with
    k = k1 + k2*d'.  Stage 1 finds k1 in [0,d') using R; stage 2 finds
    k2 in [0,d) using Q.
    """
    reset_counters()
    zeta = primitive_root_prime(r)
    d_prime = (r - 1) // d

    # Stage 1: find k1 (mod d_prime) with n^d = zeta^(d*k1).
    d1 = isqrt_ceil(d_prime)
    step1_inv = pow(pow(zeta, d, r), -1, r)
    baby1 = {}
    c = 1
    for u in range(d1):
        pt = ec_mul(c, R, a, p)
        if pt not in baby1:
            baby1[pt] = u
        c = c * step1_inv % r
    giant1_step = pow(zeta, d * d1, r)
    c = 1
    k1 = None
    for v in range(d1):
        pt = ec_mul(c, P, a, p)
        if pt in baby1:
            k1 = (baby1[pt] + v * d1) % d_prime
            break
        c = c * giant1_step % r
    if k1 is None:
        raise RuntimeError("Cheon stage 1 collision not found")

    # Stage 2: find k2 (mod d) with n = zeta^(k1 + k2*d_prime).
    d2 = isqrt_ceil(d)
    step2_inv = pow(pow(zeta, d_prime, r), -1, r)
    baby2 = {}
    c = 1
    for u in range(d2):
        pt = ec_mul(c, Q, a, p)
        if pt not in baby2:
            baby2[pt] = u
        c = c * step2_inv % r
    k2_base = pow(zeta, k1, r)
    giant2_step = pow(zeta, d2 * d_prime, r)
    c = k2_base
    k2 = None
    for v in range(d2):
        pt = ec_mul(c, P, a, p)
        if pt in baby2:
            k2 = (baby2[pt] + v * d2) % d
            break
        c = c * giant2_step % r
    if k2 is None:
        raise RuntimeError("Cheon stage 2 collision not found")

    k = (k1 + k2 * d_prime) % (r - 1)
    recovered = pow(zeta, k, r)
    recovery_ops = OPS
    recovery_scalars = SCALAR_MULS
    ok = (ec_mul(recovered, P, a, p) == Q)
    return {
        "n": recovered,
        "ok": ok,
        "d1": d1,
        "d2": d2,
        "k1": k1,
        "k2": k2,
        "recovery_ops": recovery_ops,
        "total_ops": OPS,
        "scalar_mults": SCALAR_MULS,
    }


# ----------------------------------------------------------------------
# Hard-coded synthetic prime-order curves (certified below in the script).
# Smooth r-1 curves have a divisor d near sqrt(r); safe-prime curves have
# r = 2q + 1.  Parameters were found by deterministic curve search and
# are verified from scratch here via [r]P = O and the Hasse bound.
# ----------------------------------------------------------------------
SMOOTH_CURVES = [
    {"bits": 20, "p": 635567, "a": 375137, "b": 427253, "r": 636553, "d": 842, "P": (313410, 343578)},
    {"bits": 24, "p": 13132391, "a": 1455284, "b": 2151603, "r": 13136177, "d": 7673, "P": (1248178, 8444318)},
    {"bits": 28, "p": 170770643, "a": 50734276, "b": 78590179, "r": 170771599, "d": 35533, "P": (134552282, 69933959)},
    {"bits": 32, "p": 3925017631, "a": 11498256, "b": 2797146158, "r": 3925053469, "d": 71777, "P": (472806004, 3887500774)},
    {"bits": 36, "p": 54350952967, "a": 22828269470, "b": 24305414189, "r": 54351068351, "d": 338995, "P": (48557046188, 19870866034)},
    {"bits": 40, "p": 563806955603, "a": 308508862068, "b": 396047944893, "r": 563805907729, "d": 1696657, "P": (468666553699, 552491393653)},
]

SAFE_CURVES = [
    {"bits": 20, "p": 737683, "a": 22579, "b": 566083, "r": 736823, "q": 368411, "P": (247355, 143840)},
    {"bits": 24, "p": 12880183, "a": 9046660, "b": 3779667, "r": 12885683, "q": 6442841, "P": (8214914, 3291786)},
    {"bits": 28, "p": 158201359, "a": 30762681, "b": 131628773, "r": 158215859, "q": 79107929, "P": (12266909, 81519787)},
]


def target_scalars(r, bits, count):
    x = (SEED + 97 * bits) & 0x7FFFFFFF
    out = []
    for _ in range(count):
        x = (1103515245 * x + 12345) & 0x7FFFFFFF
        out.append((x % (r - 1)) + 1)
    return out


def certify_curve(c):
    p, a, b, r = c["p"], c["a"], c["b"], c["r"]
    P = c["P"]
    assert is_prime(p) and p > 3
    assert (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0
    assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
    assert is_prime(r)
    assert ec_mul(r, P, a, p) is None
    # If r | #E and 2r > p+1+2*sqrt(p) >= #E, then #E = r.
    assert 2 * r > p + 1 + 2 * math.isqrt(p) + 2
    return True


def least_squares_slope(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def check_safe_prime_inequality_grid():
    """Small exhaustive sanity check of the Lean inequality H3."""
    checked = 0
    violations = 0
    for q in range(2, 120):
        if not is_prime(q):
            continue
        for d in (1, 2, q, 2 * q):
            for T1 in range(0, 45):
                if T1 * T1 < d:
                    continue
                for T2 in range(0, 120):
                    if d * T2 * T2 < 2 * q:
                        continue
                    checked += 1
                    if T1 * T1 + T2 * T2 < q + 1:
                        violations += 1
    return checked, violations


def main():
    # Certificate: all curves have prime order r (via [r]P=O and Hasse).
    all_certified = True
    for c in SMOOTH_CURVES + SAFE_CURVES:
        reset_counters()
        all_certified = certify_curve(c) and all_certified

    # Verify H3 statement numerically on a small exhaustive grid.
    inequality_checked, inequality_violations = check_safe_prime_inequality_grid()

    smooth_out = []
    smooth_r_vals = []
    smooth_che_scalars = []
    smooth_che_ops = []
    smooth_bsgs_ops = []

    for c in SMOOTH_CURVES:
        p, a, b, r, d, P = c["p"], c["a"], c["b"], c["r"], c["d"], c["P"]
        assert (r - 1) % d == 0
        trial_count = 1 if c["bits"] >= 40 else 3
        targets = target_scalars(r, c["bits"], trial_count)
        che_ops, bsgs_ops, che_sc, bsgs_sc = [], [], [], []
        ok_all = True
        d1 = d2 = m = None
        for n in targets:
            Q = ec_mul(n, P, a, p)
            R = ec_mul(pow(n, d, r), P, a, p)
            che = cheon_two_stage(P, Q, R, r, d, a, p)
            bs = bsgs(P, Q, r, a, p)
            ok_all = ok_all and che["ok"] and bs["ok"] and che["n"] == n and bs["n"] == n
            che_ops.append(che["total_ops"])
            bsgs_ops.append(bs["total_ops"])
            che_sc.append(che["scalar_mults"])
            bsgs_sc.append(bs["scalar_mults"])
            d1, d2, m = che["d1"], che["d2"], bs["m"]
        che_avg = sum(che_ops) / len(che_ops)
        bsgs_avg = sum(bsgs_ops) / len(bsgs_ops)
        smooth_out.append({
            "bits": c["bits"], "p": p, "a": a, "b": b, "r": r, "d": d,
            "k": (r - 1) // d, "P": list(P), "trials": len(targets),
            "stage1_d1": d1, "stage2_d2": d2,
            "cheon_affine_ops_avg": che_avg,
            "bsgs_affine_ops_avg": bsgs_avg,
            "bsgs_over_cheon_ops": bsgs_avg / che_avg,
            "cheon_scalar_mults_avg": sum(che_sc) / len(che_sc),
            "bsgs_scalar_mults_avg": sum(bsgs_sc) / len(bsgs_sc),
            "bsgs_m": m,
            "all_trials_recovered": ok_all,
        })
        smooth_r_vals.append(math.log2(r))
        smooth_che_scalars.append(math.log2(sum(che_sc) / len(che_sc)))
        smooth_che_ops.append(math.log2(che_avg))
        smooth_bsgs_ops.append(math.log2(bsgs_avg))

    safe_out = []
    safe_all_ok = True
    safe_min_scalar_ratio = None

    for c in SAFE_CURVES:
        p, a, b, r, q, P = c["p"], c["a"], c["b"], c["r"], c["q"], c["P"]
        assert r == 2 * q + 1 and is_prime(q)
        # Three trials for 20/24-bit curves, one trial for the 28-bit curve
        # to keep the total deterministic runtime comfortably below 90 s.
        trial_count = 1 if c["bits"] == 28 else 3
        targets = target_scalars(r, c["bits"], trial_count)
        bsgs_ops, bsgs_sc = [], []
        ok_bsgs = True
        for n in targets:
            Q = ec_mul(n, P, a, p)
            bs = bsgs(P, Q, r, a, p)
            ok_bsgs = ok_bsgs and bs["ok"] and bs["n"] == n
            bsgs_ops.append(bs["total_ops"])
            bsgs_sc.append(bs["scalar_mults"])
        bsgs_avg = sum(bsgs_ops) / len(bsgs_ops)

        divisors = [("1", 1), ("2", 2), ("q", q), ("2q", 2 * q)]
        div_out = {}
        for label, d in divisors:
            ops_list, sc_list = [], []
            ok_d = True
            for n in targets:
                Q = ec_mul(n, P, a, p)
                R = ec_mul(pow(n, d, r), P, a, p)
                che = cheon_two_stage(P, Q, R, r, d, a, p)
                ok_d = ok_d and che["ok"] and che["n"] == n
                ops_list.append(che["total_ops"])
                sc_list.append(che["scalar_mults"])
            che_avg = sum(ops_list) / len(ops_list)
            sc_avg = sum(sc_list) / len(sc_list)
            div_out[label] = {
                "d": d,
                "cheon_affine_ops_avg": che_avg,
                "cheon_scalar_mults_avg": sc_avg,
                "cheon_over_bsgs_ops": che_avg / bsgs_avg,
                "all_trials_recovered": ok_d,
            }
            safe_all_ok = safe_all_ok and ok_d
            ratio = sc_avg / math.sqrt(r)
            safe_min_scalar_ratio = ratio if safe_min_scalar_ratio is None else min(safe_min_scalar_ratio, ratio)
        safe_out.append({
            "bits": c["bits"], "p": p, "a": a, "b": b, "r": r, "q": q,
            "P": list(P), "trials": trial_count,
            "bsgs_affine_ops_avg": bsgs_avg,
            "bsgs_scalar_mults_avg": sum(bsgs_sc) / len(bsgs_sc),
            "divisors": div_out,
            "all_trials_recovered": ok_bsgs and all(v["all_trials_recovered"] for v in div_out.values()),
        })
        safe_all_ok = safe_all_ok and ok_bsgs

    # Scaling exponents across smooth curves: Cheon's two-stage table work
    # grows as r^(1/4) (up to a logarithmic factor from scalar multiplication),
    # while plain BSGS affine operations grow as r^(1/2).  Fit both the Cheon
    # affine group-operation count (same metric as BSGS) and its scalar-mult
    # loop count (one per table entry).
    che_exp = least_squares_slope(smooth_r_vals, smooth_che_ops)
    che_scalar_exp = least_squares_slope(smooth_r_vals, smooth_che_scalars)
    bsgs_exp = least_squares_slope(smooth_r_vals, smooth_bsgs_ops)

    smooth_all_ok = all(x["all_trials_recovered"] for x in smooth_out)
    separation_32 = next(x["bsgs_over_cheon_ops"] for x in smooth_out if x["bits"] == 32)
    separation_40 = next(x["bsgs_over_cheon_ops"] for x in smooth_out if x["bits"] == 40)
    safe_collapse_all = all(
        v["cheon_affine_ops_avg"] > item["bsgs_affine_ops_avg"]
        for item in safe_out for v in item["divisors"].values()
    ) and (safe_min_scalar_ratio is not None and safe_min_scalar_ratio >= 0.5)

    result = {
        "ok": True,
        "lean_theorem": "ECDLP.R1101.H3",
        "all_curves_prime_order_certified": all_certified,
        "all_scalar_recovery_100_percent": smooth_all_ok and safe_all_ok,
        "smooth_all_trials_recovered": smooth_all_ok,
        "safe_all_trials_recovered": safe_all_ok,
        "smooth_curves": smooth_out,
        "safe_prime_curves": safe_out,
        "smooth_scaling_exponent_cheon_affine_ops": round(che_exp, 4),
        "smooth_scaling_exponent_cheon_scalar_mults": round(che_scalar_exp, 4),
        "smooth_scaling_exponent_bsgs_affine_ops": round(bsgs_exp, 4),
        "smooth_32bit_bsgs_over_cheon_affine_ops": round(separation_32, 4),
        "smooth_40bit_bsgs_over_cheon_affine_ops": round(separation_40, 4),
        "safe_collapse_verified": safe_collapse_all,
        "safe_min_scalar_calls_over_sqrt_r": round(safe_min_scalar_ratio, 4),
        "safe_prime_inequality_grid_cases": inequality_checked,
        "safe_prime_inequality_violations": inequality_violations,
    }

    assert all_certified
    assert smooth_all_ok and safe_all_ok
    assert inequality_violations == 0
    assert separation_32 > 1.5
    assert separation_40 > 3.0
    assert 0.15 < che_exp < 0.40
    assert 0.15 < che_scalar_exp < 0.35
    assert 0.40 < bsgs_exp < 0.65
    assert bsgs_exp - che_exp > 0.10
    assert safe_collapse_all

    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
