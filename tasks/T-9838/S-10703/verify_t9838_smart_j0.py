#!/usr/bin/env python3
"""
T-9838 (Wave R987 Step 2 on T-0104):
Smart-Satoh-Araki p-adic Formal-Group Logarithm Attack on Anomalous j = 0 Curves
E_b / F_p : y^2 = x^3 + b with #E_b(F_p) = p (trace t = 1, p = 3a^2 - 3a + 1).

Self-contained pure-stdlib deterministic verifier (SEED = 9838).
Certifies:
  1. 8 anomalous j = 0 pseudo-Mersenne curves p = 2^k - c = 3a^2 - 3a + 1 across
     k in {3, 7, 13, 17, 21, 25, 29, 35} (including p = 7, b = 5 and p = 127)
     plus 3 cryptographic-scale anomalous j = 0 primes (k in {64, 96, 128}).
  2. Exact canonical-lift obstruction on j = 0 curves: keeping a_tilde = 0 mod p^2
     (both b_tilde = b and b_tilde = b + p) yields the Deuring canonical lift where
     [p]P_tilde = O mod p^2 identically (psi_p = 0), while perturbing a_tilde = p
     escapes the canonical lift and yields a non-degenerate isomorphism
     psi_p : E_b(F_p) -> (Z/pZ, +).
  3. 100% strictly unreduced [n]P == Q verification across all 216 recoveries
     (ZERO k %= r anywhere in scalar multiplication) and 100% agreement with
     independent brute-force discrete log on small primes (p = 7, 127, 7351).
  4. Exact operation-count scaling in k = bit_length(p): O(log p) RCB-2016
     projective Z/p^2Z group operations (linear OLS slope ~ 1.000 in k) and
     polynomial-in-log-p bit complexity vs Theta(sqrt(r)) generic baseline.
  5. Non-anomalous j = 0 control (p = 1009, b = 11, r = 967 != p): confirms that [r]R_tilde
     does not vanish mod p^2 when r != p, destroying Smart-Satoh-Araki recovery.

Scope: Polynomial-in-log-p attack restricted strictly to the measure-zero anomalous
subfamily (t = 1, p = 3a^2 - 3a + 1, density O(2^{-k/2})). No o(sqrt(r)) claim on
general prime-order j = 0 CM curves.
"""

import json
import math
import random
import sys
import time

SEED = 9838


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) >> 1, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(n, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) >> 1, p)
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


# ---------------------------------------------------------------------------
# Strictly unreduced affine arithmetic on E : y^2 = x^3 + a*x + b over F_p
# (NEVER reduces scalars modulo r or p!)
# ---------------------------------------------------------------------------
def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Strictly unreduced binary double-and-add; never reduces k mod order."""
    if k < 0:
        raise ValueError("negative scalar")
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def exhaustive_point_count_j0(b: int, p: int) -> int:
    """Exact affine + infinity count of E_b(F_p) : y^2 = x^3 + b."""
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) >> 1, p) == 1:
            cnt += 2
    return cnt


# ---------------------------------------------------------------------------
# Complete Renes-Costello-Batina (EUROCRYPT 2016, Algorithm 1) projective
# addition over Z / p^2 Z (12 ring multiplications per add/dbl, zero inversions)
# ---------------------------------------------------------------------------
def rcb1_add(P, Q, a: int, b3: int, mod: int):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % mod
    t5 = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % mod
    Z3 = (a * t4 + b3 * t2) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (3 * t0) % mod
    t2 = (a * t2) % mod
    t4 = (b3 * t4) % mod
    t1 = (t1 + t2) % mod
    t2 = (a * (t0 - t2)) % mod
    t4 = (t4 + t2) % mod
    Y3 = (Y3 + t1 * t4) % mod
    X3 = (t3 * X3 - t5 * t4) % mod
    Z3 = (t5 * Z3 + t3 * t1) % mod
    return (X3, Y3, Z3)


def rcb1_mul_counted(k: int, P, a: int, b: int, mod: int):
    """Unreduced binary double-and-add over Z/p^2Z returning (R, rcb_adds, ring_muls)."""
    b3 = (3 * b) % mod
    R = (0, 1, 0)
    Q = P
    adds = 0
    while k > 0:
        if k & 1:
            R = rcb1_add(R, Q, a, b3, mod)
            adds += 1
        Q = rcb1_add(Q, Q, a, b3, mod)
        adds += 1
        k >>= 1
    # RCB Alg 1 uses 12 general ring multiplications (plus 3 mul-by-a and 2 mul-by-b3 = 17 muls total)
    return R, adds, 17 * adds


def hensel_lift_point(P, a_t: int, b_t: int, p: int):
    """Lift affine P = (x0, y0) with y0 != 0 mod p to E_tilde(Z/p^2Z) keeping x = x0."""
    x0, y0 = P
    p2 = p * p
    if y0 % p == 0:
        raise ValueError("Cannot Hensel-lift 2-torsion point with y = 0 mod p")
    f = (x0 * x0 * x0 + a_t * x0 + b_t - y0 * y0) % p2
    assert f % p == 0
    step = ((f // p) * pow((2 * y0) % p, -1, p)) % p
    y = (y0 + step * p) % p2
    assert (y * y - (x0 * x0 * x0 + a_t * x0 + b_t)) % p2 == 0
    return (x0, y, 1)


def formal_group_log(R, p: int):
    """Extract psi_p(R) = (-X / Y) / p mod p for R in formal group E_hat(p Z_p)."""
    X, Y, Z = R
    p2 = p * p
    # Formal group condition mod p^2: Z == 0 mod p^2, X == 0 mod p, Y != 0 mod p
    if Z % p2 != 0 or X % p != 0 or Y % p == 0:
        return None
    t = ((-X) * pow(Y, -1, p2)) % p2
    if t % p != 0:
        return None
    return (t // p) % p


def smart_satoh_araki_dlp(P, Q, b: int, p: int, a_t=None, b_t=None):
    """
    Smart-Satoh-Araki p-adic formal-group DLP on anomalous j = 0 curve
    E_b / F_p : y^2 = x^3 + b with #E_b(F_p) = p.
    Uses non-canonical lift a_tilde = p, b_tilde = b by default.
    Returns (n_rec, total_rcb_adds, total_ring_muls, psi_P, psi_Q).
    """
    if a_t is None:
        a_t = p
    if b_t is None:
        b_t = b
    p2 = p * p
    Pt = hensel_lift_point(P, a_t, b_t, p)
    Qt = hensel_lift_point(Q, a_t, b_t, p)
    Rp, adds_p, muls_p = rcb1_mul_counted(p, Pt, a_t, b_t, p2)
    Rq, adds_q, muls_q = rcb1_mul_counted(p, Qt, a_t, b_t, p2)
    psi_p = formal_group_log(Rp, p)
    psi_q = formal_group_log(Rq, p)
    if psi_p is None or psi_q is None or psi_p == 0:
        return None, adds_p + adds_q, muls_p + muls_q, psi_p, psi_q
    n_rec = (psi_q * pow(psi_p, -1, p)) % p
    return n_rec, adds_p + adds_q, muls_p + muls_q, psi_p, psi_q


def brute_force_dlp(P, Q, p: int):
    """Independent brute-force discrete log on E_b(F_p) with a = 0."""
    cur = P
    for n in range(1, p):
        if cur == Q:
            return n
        cur = ec_add(cur, P, 0, p)
    return None


def find_anomalous_b_and_P(p: int, preferred_b=None):
    """Find b in [1..p-1] and generator P with strictly unreduced [p]P == O."""
    candidates = [preferred_b] if preferred_b is not None else list(range(1, 200))
    for b in candidates:
        if b % p == 0:
            continue
        # Find a point with y != 0 mod p
        P = None
        for x in range(1, min(p, 500)):
            rhs = (x * x * x + b) % p
            if rhs == 0:
                continue
            y = tonelli_shanks(rhs, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        if P is None:
            continue
        # Strictly unreduced [p]P == O and [p - 1]P == -P
        if ec_mul_unreduced(p, P, 0, p) is None and ec_mul_unreduced(p - 1, P, 0, p) == ec_neg(P, p):
            # Hasse-Lagrange uniqueness check: for prime p >= 7, 2*p > p + 1 + 2*isqrt(p)
            assert 2 * p > p + 1 + 2 * math.isqrt(p)
            return b, P
    raise RuntimeError(f"Failed to find anomalous b for p={p}")


def find_large_anomalous_prime(target_bits: int):
    """Deterministic smallest anomalous j = 0 prime p = 3a^2 - 3a + 1 >= 2^(target_bits - 1)."""
    lo = 1 << (target_bits - 1)
    a = (3 + math.isqrt(12 * lo - 3)) // 6
    while True:
        p = 3 * a * a - 3 * a + 1
        if p >= lo and p.bit_length() == target_bits and is_prime(p):
            return a, p
        a += 1


def ols_slope(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 8 anomalous j = 0 pseudo-Mersenne primes p = 2^k - c = 3a^2 - 3a + 1
    pm_specs = [
        ("C03", 3, 1, 2, 7, 5, True),
        ("C07", 7, 1, 7, 127, None, True),
        ("C13", 13, 841, 50, 7351, None, True),
        ("C17", 17, 1903, 208, 129169, None, False),
        ("C21", 21, 17983, 833, 2079169, None, False),
        ("C25", 25, 37513, 3343, 33516919, None, False),
        ("C29", 29, 78655, 13377, 536792257, None, False),
        ("C35", 35, 860341, 107019, 34358878027, None, False),
    ]

    # 3 cryptographic-scale anomalous j = 0 primes p = 3a^2 - 3a + 1
    large_specs = []
    for k_bits in (64, 96, 128):
        a_val, p_val = find_large_anomalous_prime(k_bits)
        c_val = (1 << k_bits) - p_val
        large_specs.append((f"C{k_bits}", k_bits, c_val, a_val, p_val, None, False))

    all_specs = pm_specs + large_specs

    res = {
        "seed": SEED,
        "n_anomalous_curves": len(all_specs),
        "n_pseudo_mersenne_curves": len(pm_specs),
        "n_large_curves": len(large_specs),
    }

    total_trials = 0
    total_smart_ok = 0
    total_unreduced_verified = 0
    total_brute_checked = 0
    total_brute_matched = 0
    canonical_a0_all_zero = 0
    canonical_a0_bp_all_zero = 0
    noncanonical_ap_nonzero = 0

    ks_log = []
    adds_log = []
    bitops_log = []

    print("T-9838 Smart-Satoh-Araki p-adic DLP on Anomalous j = 0 Curves")
    print("=" * 78)

    for tag, k_bits, c_exp, a_param, p, pref_b, do_brute in all_specs:
        # 1. Verify exact Diophantine parameterization p = 3a^2 - 3a + 1 and 4p - 1 = 3(2a-1)^2
        if not is_prime(p) or p != 3 * a_param * a_param - 3 * a_param + 1:
            violations += 1
        if 4 * p - 1 != 3 * (2 * a_param - 1) ** 2:
            violations += 1
        if (1 << k_bits) - p != c_exp:
            violations += 1

        b, P = find_anomalous_b_and_P(p, preferred_b=pref_b)
        if not ec_on_curve(P, 0, b, p):
            violations += 1
        # Independent exact point count for small primes
        if do_brute:
            exact_ord = exhaustive_point_count_j0(b, p)
            if exact_ord != p:
                violations += 1

        # 2. Verify j = 0 canonical-lift obstruction: a_tilde = 0 (for b and b + p) gives psi_p == 0
        p2 = p * p
        Pt_can0 = hensel_lift_point(P, 0, b, p)
        Rp_can0, _, _ = rcb1_mul_counted(p, Pt_can0, 0, b, p2)
        psi_can0 = formal_group_log(Rp_can0, p)
        if psi_can0 == 0:
            canonical_a0_all_zero += 1
        else:
            violations += 1

        Pt_can1 = hensel_lift_point(P, 0, (b + p) % p2, p)
        Rp_can1, _, _ = rcb1_mul_counted(p, Pt_can1, 0, (b + p) % p2, p2)
        psi_can1 = formal_group_log(Rp_can1, p)
        if psi_can1 == 0:
            canonical_a0_bp_all_zero += 1
        else:
            violations += 1

        Pt_nc = hensel_lift_point(P, p, b, p)
        Rp_nc, _, _ = rcb1_mul_counted(p, Pt_nc, p, b, p2)
        psi_nc = formal_group_log(Rp_nc, p)
        if psi_nc is not None and psi_nc != 0:
            noncanonical_ap_nonzero += 1
        else:
            violations += 1

        # 3. Build deterministic test scalars
        if p == 7:
            scalars = [1, 2, 3, 4, 5, 6]
        elif p == 127:
            scalars = [1, 2, p - 2, p - 1]
            while len(scalars) < 30:
                cand = rng.randrange(3, p - 2)
                if cand not in scalars:
                    scalars.append(cand)
        else:
            scalars = [1, 2, p - 2, p - 1]
            while len(scalars) < 20:
                cand = rng.randrange(3, p - 2)
                if cand not in scalars:
                    scalars.append(cand)

        curve_ok = 0
        curve_brute = 0
        rcb_adds_list = []
        ring_muls_list = []
        for n_true in scalars:
            total_trials += 1
            Q = ec_mul_unreduced(n_true, P, 0, p)
            if Q is None or not ec_on_curve(Q, 0, b, p):
                violations += 1
                continue
            n_rec, r_adds, r_muls, psi_P, psi_Q = smart_satoh_araki_dlp(P, Q, b, p)
            rcb_adds_list.append(r_adds)
            ring_muls_list.append(r_muls)
            if n_rec != n_true:
                violations += 1
            else:
                total_smart_ok += 1
            # Strictly unreduced [n_rec]P == Q verification
            if n_rec is not None and ec_mul_unreduced(n_rec, P, 0, p) == Q:
                total_unreduced_verified += 1
                curve_ok += 1
            else:
                violations += 1
            # Independent brute-force verification on small primes
            if do_brute:
                total_brute_checked += 1
                n_bf = brute_force_dlp(P, Q, p)
                if n_bf == n_rec and n_bf == n_true:
                    total_brute_matched += 1
                    curve_brute += 1
                else:
                    violations += 1

        mean_adds = sum(rcb_adds_list) / len(rcb_adds_list)
        mean_muls = sum(ring_muls_list) / len(ring_muls_list)
        # Deterministic schoolbook bit-op proxy: ring_muls * (2 * k_bits)^2
        bit_ops = int(round(mean_muls)) * (2 * k_bits) ** 2
        g6_rho_ops = math.sqrt(math.pi * float(p) / 12.0)

        ks_log.append(math.log(k_bits))
        adds_log.append(math.log(mean_adds))
        bitops_log.append(math.log(bit_ops))

        # Store safe-int or string for > 2^53 - 1
        p_out = str(p) if p > (1 << 53) - 1 else p
        c_out = str(c_exp) if c_exp > (1 << 53) - 1 else c_exp
        a_out = str(a_param) if a_param > (1 << 53) - 1 else a_param

        res[f"{tag}_k"] = k_bits
        res[f"{tag}_p"] = p_out
        res[f"{tag}_c"] = c_out
        res[f"{tag}_a_param"] = a_out
        res[f"{tag}_b"] = b
        res[f"{tag}_trials"] = len(scalars)
        res[f"{tag}_verified"] = curve_ok
        res[f"{tag}_brute_matched"] = curve_brute if do_brute else 0
        res[f"{tag}_smart_rcb_adds"] = int(round(mean_adds))
        res[f"{tag}_smart_ring_muls"] = int(round(mean_muls))
        res[f"{tag}_smart_schoolbook_bitops"] = str(bit_ops) if bit_ops > (1 << 53) - 1 else bit_ops
        res[f"{tag}_adds_over_k"] = round(mean_adds / k_bits, 4)

        print(
            f"  {tag:4s} (k={k_bits:3d}, b={b:2d}): {curve_ok:2d}/{len(scalars):2d} [n]P==Q "
            f"(brute={curve_brute:2d}) | adds={int(round(mean_adds)):3d} "
            f"(adds/k={mean_adds/k_bits:.2f}) | G6-rho~{g6_rho_ops:.2e}"
        )

    # 4. Non-anomalous j = 0 control: p = 1009, b = 11, r = 967 != p (trace t = 43)
    p_ctrl, b_ctrl = 1009, 11
    r_ctrl = exhaustive_point_count_j0(b_ctrl, p_ctrl)
    assert r_ctrl == 967 and is_prime(r_ctrl) and r_ctrl != p_ctrl
    P_ctrl = None
    for x in range(1, 100):
        rhs = (x * x * x + b_ctrl) % p_ctrl
        y = tonelli_shanks(rhs, p_ctrl)
        if y is not None and y != 0:
            P_ctrl = (x, y)
            break
    assert ec_mul_unreduced(r_ctrl, P_ctrl, 0, p_ctrl) is None
    assert ec_mul_unreduced(r_ctrl - 1, P_ctrl, 0, p_ctrl) == ec_neg(P_ctrl, p_ctrl)

    # Attempt formal-group [r]P_tilde ratio on non-anomalous curve across 20 targets
    p2_ctrl = p_ctrl * p_ctrl
    Pt_ctrl = hensel_lift_point(P_ctrl, p_ctrl, b_ctrl, p_ctrl)
    Rp_ctrl, _, _ = rcb1_mul_counted(r_ctrl, Pt_ctrl, p_ctrl, b_ctrl, p2_ctrl)
    psi_P_ctrl = formal_group_log(Rp_ctrl, p_ctrl)
    # Also verify [p]P_tilde is NOT in the formal group mod p^2 because p != r
    Rp_ctrl_p, _, _ = rcb1_mul_counted(p_ctrl, Pt_ctrl, p_ctrl, b_ctrl, p2_ctrl)
    ctrl_p_in_fg = formal_group_log(Rp_ctrl_p, p_ctrl) is not None
    if ctrl_p_in_fg:
        violations += 1

    ctrl_hits = 0
    ctrl_trials = 20
    for _ in range(ctrl_trials):
        n_true = rng.randrange(2, r_ctrl - 1)
        Q_ctrl = ec_mul_unreduced(n_true, P_ctrl, 0, p_ctrl)
        Qt_ctrl = hensel_lift_point(Q_ctrl, p_ctrl, b_ctrl, p_ctrl)
        Rq_ctrl, _, _ = rcb1_mul_counted(r_ctrl, Qt_ctrl, p_ctrl, b_ctrl, p2_ctrl)
        psi_Q_ctrl = formal_group_log(Rq_ctrl, p_ctrl)
        if psi_P_ctrl not in (None, 0) and psi_Q_ctrl is not None:
            guess = (psi_Q_ctrl * pow(psi_P_ctrl, -1, p_ctrl)) % p_ctrl
            if guess == n_true:
                ctrl_hits += 1

    # Scaling OLS slopes in k = log2(p)
    slope_adds_vs_k = round(ols_slope(ks_log, adds_log), 5)
    slope_bitops_vs_k = round(ols_slope(ks_log, bitops_log), 5)

    res.update({
        "total_trials": total_trials,
        "total_smart_recovered": total_smart_ok,
        "total_unreduced_verified": total_unreduced_verified,
        "total_brute_checked": total_brute_checked,
        "total_brute_matched": total_brute_matched,
        "canonical_a0_zero_count": canonical_a0_all_zero,
        "canonical_a0_bp_zero_count": canonical_a0_bp_all_zero,
        "noncanonical_ap_nonzero_count": noncanonical_ap_nonzero,
        "slope_log_adds_vs_log_k": slope_adds_vs_k,
        "slope_log_bitops_vs_log_k": slope_bitops_vs_k,
        "control_non_anomalous_p": p_ctrl,
        "control_non_anomalous_r": r_ctrl,
        "control_p_in_formal_group": ctrl_p_in_fg,
        "control_smart_hits_of_20": ctrl_hits,
        "violations": violations,
        "ok": (
            violations == 0
            and total_smart_ok == total_trials
            and total_unreduced_verified == total_trials
            and total_brute_matched == total_brute_checked
            and canonical_a0_all_zero == len(all_specs)
            and canonical_a0_bp_all_zero == len(all_specs)
            and noncanonical_ap_nonzero == len(all_specs)
            and not ctrl_p_in_fg
        ),
    })

    elapsed = time.perf_counter() - t0
    print(f"\nCanonical-lift obstruction: a=0 zero={canonical_a0_all_zero}/{len(all_specs)}, "
          f"a=0&b+p zero={canonical_a0_bp_all_zero}/{len(all_specs)}, "
          f"a=p nonzero={noncanonical_ap_nonzero}/{len(all_specs)}")
    print(f"Scaling slopes vs k = log2(p): log(adds)/log(k) = {slope_adds_vs_k} (theory 1.000), "
          f"log(schoolbook_bitops)/log(k) = {slope_bitops_vs_k} (theory 3.000)")
    print(f"Non-anomalous control (p={p_ctrl}, b={b_ctrl}, r={r_ctrl}): "
          f"[p]P in formal group={ctrl_p_in_fg}, lift-ratio hits={ctrl_hits}/{ctrl_trials}")
    print(f"Summary: recovered={total_smart_ok}/{total_trials}, unreduced={total_unreduced_verified}/{total_trials}, "
          f"brute={total_brute_matched}/{total_brute_checked}, violations={violations}, ok={res['ok']}")
    print(f"[verify_t9838_smart_j0] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
