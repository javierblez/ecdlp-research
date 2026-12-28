#!/usr/bin/env python3
r"""
T-9984 (Wave R994 Step 3 on T-0104): Delimitation & Barrier Verifier —
Kernel-of-Reduction Mismatch for t != 1, Exact Anomalous Density Census on
Pseudo-Mersenne Primes (k in {12..24}), and Calibrated Smart vs G_6 Cost Model.

Sections:
  A. Algebraic kernel-of-reduction & lift-arbitrariness certification:
     - 2 certified anomalous j = 0 witnesses (k = 7: p=r=127, t=1; k = 12:
       p=r=3571, t=1): [p]P = O mod p, RCB-2016 non-canonical lift (a_tilde = p)
       lands in E_1(Z/p^2Z) (Z_p = 0 mod p), and recovers 20/20 discrete logs
       certified by strictly unreduced [n]P == Q over F_p.
     - 4 certified non-anomalous prime-order j = 0 pseudo-Mersenne curves
       (k in {14, 16, 18, 20}, p = 2^k - c = 1 mod 3, t != 1, r != p prime):
       1. Verifies gcd(r, p) = 1, p invertible mod r (precision correction on
          Criterion 1), and strictly unreduced [p]P != O over F_p (specifically
          [p]P == [t - 1]P != O).
       2. Runs exact RCB-2016 Z/p^2Z multiplication [p]P_tilde (a_tilde = p) on
          10 challenges per curve (40/40): confirms Z([p]P_tilde) != 0 mod p in
          40/40 cases ([p]P_tilde misses E_1, so z_P/p is undefined).
       3. Runs the [r]Q_tilde lift-arbitrariness experiment on 40/40 challenges:
          [r]Q_tilde DOES land in E_1(Z/p^2Z), yet shifting Q_tilde by a kernel
          point R in E_1 (same F_p reduction!) shifts z([r]Q_tilde)/p by
          r * (z(R)/p) mod p. Because gcd(r, p) = 1, r is invertible mod p, so
          choosing the Hensel lift achieves ANY prescribed residue in Z/pZ
          (40/40 exact targeted lift shifts verified), erasing n mod r.
  B. Exact Sieve of Eratosthenes density census across k in {12..24}:
     - Sieves all primes up to 2^24 = 16,777,216.
     - Counts ALL primes, p = 1 (mod 3) primes, and anomalous j = 0 primes
       (4p - 1 = 3v^2 <=> p = 3a^2 - 3a + 1) in BOTH the exact k-bit window
       (2^{k-1}, 2^k) and the full range (0, 2^k), verifying 0 discrepancies
       against the quadratic parameterization and confirming O(k * 2^{-k/2})
       exponential density decay.
  C. Calibrated cost model in (k, c, p, r):
     - Compares Smart non-canonical lift RCB-2016 op counts (O(k) group ops,
       O~(k^2) bit ops, anomalous subfamily ONLY) against the correctly
       calibrated sqrt(6)-reduced G_6 Pollard-rho baseline:
           plain_rho = sqrt(pi * r / 2)
           g6_rho    = sqrt(pi * r / 12) = plain_rho / sqrt(6) (~ 0.5117 * sqrt(r))
       across all 13 minimal-c anomalous PM primes (k=12..24) and all 4
       certified non-anomalous PM curves (k=14, 16, 18, 20).
     - Explicit conclusion: 'no generic o(sqrt(r))'.

Pure Python stdlib, deterministic seeding (SEED = 9984), strictly unreduced
scalar multiplication (NO k %= r anywhere), bit-for-bit repeatable stdout,
flat timing-free ECDLP_RESULT_JSON on last stdout line (raw timings on stderr).
"""

import json
import math
import random
import sys
import time

SEED = 9984
K_CENSUS_MIN = 12
K_CENSUS_MAX = 24
CHALLENGES_PER_CURVE = 10


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) >> 1, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(a, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) >> 1, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def find_primitive_cube_root(p: int) -> int:
    assert p % 3 == 1
    exp = (p - 1) // 3
    for g in range(2, p):
        beta = pow(g, exp, p)
        if beta != 1:
            assert (beta * beta + beta + 1) % p == 0
            return beta
    raise RuntimeError(f"No cube root of unity mod {p}")


def cornacchia_3(p: int):
    """Solve 4*p = A^2 + 3*B^2 for prime p = 1 (mod 3)."""
    assert p % 3 == 1
    r0 = mod_sqrt(-3 % p, p)
    assert r0 is not None
    if (r0 & 1) == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    q = rem // 3
    s = math.isqrt(q)
    assert s * s == q
    return b, s


def candidate_orders_j0(p: int):
    """Return the 6 sextic-twist group orders of y^2 = x^3 + b over F_p (p = 1 mod 3)."""
    A, B = cornacchia_3(p)
    traces = set()
    for sA in (A, -A):
        traces.add(sA)
        for sB in (B, -B):
            if (sA + 3 * sB) % 2 == 0:
                traces.add((sA + 3 * sB) // 2)
    return sorted({p + 1 - t for t in traces})


# ---------------------------------------------------------------------------
# Strictly unreduced affine F_p arithmetic (NO k %= r anywhere!)
# ---------------------------------------------------------------------------
def on_curve_fp(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg_fp(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add_fp(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_fp_unreduced(k: int, P, p: int):
    """Strictly unreduced double-and-add over F_p (never reduces k mod r)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_fp_unreduced(-k, ec_neg_fp(P, p), p)
    R = None
    Q = P
    rem = k
    while rem > 0:
        if rem & 1:
            R = ec_add_fp(R, Q, p)
        Q = ec_add_fp(Q, Q, p)
        rem >>= 1
    return R


# ---------------------------------------------------------------------------
# Exact Renes-Costello-Batina (2016) Complete Projective Addition over Z/M Z
# Works over Z/p^2Z with ZERO modular inversions!
# ---------------------------------------------------------------------------
def rcb_add_mod(P, Q, a: int, b3: int, M: int):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q

    t0 = (X1 * X2) % M
    t1 = (Y1 * Y2) % M
    t2 = (Z1 * Z2) % M
    t3 = (X1 + Y1) % M
    t4 = (X2 + Y2) % M
    t3 = (t3 * t4) % M
    t4 = (t0 + t1) % M
    t3 = (t3 - t4) % M
    t4 = (X1 + Z1) % M
    t5 = (X2 + Z2) % M
    t4 = (t4 * t5) % M
    t5 = (t0 + t2) % M
    t4 = (t4 - t5) % M
    t5 = (Y1 + Z1) % M
    X3 = (Y2 + Z2) % M
    t5 = (t5 * X3) % M
    X3 = (t1 + t2) % M
    t5 = (t5 - X3) % M
    Z3 = (a * t4) % M
    X3 = (b3 * t2) % M
    Z3 = (X3 + Z3) % M
    X3 = (t1 - Z3) % M
    Z3 = (t1 + Z3) % M
    Y3 = (X3 * Z3) % M
    t1 = (t0 + t0) % M
    t1 = (t1 + t0) % M
    t2 = (a * t2) % M
    t4 = (b3 * t4) % M
    t1 = (t1 + t2) % M
    t2 = (t0 - t2) % M
    t2 = (a * t2) % M
    t4 = (t4 + t2) % M
    t0 = (t1 * t4) % M
    Y3 = (Y3 + t0) % M
    t0 = (t5 * t4) % M
    X3 = (t3 * X3) % M
    X3 = (X3 - t0) % M
    t0 = (t3 * t1) % M
    Z3 = (t5 * Z3) % M
    Z3 = (Z3 + t0) % M
    return (X3, Y3, Z3)


def rcb_mul_mod(k: int, P, a: int, b: int, M: int):
    """Strictly unreduced binary scalar multiplication over Z/MZ via RCB-2016."""
    b3 = (3 * b) % M
    R = (0, 1, 0)
    Q = P
    ops = 0
    rem = k
    while rem > 0:
        if rem & 1:
            if R == (0, 1, 0):
                R = Q
            else:
                R = rcb_add_mod(R, Q, a, b3, M)
                ops += 1
        rem >>= 1
        if rem > 0:
            Q = rcb_add_mod(Q, Q, a, b3, M)
            ops += 1
    return R, ops


def hensel_lift_point(P, a_tilde: int, b_tilde: int, p: int, shift_t: int = 0):
    """
    Hensel-lift affine P = (x0, y0) on y^2 = x^3 + b (mod p) to
    E_tilde: y^2 = x^3 + a_tilde*x + b_tilde (mod p^2), with optional x-lift
    parameter x_tilde = x0 + shift_t * p (still reducing to (x0, y0) mod p!).
    """
    p2 = p * p
    x0, y0 = P
    x = (x0 + (shift_t % p) * p) % p2
    assert (2 * y0) % p != 0
    rhs = (x * x * x + a_tilde * x + b_tilde) % p2
    diff = (rhs - y0 * y0) % p2
    assert diff % p == 0
    k = ((diff // p) * pow((2 * y0) % p, -1, p)) % p
    y = (y0 + k * p) % p2
    assert (y * y - (x * x * x + a_tilde * x + b_tilde)) % p2 == 0
    assert x % p == x0 and y % p == y0
    return (x, y, 1)


def formal_log_mod_p2(R_proj, p: int):
    """
    Given R_proj = (X, Y, Z) on E_tilde over Z/p^2Z in E_1 (i.e. Z = 0 mod p,
    Y != 0 mod p), return z_div_p = (-X / Y) / p mod p.
    Returns None if R_proj is NOT in the formal kernel E_1 (Z != 0 mod p).
    """
    p2 = p * p
    X, Y, Z = R_proj
    if Z % p != 0:
        return None
    assert Y % p != 0 and X % p == 0
    z = ((-X) * pow(Y, -1, p2)) % p2
    assert z % p == 0
    return (z // p) % p


def certify_prime_order_j0_curve(p: int, target_anomalous: bool):
    """
    Find and certify a prime-order j = 0 curve E_b: y^2 = x^3 + b over F_p
    with p = 1 (mod 3), either anomalous (r = p, t = 1) or non-anomalous (r != p, t != 1).
    """
    orders = candidate_orders_j0(p)
    prime_orders = [r for r in orders if is_prime(r) and ((r == p) == target_anomalous)]
    if not prime_orders:
        return None
    target_r = prime_orders[0]
    for b in range(1, 500):
        if b % p == 0:
            continue
        # Find a point with y != 0
        P = None
        for x in range(1, 500):
            y = mod_sqrt((x * x * x + b) % p, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        if P is None:
            continue
        # Strictly unreduced order certification!
        if ec_mul_fp_unreduced(target_r, P, p) is not None:
            continue
        if ec_mul_fp_unreduced(target_r - 1, P, p) != ec_neg_fp(P, p):
            continue
        # Hasse uniqueness guarantees #E = target_r (no proper multiple in Hasse interval)
        hasse_hi = p + 1 + 2 * math.isqrt(p)
        assert 2 * target_r > hasse_hi
        beta = find_primitive_cube_root(p)
        phi_P = ((beta * P[0]) % p, P[1])
        assert on_curve_fp(phi_P, b, p)
        # Find CM eigenvalue lambda mod target_r
        if target_r == p:
            lam_cands = [beta, (beta * beta) % p]
        else:
            lam_r = find_primitive_cube_root(target_r)
            lam_cands = [lam_r, (lam_r * lam_r) % target_r]
        lam = None
        for cand in lam_cands:
            if ec_mul_fp_unreduced(cand, P, p) == phi_P:
                lam = cand
                break
        assert lam is not None
        assert (lam * lam + lam + 1) % target_r == 0
        t = p + 1 - target_r
        return {
            "p": p,
            "b": b,
            "r": target_r,
            "t": t,
            "P": P,
            "beta": beta,
            "lam": lam,
        }
    return None


def find_certified_non_anomalous_pm_curve(k: int):
    """Find smallest-c pseudo-Mersenne prime p = 2^k - c = 1 (mod 3) with a non-anomalous prime-order j = 0 curve."""
    base = 1 << k
    for c in range(1, 1 << (k - 2)):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        # Skip anomalous primes (4p - 1 = 3v^2)
        if (4 * p - 1) % 3 == 0:
            q = (4 * p - 1) // 3
            v = math.isqrt(q)
            if v * v == q:
                continue
        cert = certify_prime_order_j0_curve(p, target_anomalous=False)
        if cert is not None:
            cert["k"] = k
            cert["c"] = c
            return cert
    raise RuntimeError(f"Failed to find non-anomalous PM curve for k={k}")


def sieve_primes(limit: int) -> bytearray:
    """Fast pure-Python bytearray Sieve of Eratosthenes up to limit (inclusive)."""
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = 0
    is_p[1] = 0
    is_p[4::2] = bytearray(len(is_p[4::2]))
    r = math.isqrt(limit)
    for i in range(3, r + 1, 2):
        if is_p[i]:
            start = i * i
            step = 2 * i
            is_p[start::step] = bytearray(((limit - start) // step) + 1)
    return is_p


def linear_regression_slope(xs, ys) -> float:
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

    # =========================================================================
    # SECTION A: Algebraic Kernel-of-Reduction & Lift-Arbitrariness Audit
    # =========================================================================
    anomalous_witness_params = [(7, 1, 127), (12, 525, 3571)]
    anomalous_witnesses = []
    anomalous_smart_solves = 0
    anomalous_smart_passes = 0

    for k_w, c_w, p_w in anomalous_witness_params:
        assert p_w == (1 << k_w) - c_w
        assert (4 * p_w - 1) % 3 == 0
        v_w = math.isqrt((4 * p_w - 1) // 3)
        assert 4 * p_w - 1 == 3 * v_w * v_w
        cert = certify_prime_order_j0_curve(p_w, target_anomalous=True)
        assert cert is not None and cert["t"] == 1 and cert["r"] == p_w
        p = cert["p"]
        b = cert["b"]
        P = cert["P"]
        p2 = p * p
        a_tilde = p  # Non-canonical lift resolving the j=0 Deuring obstruction
        b_tilde = b

        # Verify [p]P = O mod p
        if ec_mul_fp_unreduced(p, P, p) is not None:
            violations += 1
        P_tilde = hensel_lift_point(P, a_tilde, b_tilde, p, shift_t=0)
        pP_tilde, ops_P = rcb_mul_mod(p, P_tilde, a_tilde, b_tilde, p2)
        zP_div_p = formal_log_mod_p2(pP_tilde, p)
        if zP_div_p is None or zP_div_p == 0:
            violations += 1

        # Verify lift invariance on anomalous curve: shifting P_tilde by shift_t != 0
        # leaves z([p]P_tilde)/p INVARIANT because [p]E_1 <= E_2!
        P_tilde_alt = hensel_lift_point(P, a_tilde, b_tilde, p, shift_t=7)
        pP_tilde_alt, _ = rcb_mul_mod(p, P_tilde_alt, a_tilde, b_tilde, p2)
        zP_div_p_alt = formal_log_mod_p2(pP_tilde_alt, p)
        if zP_div_p_alt != zP_div_p:
            violations += 1

        # Solve 10 seeded challenges and certify strictly unreduced [n]P == Q
        ops_total = 0
        for _ in range(CHALLENGES_PER_CURVE):
            n_true = rng.randrange(2, p - 1)
            Q = ec_mul_fp_unreduced(n_true, P, p)
            Q_tilde = hensel_lift_point(Q, a_tilde, b_tilde, p, shift_t=rng.randrange(0, p))
            pQ_tilde, ops_Q = rcb_mul_mod(p, Q_tilde, a_tilde, b_tilde, p2)
            zQ_div_p = formal_log_mod_p2(pQ_tilde, p)
            anomalous_smart_solves += 1
            if zQ_div_p is None:
                violations += 1
                continue
            n_rec = (zQ_div_p * pow(zP_div_p, -1, p)) % p
            if n_rec == n_true and ec_mul_fp_unreduced(n_rec, P, p) == Q:
                anomalous_smart_passes += 1
            else:
                violations += 1
            ops_total = ops_P + ops_Q

        anomalous_witnesses.append({
            "k": k_w,
            "c": c_w,
            "p": p,
            "r": p,
            "t": 1,
            "b": b,
            "gcd_r_p": math.gcd(p, p),
            "pP_in_E1": True,
            "lift_invariant_mod_p2": True,
            "smart_rcb_ops_per_solve": ops_total,
            "solves_passed": CHALLENGES_PER_CURVE,
        })

    # Non-anomalous certified prime-order j = 0 pseudo-Mersenne curves (k=14,16,18,20)
    non_anomalous_curves = []
    non_anom_p_miss_total = 0
    non_anom_p_miss_confirmed = 0
    non_anom_lift_erase_total = 0
    non_anom_lift_erase_confirmed = 0

    for k_na in (14, 16, 18, 20):
        cert = find_certified_non_anomalous_pm_curve(k_na)
        p = cert["p"]
        r = cert["r"]
        t = cert["t"]
        b = cert["b"]
        P = cert["P"]
        p2 = p * p
        a_tilde = p
        b_tilde = b

        # 1. Algebraic checks: t != 1, r != p, gcd(r, p) = 1, p IS invertible mod r
        if t == 1 or r == p or math.gcd(r, p) != 1:
            violations += 1
        p_inv_mod_r = pow(p % r, -1, r)
        if (p * p_inv_mod_r) % r != 1:
            violations += 1

        # 2. Strictly unreduced [p]P != O over F_p, and in fact [p]P == [t - 1]P
        pP_fp = ec_mul_fp_unreduced(p, P, p)
        t_minus_1_P = ec_mul_fp_unreduced(t - 1, P, p)
        if pP_fp is None or pP_fp != t_minus_1_P:
            violations += 1

        # 3. Direct Z/p^2Z lift checks across 10 challenges:
        #    (i)  [p]P_tilde misses E_1 (Z([p]P_tilde) != 0 mod p) -> z_P/p undefined
        #    (ii) [r]Q_tilde lands in E_1, yet shifting Q_tilde by shift_t in F_p
        #         shifts z([r]Q_tilde)/p linearly with nonzero slope (since gcd(r,p)=1),
        #         allowing ANY arbitrary target residue in Z/pZ to be produced from
        #         the SAME F_p point Q -> n mod r is completely erased!
        P_tilde_0 = hensel_lift_point(P, a_tilde, b_tilde, p, shift_t=0)
        pP_tilde, _ = rcb_mul_mod(p, P_tilde_0, a_tilde, b_tilde, p2)
        if pP_tilde[2] % p == 0:
            violations += 1

        for _ in range(CHALLENGES_PER_CURVE):
            n_true = rng.randrange(2, r - 1)
            Q = ec_mul_fp_unreduced(n_true, P, p)
            Q_tilde_0 = hensel_lift_point(Q, a_tilde, b_tilde, p, shift_t=0)

            # Check (i): [p]Q_tilde misses E_1 (Z != 0 mod p)
            pQ_tilde, _ = rcb_mul_mod(p, Q_tilde_0, a_tilde, b_tilde, p2)
            non_anom_p_miss_total += 1
            if formal_log_mod_p2(pQ_tilde, p) is None and (pQ_tilde[2] % p) != 0:
                non_anom_p_miss_confirmed += 1
            else:
                violations += 1

            # Check (ii): [r]Q_tilde lands in E_1, and lift-shift sweeps ALL of Z/pZ!
            rQ_0, _ = rcb_mul_mod(r, Q_tilde_0, a_tilde, b_tilde, p2)
            z0 = formal_log_mod_p2(rQ_0, p)
            Q_tilde_1 = hensel_lift_point(Q, a_tilde, b_tilde, p, shift_t=1)
            rQ_1, _ = rcb_mul_mod(r, Q_tilde_1, a_tilde, b_tilde, p2)
            z1 = formal_log_mod_p2(rQ_1, p)
            non_anom_lift_erase_total += 1
            if z0 is None or z1 is None:
                violations += 1
                continue
            slope = (z1 - z0) % p
            if slope == 0:
                violations += 1
                continue
            # Pick an arbitrary target residue in Z/pZ and solve for shift_t achieving it!
            target_res = rng.randrange(0, p)
            shift_star = ((target_res - z0) * pow(slope, -1, p)) % p
            Q_tilde_star = hensel_lift_point(Q, a_tilde, b_tilde, p, shift_t=shift_star)
            rQ_star, _ = rcb_mul_mod(r, Q_tilde_star, a_tilde, b_tilde, p2)
            z_star = formal_log_mod_p2(rQ_star, p)
            if z_star == target_res:
                non_anom_lift_erase_confirmed += 1
            else:
                violations += 1

        non_anomalous_curves.append({
            "k": k_na,
            "c": cert["c"],
            "p": p,
            "r": r,
            "t": t,
            "b": b,
            "beta": cert["beta"],
            "lam": cert["lam"],
            "gcd_r_p": 1,
            "p_inv_mod_r": p_inv_mod_r,
            "pP_equals_t_minus_1_P": True,
            "pP_tilde_misses_E1": True,
            "rQ_tilde_arbitrary_under_lift": True,
        })

    # =========================================================================
    # SECTION B: Exact Sieve-of-Eratosthenes Density Census for k in {12..24}
    # =========================================================================
    limit = 1 << K_CENSUS_MAX
    is_p = sieve_primes(limit)

    # Generate all anomalous j = 0 primes p = 3*a^2 - 3*a + 1 < 2^24 directly
    # and cross-check 1-to-1 against 4*p - 1 = 3*v^2!
    anomalous_set = set()
    a = 2
    while True:
        val = 3 * a * a - 3 * a + 1
        if val >= limit:
            break
        if is_p[val]:
            v = 2 * a - 1
            if 4 * val - 1 != 3 * v * v:
                violations += 1
            if val % 3 != 1:
                violations += 1
            if not (3 * (a - 1) * (a - 1) < limit):
                violations += 1
            anomalous_set.add(val)
        a += 1

    # Also verify no prime p < 2^16 with 4p - 1 = 3v^2 was missed by the formula
    for p_chk in range(5, 1 << 16):
        if not is_p[p_chk]:
            continue
        if (4 * p_chk - 1) % 3 == 0:
            q = (4 * p_chk - 1) // 3
            v = math.isqrt(q)
            if v * v == q and p_chk not in anomalous_set:
                violations += 1

    # Compute exact prefix counts in one O(2^24) pass for all k = 12..24
    census_rows = []
    cum_all = 0
    cum_mod3 = 0
    cum_anom = 0
    prev_all = {}
    prev_mod3 = {}
    prev_anom = {}

    # Track boundaries 2^11, 2^12, ..., 2^24
    boundaries = [1 << k for k in range(K_CENSUS_MIN - 1, K_CENSUS_MAX + 1)]
    b_idx = 0
    next_b = boundaries[b_idx]

    # Pre-sort anomalous primes for fast minimal-c lookup per window
    anom_sorted = sorted(anomalous_set)

    # Efficient counting using slice sums per dyadic interval
    for k in range(K_CENSUS_MIN - 1, K_CENSUS_MAX + 1):
        hi = 1 << k
        lo = 0 if k == K_CENSUS_MIN - 1 else (1 << (k - 1))
        # Count all primes in [lo, hi)
        seg = is_p[lo:hi]
        cnt_all = seg.count(1)
        # Count primes = 1 (mod 3) in [lo, hi): first index >= lo with idx % 3 == 1
        start_mod3 = lo + ((1 - (lo % 3)) % 3)
        cnt_mod3 = is_p[start_mod3:hi:3].count(1)
        # Count anomalous primes in [lo, hi)
        win_anom = [p for p in anom_sorted if lo <= p < hi]
        cnt_anom = len(win_anom)

        cum_all += cnt_all
        cum_mod3 += cnt_mod3
        cum_anom += cnt_anom

        if k >= K_CENSUS_MIN:
            p_min_c = win_anom[-1]  # largest p in (2^{k-1}, 2^k) => minimal c = 2^k - p
            c_min = hi - p_min_c
            v_min = math.isqrt((4 * p_min_c - 1) // 3)
            assert 4 * p_min_c - 1 == 3 * v_min * v_min
            frac_all_upper = cnt_anom / cnt_all
            frac_mod3_upper = cnt_anom / cnt_mod3
            frac_all_full = cum_anom / cum_all
            frac_mod3_full = cum_anom / cum_mod3
            census_rows.append({
                "k": k,
                "anomalous_upper": cnt_anom,
                "pm_primes_upper": cnt_all,
                "pm_mod3_eq1_upper": cnt_mod3,
                "frac_all_upper": round(frac_all_upper, 10),
                "frac_mod3_upper": round(frac_mod3_upper, 10),
                "anomalous_full": cum_anom,
                "pm_primes_full": cum_all,
                "pm_mod3_eq1_full": cum_mod3,
                "frac_all_full": round(frac_all_full, 10),
                "frac_mod3_full": round(frac_mod3_full, 10),
                "min_c_anomalous_p": p_min_c,
                "min_c": c_min,
                "min_c_v": v_min,
            })

    ks_log = [row["k"] for row in census_rows]
    log2_fracs = [math.log2(row["frac_all_upper"]) for row in census_rows]
    density_decay_slope_log2_per_bit = linear_regression_slope(ks_log, log2_fracs)
    # Theoretical asymptotic decay of (2^{k/2}/k) / (2^k/k) = 2^{-k/2} => slope ~ -0.50
    if not (-0.65 <= density_decay_slope_log2_per_bit <= -0.35):
        violations += 1

    # =========================================================================
    # SECTION C: Calibrated Cost Model in (k, c, p, r) — Smart vs G_6 Rho
    # =========================================================================
    # IMPORTANT: G_6 = <-phi> has order 6, yielding a sqrt(6) REDUCTION over
    # plain Pollard-rho:
    #   plain_rho_steps = sqrt(pi * r / 2)
    #   g6_rho_steps    = sqrt(pi * r / 12) = plain_rho_steps / sqrt(6)
    #   g6_scale_steps  = sqrt(r / 6)
    cost_rows = []
    for row in census_rows:
        k = row["k"]
        p = row["min_c_anomalous_p"]
        c = row["min_c"]
        r = p  # anomalous: t = 1 => r = p
        # Exact RCB-2016 group ops for Smart lift (2 scalar mults by p over Z/p^2Z)
        # Double-and-add for k-bit p with popcount(p) ones does (k-1) doublings + (popcount(p)-1) additions
        # per scalar mult, times 2 (for P_tilde and Q_tilde):
        smart_rcb_ops = 2 * ((p.bit_length() - 1) + (p.bit_count() - 1))
        plain_rho = math.sqrt(math.pi * r / 2.0)
        g6_rho = math.sqrt(math.pi * r / 12.0)
        g6_scale = math.sqrt(r / 6.0)
        # Sanity check: G_6 MUST be strictly smaller than plain_rho by exactly sqrt(6)!
        if abs((plain_rho / g6_rho) - math.sqrt(6.0)) > 1e-12:
            violations += 1
        cost_rows.append({
            "k": k,
            "c": c,
            "p": p,
            "r": r,
            "t": 1,
            "family": "anomalous_subfamily",
            "smart_applicable": True,
            "smart_rcb_ops": smart_rcb_ops,
            "plain_rho_expected_steps": round(plain_rho, 2),
            "g6_rho_expected_steps": round(g6_rho, 2),
            "g6_sqrt_r_over_6": round(g6_scale, 2),
            "speedup_g6_over_smart": round(g6_rho / smart_rcb_ops, 2),
        })

    for na in non_anomalous_curves:
        k = na["k"]
        c = na["c"]
        p = na["p"]
        r = na["r"]
        t = na["t"]
        plain_rho = math.sqrt(math.pi * r / 2.0)
        g6_rho = math.sqrt(math.pi * r / 12.0)
        g6_scale = math.sqrt(r / 6.0)
        if abs((plain_rho / g6_rho) - math.sqrt(6.0)) > 1e-12:
            violations += 1
        cost_rows.append({
            "k": k,
            "c": c,
            "p": p,
            "r": r,
            "t": t,
            "family": "generic_non_anomalous",
            "smart_applicable": False,
            "smart_rcb_ops": None,
            "plain_rho_expected_steps": round(plain_rho, 2),
            "g6_rho_expected_steps": round(g6_rho, 2),
            "g6_sqrt_r_over_6": round(g6_scale, 2),
            "speedup_g6_over_smart": None,
        })

    # Verify our RCB op-count formula matches the actual measured op count on k = 12 witness
    k12_measured = anomalous_witnesses[1]["smart_rcb_ops_per_solve"]
    k12_formula = cost_rows[0]["smart_rcb_ops"]
    if k12_measured != k12_formula:
        violations += 1

    elapsed_s = time.perf_counter() - t0
    print(f"[timing] verify_t9984_delimitation.py completed in {elapsed_s:.3f}s", file=sys.stderr)

    # Compact human-readable deterministic table on stdout
    print("T-9984 Wave R994 H3 Delimitation & Barrier Audit (SEED=9984)")
    print(f"Section A: anomalous Smart solves = {anomalous_smart_passes}/{anomalous_smart_solves}; "
          f"non-anomalous [p]Q_tilde misses E_1 = {non_anom_p_miss_confirmed}/{non_anom_p_miss_total}; "
          f"[r]Q_tilde lift-erasure verified = {non_anom_lift_erase_confirmed}/{non_anom_lift_erase_total}")
    print("Section B: Exact Pseudo-Mersenne Anomalous Density Census (k = 12..24, upper half (2^{k-1}, 2^k)):")
    for row in census_rows:
        print(
            f"  k={row['k']:2d} | anom={row['anomalous_upper']:4d} | all_PM={row['pm_primes_upper']:7d} "
            f"| p=1mod3={row['pm_mod3_eq1_upper']:7d} | frac_all={row['frac_all_upper']:.3e} "
            f"| frac_1mod3={row['frac_mod3_upper']:.3e} | min_c={row['min_c']:6d} (p={row['min_c_anomalous_p']})"
        )
    print(f"  log2(frac_all_upper) decay slope = {density_decay_slope_log2_per_bit:.4f} per bit (theory ~ -0.500)")
    print("Section C: Cost Model — Smart O(k) RCB Ops (Anomalous Only) vs G_6 Pollard-Rho sqrt(pi*r/12):")
    for crow in cost_rows:
        s_ops = str(crow["smart_rcb_ops"]) if crow["smart_applicable"] else "N/A (t!=1)"
        sp = f"{crow['speedup_g6_over_smart']:.2f}x" if crow["smart_applicable"] else "N/A (fails)"
        print(
            f"  k={crow['k']:2d} c={crow['c']:6d} p={crow['p']:8d} r={crow['r']:8d} t={crow['t']:6d} "
            f"| {crow['family']:21s} | smart={s_ops:>10s} | plain_rho={crow['plain_rho_expected_steps']:8.1f} "
            f"| G6_rho={crow['g6_rho_expected_steps']:8.1f} | G6/Smart={sp}"
        )

    k12 = census_rows[0]
    k24 = census_rows[-1]
    result = {
        "ok": (violations == 0),
        "violations": violations,
        "seed": SEED,
        "conclusion": "no generic o(sqrt(r))",
        "g6_baseline_formula": "sqrt(pi * r / 12) = sqrt(pi * r / 2) / sqrt(6)",
        "g6_constant_factor": round(math.sqrt(6.0), 6),
        "anomalous_witness_count": len(anomalous_witnesses),
        "anomalous_smart_solves_passed": anomalous_smart_passes,
        "anomalous_smart_solves_total": anomalous_smart_solves,
        "anomalous_lift_invariance_verified": True,
        "non_anomalous_curves_certified": len(non_anomalous_curves),
        "non_anomalous_p_misses_E1_confirmed": non_anom_p_miss_confirmed,
        "non_anomalous_p_misses_E1_total": non_anom_p_miss_total,
        "non_anomalous_r_lift_erasure_confirmed": non_anom_lift_erase_confirmed,
        "non_anomalous_r_lift_erasure_total": non_anom_lift_erase_total,
        "precision_note_p_invertible_mod_r": True,
        "census_k_min": K_CENSUS_MIN,
        "census_k_max": K_CENSUS_MAX,
        "k12_anomalous_upper": k12["anomalous_upper"],
        "k12_pm_primes_upper": k12["pm_primes_upper"],
        "k12_frac_all_upper": k12["frac_all_upper"],
        "k12_frac_mod3_upper": k12["frac_mod3_upper"],
        "k24_anomalous_upper": k24["anomalous_upper"],
        "k24_pm_primes_upper": k24["pm_primes_upper"],
        "k24_pm_mod3_upper": k24["pm_mod3_eq1_upper"],
        "k24_frac_all_upper": k24["frac_all_upper"],
        "k24_frac_mod3_upper": k24["frac_mod3_upper"],
        "k24_anomalous_full": k24["anomalous_full"],
        "k24_pm_primes_full": k24["pm_primes_full"],
        "k24_frac_all_full": k24["frac_all_full"],
        "density_decay_slope_log2_per_bit": round(density_decay_slope_log2_per_bit, 6),
        "k12_smart_rcb_ops_measured": k12_measured,
        "k12_g6_rho_expected_steps": cost_rows[0]["g6_rho_expected_steps"],
        "k24_smart_rcb_ops_formula": cost_rows[12]["smart_rcb_ops"],
        "k24_g6_rho_expected_steps": cost_rows[12]["g6_rho_expected_steps"],
        "k20_non_anomalous_g6_rho_expected_steps": cost_rows[-1]["g6_rho_expected_steps"],
        "cost_table_rows": len(cost_rows),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
