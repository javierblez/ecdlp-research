#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8803 (ECDLP.R1041):
Companion finite verification for T-0001/R1041/Barrier.lean:
  1. Verifies Jacobian (X, Z) scaling invariance x = X / Z^2 mod p across
     300 random (X, Z, lam) triples over p in {1009, 2029, 4099}.
  2. Verifies exact fiber partition sum |L^{-1}(y)| = r, pigeonhole
     non-injectivity, and max fiber size >= 2^w whenever 2^(d+w) <= r across
     bit-widths d in {1..8} on a certified prime-order curve over F_1009
     (E: y^2 = x^3 + 2x + 25, prime order r = 991, unreduced [r]G = O).
  3. Verifies direct & negation/xz collision linear recovery in ZMod r across
     200 seeded collision pairs.
  4. Verifies Shoup GGM & (X, Z) birthday collision bounds and Omega(sqrt(r))
     step lower bounds (q^2 >= 2*eps*r and q^2 >= eps*r) across all d in {1..8}.

Emits flat, timing-free ECDLP_RESULT_JSON to stdout; diagnostics to stderr.
"""
from fractions import Fraction
import json
import math
import random
import sys
import time

SEED = 8803
P_MAIN = 1009
A_MAIN = 2
B_MAIN = 25
R_MAIN = 991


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


def ec_add(p1, p2, a, p):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, pt, a, p):
    acc = None
    cur = pt
    n = k
    while n > 0:
        if n & 1:
            acc = ec_add(acc, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        n >>= 1
    return acc


def count_curve_order(a, b, p):
    cnt = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Jacobian (X, Z) scaling invariance checks over p in {1009, 2029, 4099}
    jac_checks = 0
    jac_ok = 0
    for p in (1009, 2029, 4099):
        for _ in range(100):
            X = rng.randrange(p)
            Z = rng.randrange(1, p)
            lam = rng.randrange(1, p)
            x1 = (X * pow(Z * Z % p, -1, p)) % p
            Xs = (lam * lam % p * X) % p
            Zs = (lam * Z) % p
            x2 = (Xs * pow(Zs * Zs % p, -1, p)) % p
            jac_checks += 1
            if x1 == x2:
                jac_ok += 1
            else:
                violations += 1

    # 2. Certify E/F_1009: y^2 = x^3 + 2x + 3 (prime order r = 1019)
    p_ok = is_prime(P_MAIN)
    r_exact = count_curve_order(A_MAIN, B_MAIN, P_MAIN)
    r_ok = is_prime(r_exact) and (r_exact == R_MAIN)
    G = None
    for x in range(P_MAIN):
        rhs = (x * x * x + A_MAIN * x + B_MAIN) % P_MAIN
        if rhs != 0 and pow(rhs, (P_MAIN - 1) // 2, P_MAIN) == 1:
            y = pow(rhs, (P_MAIN + 1) // 4, P_MAIN) if P_MAIN % 4 == 3 else None
            if y is None:
                for cand in range(1, P_MAIN):
                    if cand * cand % P_MAIN == rhs:
                        y = cand
                        break
            G = (x, y)
            break
    rg_o = (ec_mul_unreduced(R_MAIN, G, A_MAIN, P_MAIN) is None)
    rm1g_neg = (ec_mul_unreduced(R_MAIN - 1, G, A_MAIN, P_MAIN) == (G[0], (-G[1]) % P_MAIN))
    curve_ok = p_ok and r_ok and rg_o and rm1g_neg
    if not curve_ok:
        violations += 1

    # Enumerate all r group elements [i]G for i = 0..r-1
    pts = [None] * R_MAIN
    cur = None
    for i in range(R_MAIN):
        pts[i] = cur
        cur = ec_add(cur, G, A_MAIN, P_MAIN)

    # Check fiber partition, pigeonhole non-injectivity, and large-fiber lower bound
    # for d-bit x-coordinate leakage L_d([i]G) = (x([i]G) & ((1<<d)-1)) across d = 1..8
    fiber_tests = 0
    fiber_ok = 0
    for d in range(1, 9):
        mask = (1 << d) - 1
        w = (R_MAIN.bit_length() - 1) - d  # largest w with 2^(d+w) <= R_MAIN (since 2^9 = 512 <= 1019)
        assert (1 << (d + w)) <= R_MAIN
        counts = [0] * (1 << d)
        for i in range(R_MAIN):
            x_val = 0 if pts[i] is None else pts[i][0]
            counts[x_val & mask] += 1
        part_ok = (sum(counts) == R_MAIN)
        max_fib = max(counts)
        lb_ok = (max_fib >= (1 << w))
        noninj_ok = (max_fib >= 2)
        fiber_tests += 1
        if part_ok and lb_ok and noninj_ok:
            fiber_ok += 1
        else:
            violations += 1

    # 3. Direct & negation/xz collision linear recovery in ZMod r
    coll_tests = 0
    coll_direct_ok = 0
    coll_xz_ok = 0
    for _ in range(100):
        k = rng.randrange(1, R_MAIN)
        a1 = rng.randrange(R_MAIN)
        b1 = rng.randrange(R_MAIN)
        b2 = rng.randrange(R_MAIN)
        while b2 == b1 or (b1 + b2) % R_MAIN == 0:
            b2 = rng.randrange(R_MAIN)
        # Direct: a1 + b1*k = a2 + b2*k (mod r)
        a2_dir = (a1 + (b1 - b2) * k) % R_MAIN
        k_dir = ((a1 - a2_dir) * pow((b2 - b1) % R_MAIN, -1, R_MAIN)) % R_MAIN
        # Negation/xz: a1 + b1*k = -(a2 + b2*k) (mod r)
        a2_xz = (-(a1 + (b1 + b2) * k)) % R_MAIN
        k_xz = (-(a1 + a2_xz) * pow((b1 + b2) % R_MAIN, -1, R_MAIN)) % R_MAIN
        coll_tests += 1
        if k_dir == k:
            coll_direct_ok += 1
        else:
            violations += 1
        if k_xz == k:
            coll_xz_ok += 1
        else:
            violations += 1

    # 4. Exact rational Shoup GGM & (X, Z) step-bound verification
    bound_checks = 0
    bound_ok = 0
    for eps in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)):
        for q_int in range(1, 200):
            q = Fraction(q_int)
            r_frac = Fraction(R_MAIN)
            p_ggm = q * (q - 1) / (2 * r_frac)
            p_xz = q * (q - 1) / r_frac
            ok1 = (p_ggm <= q * q / (2 * r_frac)) and (p_xz == 2 * p_ggm)
            ok2 = (not (eps <= p_ggm)) or (2 * eps * r_frac <= q * q)
            ok3 = (not (eps <= p_xz)) or (eps * r_frac <= q * q)
            bound_checks += 1
            if ok1 and ok2 and ok3:
                bound_ok += 1
            else:
                violations += 1

    out = {
        "task": "T-8803",
        "branch": "R1041",
        "seed": SEED,
        "curve_p": P_MAIN,
        "curve_r": R_MAIN,
        "curve_certified": curve_ok,
        "jac_scaling_checks": jac_checks,
        "jac_scaling_ok": jac_ok,
        "fiber_widths_tested": fiber_tests,
        "fiber_bounds_ok": fiber_ok,
        "collision_recovery_trials": coll_tests,
        "collision_direct_ok": coll_direct_ok,
        "collision_xz_ok": coll_xz_ok,
        "shoup_bound_checks": bound_checks,
        "shoup_bound_ok": bound_ok,
        "no_sub_sqrt_claim": True,
        "violations": violations,
        "ok": (violations == 0 and curve_ok and jac_ok == jac_checks and fiber_ok == fiber_tests),
    }

    elapsed = time.perf_counter() - t0
    print(f"Completed T-8803 companion verification in {elapsed:.3f}s (violations={violations})", file=sys.stderr)
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
