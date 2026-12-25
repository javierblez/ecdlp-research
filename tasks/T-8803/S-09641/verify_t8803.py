#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8803 (ECDLP.R1041):
Companion finite verification for T-0001/R1041/Barrier.lean:
  1. Verifies Jacobian (X, Z) scaling invariance x = X / Z^2 mod p across
     300 random (X, Z, lam) triples over p in {1009, 2029, 4099}.
  2. Verifies exact fiber partition sum |L^{-1}(y)| = r, pigeonhole
     non-injectivity, and max fiber size >= 2^w whenever 2^(d+w) <= r across
     bit-widths d in {1..8} on certified prime-order curve E/F_1009:
     y^2 = x^3 + 2x + 25 (prime order r = 991, unreduced [r]G = O & [r-1]G = -G).
  3. Verifies direct & negation/xz collision linear recovery in ZMod r across
     100 seeded trials each.
  4. Directly computes the exact uniform-secret collision sets
     directSolvingSecrets(L_d, a, b) and xzSolvingSecrets(L_d, a, b) over
     all r = 991 secrets k in ZMod 991 for a q = 20 schedule (a, b) across
     all d in {1..8} (using negation-invariant d-bit x-coordinate leakage),
     confirming exact d-invariance of both sets and Shoup union bounds
     <= q*(q-1)/(2*r) and <= q*(q-1)/r.

Emits flat, timing-free ECDLP_RESULT_JSON to stdout; diagnostics to stderr.
"""
from fractions import Fraction
import json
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

    # 2. Certify E/F_1009: y^2 = x^3 + 2x + 25 (prime order r = 991)
    p_ok = is_prime(P_MAIN)
    r_exact = count_curve_order(A_MAIN, B_MAIN, P_MAIN)
    r_ok = is_prime(r_exact) and (r_exact == R_MAIN)
    G = None
    for x in range(P_MAIN):
        rhs = (x * x * x + A_MAIN * x + B_MAIN) % P_MAIN
        if rhs != 0 and pow(rhs, (P_MAIN - 1) // 2, P_MAIN) == 1:
            for cand in range(1, P_MAIN):
                if cand * cand % P_MAIN == rhs:
                    G = (x, cand)
                    break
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

    # Check negation-invariance of x-coordinate leakage L_d([i]G) = x([i]G) & ((1<<d)-1)
    # and fiber partition / large-fiber lower bound for d = 1..8
    x_coords = [0 if pt is None else pt[0] for pt in pts]
    neg_invar_ok = all(x_coords[(-i) % R_MAIN] == x_coords[i] for i in range(R_MAIN))
    if not neg_invar_ok:
        violations += 1

    fiber_tests = 0
    fiber_ok = 0
    for d in range(1, 9):
        mask = (1 << d) - 1
        w = (R_MAIN.bit_length() - 1) - d  # largest w with 2^(d+w) <= 991
        assert (1 << (d + w)) <= R_MAIN
        counts = [0] * (1 << d)
        for i in range(R_MAIN):
            counts[x_coords[i] & mask] += 1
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
        a2_dir = (a1 + (b1 - b2) * k) % R_MAIN
        k_dir = ((a1 - a2_dir) * pow((b2 - b1) % R_MAIN, -1, R_MAIN)) % R_MAIN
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

    # 4. Exact solving-secret Finset verification over all k in ZMod 991 for q = 20
    # across all d in {1..8}: verifies exact d-invariance AND Shoup union bounds!
    q_sched = 20
    a_sched = [rng.randrange(R_MAIN) for _ in range(q_sched)]
    b_sched = [rng.randrange(R_MAIN) for _ in range(q_sched)]
    dir_sets = []
    xz_sets = []
    for d in range(1, 9):
        mask = (1 << d) - 1
        dir_k = set()
        xz_k = set()
        for k in range(R_MAIN):
            ws = [(a_sched[i] + b_sched[i] * k) % R_MAIN for i in range(q_sched)]
            ls = [x_coords[w] & mask for w in ws]
            hit_dir = False
            hit_xz = False
            for i in range(q_sched):
                for j in range(i + 1, q_sched):
                    if ls[i] == ls[j]:
                        if ws[i] == ws[j] and b_sched[i] != b_sched[j]:
                            hit_dir = True
                            hit_xz = True
                        elif (ws[i] + ws[j]) % R_MAIN == 0 and (b_sched[i] + b_sched[j]) % R_MAIN != 0:
                            hit_xz = True
            if hit_dir:
                dir_k.add(k)
            if hit_xz:
                xz_k.add(k)
        dir_sets.append(dir_k)
        xz_sets.append(xz_k)

    dir_invar_ok = all(s == dir_sets[0] for s in dir_sets)
    xz_invar_ok = all(s == xz_sets[0] for s in xz_sets)
    dir_card = len(dir_sets[0])
    xz_card = len(xz_sets[0])
    max_dir_pairs = q_sched * (q_sched - 1) // 2
    max_xz_pairs = q_sched * (q_sched - 1)
    shoup_dir_ok = (dir_card <= max_dir_pairs) and (Fraction(dir_card, R_MAIN) <= Fraction(q_sched * q_sched, 2 * R_MAIN))
    shoup_xz_ok = (xz_card <= max_xz_pairs) and (Fraction(xz_card, R_MAIN) <= Fraction(q_sched * q_sched, R_MAIN))
    if not (dir_invar_ok and xz_invar_ok and shoup_dir_ok and shoup_xz_ok):
        violations += 1

    out = {
        "task": "T-8803",
        "branch": "R1041",
        "seed": SEED,
        "curve_p": P_MAIN,
        "curve_a": A_MAIN,
        "curve_b": B_MAIN,
        "curve_r": R_MAIN,
        "curve_certified": curve_ok,
        "neg_invar_ok": neg_invar_ok,
        "jac_scaling_checks": jac_checks,
        "jac_scaling_ok": jac_ok,
        "fiber_widths_tested": fiber_tests,
        "fiber_bounds_ok": fiber_ok,
        "collision_recovery_trials": coll_tests,
        "collision_direct_ok": coll_direct_ok,
        "collision_xz_ok": coll_xz_ok,
        "schedule_q": q_sched,
        "direct_solving_secrets_card": dir_card,
        "xz_solving_secrets_card": xz_card,
        "direct_max_pairs_bound": max_dir_pairs,
        "xz_max_pairs_bound": max_xz_pairs,
        "direct_d_invariance_ok": dir_invar_ok,
        "xz_d_invariance_ok": xz_invar_ok,
        "shoup_direct_bound_ok": shoup_dir_ok,
        "shoup_xz_bound_ok": shoup_xz_ok,
        "no_sub_sqrt_claim": True,
        "violations": violations,
        "ok": (violations == 0 and curve_ok and jac_ok == jac_checks and fiber_ok == fiber_tests
               and dir_invar_ok and xz_invar_ok and shoup_dir_ok and shoup_xz_ok),
    }

    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8803 companion verification in {elapsed:.3f}s | "
        f"direct_secrets={dir_card}<={max_dir_pairs} (d-invar={dir_invar_ok}) | "
        f"xz_secrets={xz_card}<={max_xz_pairs} (d-invar={xz_invar_ok}) | violations={violations}",
        file=sys.stderr,
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
