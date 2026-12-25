#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9239:
Invalid-curve attack on an unvalidated short-Weierstrass scalar-multiplication oracle
over p = 4294967291 (2^32 - 5), a = -3.

Verifies:
  1. Exact primality of p = 4294967291 (p = 3 mod 4), and certifies a target curve
     E_{b_real} : y^2 = x^3 - 3*x + b_real (b_real = 5) with a verified base point G_real.
  2. Discovers from scratch (via Shanks-Mestre BSGS point counting in the Hasse interval)
     invalid curves b_i' in [1, 500] (b_i' != b_real) and points P_i in E_{b_i'}(F_p) of
     pairwise-distinct prime orders q_i <= 2000 with prod(q_i) > p, certifying for every P_i:
       - P_i lies on E_{b_i'} and NOT on E_{b_real};
       - q_i is prime, q_i <= 2000, pairwise distinct;
       - exact unreduced [q_i]P_i = O and P_i != O (NO k %= q_i reduction).
  3. Runs the unvalidated short-Weierstrass oracle (depends only on a = -3, ignores b_real)
     against 25 deterministic 32-bit secret keys d_j in [1, p - 1] (SEED = 9239):
       - Solves d_j mod q_i via exact from-scratch BSGS per subgroup (counting every single
         baby-step + giant-step EC addition per key, with no cross-key baby-table amortization);
       - Also tracks giant-only ops when baby tables for the fixed attack points P_i are reused;
       - Reconstructs d_j' via exact CRT and verifies d_j' == d_j and [d_j']G_real == [d_j]G_real
         on 25/25 keys;
       - Verifies strict < 500 BSGS group ops/key and emits SUPPORTED/REFUTED verdict.
"""

import json
import math
import random
import sys
import time


SEED = 9239
P = 4294967291  # 2^32 - 5 (prime, 3 mod 4)
A = P - 3
B_REAL = 5
MAX_B_INVALID = 500
MAX_Q = 2000
N_KEYS = 25
OPS_THRESHOLD = 500


def is_prime(n: int) -> bool:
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


def sqrt_p3mod4(val: int, p: int):
    val %= p
    if val == 0:
        return 0
    if pow(val, (p - 1) // 2, p) != 1:
        return None
    r = pow(val, (p + 1) // 4, p)
    return r if (r * r) % p == val else None


def ec_on_curve(Pt, a: int, b: int, p: int) -> bool:
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def ec_neg(Pt, p: int):
    if Pt is None:
        return None
    return (Pt[0], (-Pt[1]) % p)


def ec_add_no_b(P1, P2, a: int, p: int):
    """Short-Weierstrass affine addition (depends ONLY on a and p; never references b)."""
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced_no_b(k: int, Pt, a: int, p: int):
    """Unvalidated short-Weierstrass scalar multiplication oracle (never checks b or reduces k)."""
    if k < 0:
        return ec_mul_unreduced_no_b(-k, ec_neg(Pt, p), a, p)
    R = None
    Q = Pt
    n = k
    while n > 0:
        if n & 1:
            R = ec_add_no_b(R, Q, a, p)
        n >>= 1
        if n > 0:
            Q = ec_add_no_b(Q, Q, a, p)
    return R


def find_curve_point(b: int, a: int, p: int, start_x: int = 1):
    for x in range(start_x, start_x + 2000):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = sqrt_p3mod4(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    return None


def shanks_mestre_point_order_multiple(Pt, a: int, p: int):
    """
    Find a multiple M of ord(Pt) in the Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)]
    using centered BSGS with negation-map symmetry (<= 370 baby + 370 giant steps).
    """
    bound = 2 * math.isqrt(p) + 2
    step_m = math.isqrt(bound // 2) + 1  # ~257
    # Baby steps j in [0, step_m]: map x-coord -> (j, y)
    baby = {}
    cur = None
    for j in range(step_m + 1):
        key = None if cur is None else cur[0]
        if key not in baby:
            baby[key] = (j, None if cur is None else cur[1])
        if j < step_m:
            cur = ec_add_no_b(cur, Pt, a, p)
    W = 2 * step_m + 1
    step_pt = ec_mul_unreduced_no_b(W, Pt, a, p)
    center_pt = ec_mul_unreduced_no_b(p + 1, Pt, a, p)
    max_i = bound // W + 2

    # Check i = 0, +1, -1, +2, -2, ...
    pos_pt = center_pt
    neg_pt = center_pt
    neg_step = ec_neg(step_pt, p)
    for i in range(max_i + 1):
        for sign, gamma in ((1, pos_pt), (-1, neg_pt)) if i > 0 else ((1, center_pt),):
            key = None if gamma is None else gamma[0]
            if key in baby:
                j, y_tab = baby[key]
                for sgn_j in ((0,) if j == 0 else (1, -1)):
                    cand = p + 1 + sign * i * W + sgn_j * j
                    if cand > 0 and ec_mul_unreduced_no_b(cand, Pt, a, p) is None:
                        return cand
        pos_pt = ec_add_no_b(pos_pt, step_pt, a, p)
        neg_pt = ec_add_no_b(neg_pt, neg_step, a, p)
    return None


def exact_point_order(Pt, mult: int, a: int, p: int) -> int:
    """Reduce a known annihilating multiple to the exact order of Pt."""
    order = mult
    m = mult
    d = 2
    while d * d <= m:
        if m % d == 0:
            while m % d == 0:
                m //= d
            while order % d == 0 and ec_mul_unreduced_no_b(order // d, Pt, a, p) is None:
                order //= d
        d += 1 if d == 2 else 2
    if m > 1:
        while order % m == 0 and ec_mul_unreduced_no_b(order // m, Pt, a, p) is None:
            order //= m
    return order


def small_prime_factors(n: int, max_q: int):
    primes = []
    m = n
    d = 2
    while d <= max_q and d * d <= m:
        if m % d == 0:
            primes.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if 1 < m <= max_q:
        primes.append(m)
    return primes


def bsgs_prime_order_counted(P_i, Q_i, q_i: int, a: int, p: int):
    """
    Solve [rem]P_i == Q_i for rem in [0, q_i) via optimal plain BSGS (M = isqrt(q_i) + 1),
    explicitly counting every single EC addition (baby_ops, giant_ops).
    """
    m = math.isqrt(q_i) + 1
    baby_ops = 0
    giant_ops = 0
    table = {}
    cur = None
    for j in range(m):
        table[cur] = j
        if j + 1 < m:
            cur = ec_add_no_b(cur, P_i, a, p)
            baby_ops += 1
    step_pt = ec_add_no_b(cur, P_i, a, p)
    baby_ops += 1
    neg_step = ec_neg(step_pt, p)

    gamma = Q_i
    for i in range(m + 1):
        j = table.get(gamma)
        if j is not None:
            rem = i * m + j
            if rem < q_i:
                return rem, baby_ops, giant_ops
        gamma = ec_add_no_b(gamma, neg_step, a, p)
        giant_ops += 1
    raise RuntimeError(f"BSGS failed for q={q_i}")


def crt_combine(congruences):
    x = 0
    M = 1
    for rem, mod in congruences:
        assert math.gcd(M, mod) == 1
        inv = pow(M % mod, -1, mod)
        t = ((rem - x) % mod * inv) % mod
        x += M * t
        M *= mod
    return x, M


def main():
    t0 = time.perf_counter()
    violations = 0

    p_prime_ok = is_prime(P) and (P % 4 == 3)
    disc_real_ok = (4 * pow(A, 3, P) + 27 * B_REAL * B_REAL) % P != 0
    G_real = find_curve_point(B_REAL, A, P, start_x=1)
    real_curve_ok = G_real is not None and ec_on_curve(G_real, A, B_REAL, P)
    if not (p_prime_ok and disc_real_ok and real_curve_ok):
        violations += 1

    # 1. Discover invalid-curve points P_i on E_{b_i'} (b_i' in [1, 500], b_i' != B_REAL)
    #    with pairwise-distinct prime orders q_i <= 2000 and prod(q_i) > P.
    #    Prefer smallest primes q_i (3 <= q_i <= 2000) to minimize total BSGS cost.
    candidates_by_q = {}  # q -> (b_inv, P_i)
    prod_so_far = 1
    for b_inv in range(1, MAX_B_INVALID + 1):
        if b_inv == B_REAL:
            continue
        if (4 * pow(A, 3, P) + 27 * b_inv * b_inv) % P == 0:
            continue
        R = find_curve_point(b_inv, A, P, start_x=1)
        if R is None:
            continue
        mult = shanks_mestre_point_order_multiple(R, A, P)
        if mult is None:
            continue
        ord_R = exact_point_order(R, mult, A, P)
        for q in small_prime_factors(ord_R, MAX_Q):
            if q < 3 or q in candidates_by_q:
                continue
            P_i = ec_mul_unreduced_no_b(ord_R // q, R, A, P)
            if P_i is None:
                continue
            # Strictly certify invalid-curve membership and exact prime order q
            if (
                ec_on_curve(P_i, A, b_inv, P)
                and not ec_on_curve(P_i, A, B_REAL, P)
                and ec_mul_unreduced_no_b(q, P_i, A, P) is None
                and ec_mul_unreduced_no_b(q - 1, P_i, A, P) == ec_neg(P_i, P)
            ):
                candidates_by_q[q] = (b_inv, P_i)
        # Check if smallest collected primes already have product > P and low BSGS cost
        sorted_qs = sorted(candidates_by_q.keys())
        test_prod = 1
        test_qs = []
        for q in sorted_qs:
            test_prod *= q
            test_qs.append(q)
            if test_prod > P:
                break
        if test_prod > P and sum(2 * (math.isqrt(q) + 1) for q in test_qs) < 300:
            break

    # Select minimal subset of smallest distinct primes with product > P
    attack_points = []  # list of (q_i, b_inv, P_i)
    modulus_prod = 1
    for q in sorted(candidates_by_q.keys()):
        b_inv, P_i = candidates_by_q[q]
        attack_points.append((q, b_inv, P_i))
        modulus_prod *= q
        if modulus_prod > P:
            break

    primes_ok = (
        modulus_prod > P
        and len({q for q, _, _ in attack_points}) == len(attack_points)
        and all(is_prime(q) and q <= MAX_Q and 1 <= b_inv <= MAX_B_INVALID for q, b_inv, _ in attack_points)
    )
    if not primes_ok:
        violations += 1

    # 2. Attack 25 deterministic 32-bit private keys d_j in [1, P - 1]
    rng = random.Random(SEED)
    secrets = []
    seen = set()
    while len(secrets) < N_KEYS:
        d = rng.randrange(1, P)
        if d not in seen:
            seen.add(d)
            secrets.append(d)

    recovered_exact_ok = 0
    real_curve_pubkey_ok = 0
    total_bsgs_ops_list = []
    giant_only_ops_list = []

    for d_true in secrets:
        Q_real = ec_mul_unreduced_no_b(d_true, G_real, A, P)
        congruences = []
        key_total_ops = 0
        key_giant_ops = 0
        for q_i, b_inv, P_i in attack_points:
            # Unvalidated oracle computes [d_true]P_i without checking b_real
            Q_i = ec_mul_unreduced_no_b(d_true, P_i, A, P)
            rem, b_ops, g_ops = bsgs_prime_order_counted(P_i, Q_i, q_i, A, P)
            key_total_ops += b_ops + g_ops
            key_giant_ops += g_ops
            congruences.append((rem, q_i))
        d_rec, M_crt = crt_combine(congruences)
        total_bsgs_ops_list.append(key_total_ops)
        giant_only_ops_list.append(key_giant_ops)

        if M_crt == modulus_prod and d_rec == d_true:
            recovered_exact_ok += 1
        else:
            violations += 1
        if ec_mul_unreduced_no_b(d_rec, G_real, A, P) == Q_real:
            real_curve_pubkey_ok += 1
        else:
            violations += 1

    mean_total_ops = sum(total_bsgs_ops_list) / float(N_KEYS)
    max_total_ops = max(total_bsgs_ops_list)
    min_total_ops = min(total_bsgs_ops_list)
    mean_giant_ops = sum(giant_only_ops_list) / float(N_KEYS)
    max_giant_ops = max(giant_only_ops_list)

    under_500_ok = (mean_total_ops < OPS_THRESHOLD) and (max_total_ops < OPS_THRESHOLD)
    supported = (
        primes_ok
        and recovered_exact_ok == N_KEYS
        and real_curve_pubkey_ok == N_KEYS
        and under_500_ok
    )
    verdict = "SUPPORTED" if supported else "REFUTED"

    all_ok = (
        violations == 0
        and p_prime_ok
        and disc_real_ok
        and real_curve_ok
        and supported
    )
    assert all_ok

    out = {
        "task_id": "T-9239",
        "seed": SEED,
        "p": P,
        "a": -3,
        "b_real": B_REAL,
        "p_prime_ok": p_prime_ok,
        "num_invalid_curve_points": len(attack_points),
        "primes_used": ",".join(str(q) for q, _, _ in attack_points),
        "invalid_b_values": ",".join(str(b_i) for _, b_i, _ in attack_points),
        "max_prime_q": max(q for q, _, _ in attack_points),
        "crt_modulus_prod": modulus_prod,
        "crt_modulus_gt_p_ok": modulus_prod > P,
        "all_points_certified_ok": primes_ok,
        "keys_attacked": N_KEYS,
        "exact_keys_recovered": recovered_exact_ok,
        "real_curve_pubkey_verified": real_curve_pubkey_ok,
        "min_bsgs_ops_per_key": min_total_ops,
        "mean_bsgs_ops_per_key": round(mean_total_ops, 4),
        "max_bsgs_ops_per_key": max_total_ops,
        "mean_giant_only_ops_per_key": round(mean_giant_ops, 4),
        "max_giant_only_ops_per_key": max_giant_ops,
        "ops_threshold": OPS_THRESHOLD,
        "strictly_under_500_ops_ok": under_500_ok,
        "verdict": verdict,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9239.py] p={P}, a=-3: {len(attack_points)} invalid-curve pts "
        f"(qs={out['primes_used']}, prod={modulus_prod} > p), "
        f"recovered={recovered_exact_ok}/{N_KEYS}, "
        f"mean_bsgs_ops={mean_total_ops:.2f} (max={max_total_ops} < 500; giant_only mean={mean_giant_ops:.2f}), "
        f"verdict={verdict}, violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
