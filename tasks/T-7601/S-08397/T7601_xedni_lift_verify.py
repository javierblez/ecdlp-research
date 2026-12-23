#!/usr/bin/env python3
"""Pure-stdlib exact-Fraction verifier for T-7601 (Xedni rational-lift obstruction).

On 3 inline prime-order curves E/F_p (bit-lengths 12, 16, 20), runs 20
deterministic trials per curve (60 total) with zero post-selection on Q-relations:
  1. Deterministically samples 4 distinct non-O points P1, P2, P3, P4 in E(F_p)
     with an explicit mod-r linear relation P4 = [k1]P1 + [k2]P2 + [k3]P3 and
     invertible mod-p 4x4 interpolation matrix.
  2. Lifts coordinates to Z in (-p/2, p/2] and solves the exact 4x4 Q-linear
     system (using fractions.Fraction) for the unique curve
     E~/Q: y^2 + a3*y = x^3 + a2*x^2 + a4*x + a6 (a1 = 0) through the 4 lifts.
  3. Verifies exact membership of all 4 lifted points on E~(Q), non-singularity
     Delta(E~) != 0, p-integrality of (a2, a3, a4, a6), and exact reduction
     (a2, a3, a4, a6) == (0, 0, a, b) mod p.
  4. Tests ALL 5^4 - 1 = 624 non-zero combinations sum c_i P_i~ (|c_i| <= 2)
     AND all 7^4 - 1 = 2400 non-zero combinations (|c_i| <= 3) via exact
     Fraction group arithmetic on E~(Q) (exact meet-in-the-middle).
  5. Measures naive logarithmic heights h(x(P1~)), h(E~), first-doubling
     height explosion h(x([2]P1~)) / h(x(P1~)), and second-doubling
     canonical-height scaling h(x([4]P1~)) / h(x([2]P1~)) ~ 4.
"""
from __future__ import annotations

import hashlib
import json
import math
import time
from collections import defaultdict
from fractions import Fraction as F

# (bit_length, p, a, b, prime_order_r, generator_G)
CURVES = [
    (12, 2777, 1, 1, 2851, (2, 1034)),
    (16, 43801, 1, 3, 44021, (1, 18268)),
    (20, 699059, 2, 1, 699527, (1, 2)),
]
TRIALS_PER_CURVE = 20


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


def ec_add_fp(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_fp(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add_fp(R, Q, a, p)
        Q = ec_add_fp(Q, Q, a, p)
        k >>= 1
    return R


def center_lift(v: int, p: int) -> int:
    v %= p
    if v > p // 2:
        return v - p
    return v


def det4_mod(M, p: int) -> int:
    A = [[x % p for x in row] for row in M]
    det = 1
    for c in range(4):
        piv = None
        for r in range(c, 4):
            if A[r][c] % p != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = (-det) % p
        val = A[c][c] % p
        det = (det * val) % p
        inv_v = pow(val, -1, p)
        for r in range(c + 1, 4):
            if A[r][c] % p != 0:
                fac = (A[r][c] * inv_v) % p
                for j in range(c, 4):
                    A[r][j] = (A[r][j] - fac * A[c][j]) % p
    return det % p


def solve_4x4_q(M, rhs):
    """Exact Gaussian elimination over Q using fractions.Fraction."""
    A = [[F(x) for x in row] + [F(rhs[i])] for i, row in enumerate(M)]
    for c in range(4):
        piv = None
        for r in range(c, 4):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(4):
            if r != c and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [x - fac * y for x, y in zip(A[r], A[c])]
    return [A[i][4] for i in range(4)]


def weierstrass_discriminant_a1_zero(a2: F, a3: F, a4: F, a6: F) -> F:
    b2 = 4 * a2
    b4 = 2 * a4
    b6 = a3 * a3 + 4 * a6
    b8 = a2 * a3 * a3 + 4 * a2 * a6 - a4 * a4
    return -b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6


def on_curve_q(P, a2: F, a3: F, a4: F, a6: F) -> bool:
    if P is None:
        return True
    x, y = P
    return y * y + a3 * y == x * x * x + a2 * x * x + a4 * x + a6


def q_neg(P, a3: F):
    if P is None:
        return None
    return (P[0], -P[1] - a3)


def q_add(P, Q, a2: F, a3: F, a4: F):
    """Exact Weierstrass group addition on y^2 + a3*y = x^3 + a2*x^2 + a4*x + a6."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 + a3 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4) / (2 * y1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - a2 - x1 - x2
    y3 = lam * (x1 - x3) - y1 - a3
    return (x3, y3)


def naive_height(q: F) -> float:
    return math.log(max(abs(q.numerator), abs(q.denominator)))


def reduce_frac_mod(q: F, p: int):
    if q.denominator % p == 0:
        return None
    return (q.numerator * pow(q.denominator, -1, p)) % p


def check_small_relations_q(lifts, a2: F, a3: F, a4: F, a6: F, bound: int) -> bool:
    """Exact check for any non-zero sum_{i=1}^4 c_i P_i = O with |c_i| <= bound.

    Uses exact meet-in-the-middle on normalized Fraction point coordinates:
      c1*P1 + c2*P2 == -(c3*P3 + c4*P4).
    """
    mults = []
    for x, y in lifts:
        P1 = (F(x), F(y))
        m = {0: None, 1: P1, -1: q_neg(P1, a3)}
        for k in range(2, bound + 1):
            Pk = q_add(m[k - 1], P1, a2, a3, a4)
            assert on_curve_q(Pk, a2, a3, a4, a6)
            m[k] = Pk
            m[-k] = q_neg(Pk, a3)
        mults.append(m)

    cs = list(range(-bound, bound + 1))
    left_table = defaultdict(list)
    for c1 in cs:
        P1c = mults[0][c1]
        for c2 in cs:
            S12 = q_add(P1c, mults[1][c2], a2, a3, a4)
            left_table[S12].append((c1, c2))

    for c3 in cs:
        P3c = mults[2][c3]
        for c4 in cs:
            S34 = q_add(P3c, mults[3][c4], a2, a3, a4)
            target = q_neg(S34, a3)
            matches = left_table.get(target)
            if matches:
                for c1, c2 in matches:
                    if c1 != 0 or c2 != 0 or c3 != 0 or c4 != 0:
                        return True
    return False


def deterministic_scalar(tag: str, ctr: int, r: int) -> int:
    digest = hashlib.sha256(f"{tag}:{ctr}".encode()).digest()
    return (int.from_bytes(digest, "big") % (r - 1)) + 1


def main() -> None:
    t0 = time.time()
    total_trials = 0
    total_lifts_ok = 0
    total_reductions_ok = 0
    total_nonsingular = 0
    total_modr_dep_ok = 0
    relations_bound2 = 0
    relations_bound3 = 0

    first_ratios = []
    second_ratios = []
    p1_height_over_logp = []
    curve_height_over_logp = []
    per_curve_summary = {}

    for ci, (bits, p, a, b, r, G) in enumerate(CURVES):
        # Certify inline prime-order curve parameters.
        assert p.bit_length() == bits
        assert is_prime(p) and is_prime(r) and p != r
        assert (4 * a ** 3 + 27 * b ** 2) % p != 0
        assert (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p == 0
        assert ec_mul_fp(r, G, a, p) is None
        assert 2 * r > p + 1 + 2 * math.isqrt(p) + 2

        logp = math.log(p)
        c_first = []
        c_second = []
        c_h1_logp = []
        c_he_logp = []
        ctr = 0
        done = 0

        while done < TRIALS_PER_CURVE:
            ctr += 1
            tag = f"T7601-XEDNI-C{ci}-P{p}"
            s1 = deterministic_scalar(tag + "-s1", ctr, r)
            s2 = deterministic_scalar(tag + "-s2", ctr, r)
            s3 = deterministic_scalar(tag + "-s3", ctr, r)
            k1 = deterministic_scalar(tag + "-k1", ctr, r)
            k2 = deterministic_scalar(tag + "-k2", ctr, r)
            k3 = deterministic_scalar(tag + "-k3", ctr, r)

            P1 = ec_mul_fp(s1, G, a, p)
            P2 = ec_mul_fp(s2, G, a, p)
            P3 = ec_mul_fp(s3, G, a, p)
            P4 = ec_add_fp(
                ec_add_fp(ec_mul_fp(k1, P1, a, p), ec_mul_fp(k2, P2, a, p), a, p),
                ec_mul_fp(k3, P3, a, p),
                a,
                p,
            )
            pts_fp = [P1, P2, P3, P4]
            if any(pt is None for pt in pts_fp):
                continue
            if len(set(pts_fp)) < 4:
                continue

            lifts = [(center_lift(x, p), center_lift(y, p)) for x, y in pts_fp]
            # Require |x(P1~)| >= 2 so h(x(P1~)) = log|x(P1~)| > 0.
            if abs(lifts[0][0]) < 2:
                continue

            # 4x4 system for a1=0: x^2*a2 - y*a3 + x*a4 + a6 = y^2 - x^3.
            M_int = [[x * x, -y, x, 1] for x, y in lifts]
            # Require invertibility mod p (guarantees invertibility over Q and good reduction mod p).
            if det4_mod(M_int, p) == 0:
                continue

            # Confirmed non-singular trial (NO filtering on Q-relations!).
            done += 1
            total_trials += 1

            # Verify mod-r linear dependency explicitly.
            s4_expected = (k1 * s1 + k2 * s2 + k3 * s3) % r
            assert ec_mul_fp(s4_expected, G, a, p) == P4
            total_modr_dep_ok += 1

            # Solve exact 4x4 rational system over Q.
            rhs_int = [y * y - x * x * x for x, y in lifts]
            sol = solve_4x4_q(M_int, rhs_int)
            assert sol is not None
            a2, a3, a4, a6 = sol

            # Verify all 4 lifted points lie exactly on E~(Q) and Delta(E~) != 0.
            for lx, ly in lifts:
                assert -p // 2 <= lx <= p // 2 and -p // 2 <= ly <= p // 2
                assert on_curve_q((F(lx), F(ly)), a2, a3, a4, a6)
            assert weierstrass_discriminant_a1_zero(a2, a3, a4, a6) != 0
            total_lifts_ok += 1
            total_nonsingular += 1

            # Verify p-integrality and exact mod-p reduction to E/F_p.
            r_a2 = reduce_frac_mod(a2, p)
            r_a3 = reduce_frac_mod(a3, p)
            r_a4 = reduce_frac_mod(a4, p)
            r_a6 = reduce_frac_mod(a6, p)
            assert (r_a2, r_a3, r_a4, r_a6) == (0, 0, a % p, b % p)
            for (lx, ly), (fx, fy) in zip(lifts, pts_fp):
                assert (lx % p, ly % p) == (fx, fy)
            total_reductions_ok += 1

            # Check ALL non-zero small-coefficient Q-relations (|c_i|<=2 and |c_i|<=3).
            if done == 1:
                # Independent sanity check on trial 1 of each curve:
                # (a) verify Weierstrass associativity (P1+P2)+P3 == P1+(P2+P3) over Q;
                # (b) cross-check MITM against full 624-tuple brute-force scan for |c_i|<=2.
                q_pts = [(F(lx), F(ly)) for lx, ly in lifts]
                lhs_assoc = q_add(q_add(q_pts[0], q_pts[1], a2, a3, a4), q_pts[2], a2, a3, a4)
                rhs_assoc = q_add(q_pts[0], q_add(q_pts[1], q_pts[2], a2, a3, a4), a2, a3, a4)
                assert lhs_assoc == rhs_assoc and on_curve_q(lhs_assoc, a2, a3, a4, a6)
                bf_mults = [
                    {
                        0: None,
                        1: P,
                        -1: q_neg(P, a3),
                        2: q_add(P, P, a2, a3, a4),
                        -2: q_neg(q_add(P, P, a2, a3, a4), a3),
                    }
                    for P in q_pts
                ]
                bf_found = False
                for c1 in (-2, -1, 0, 1, 2):
                    for c2 in (-2, -1, 0, 1, 2):
                        s12 = q_add(bf_mults[0][c1], bf_mults[1][c2], a2, a3, a4)
                        for c3 in (-2, -1, 0, 1, 2):
                            s123 = q_add(s12, bf_mults[2][c3], a2, a3, a4)
                            for c4 in (-2, -1, 0, 1, 2):
                                if c1 == c2 == c3 == c4 == 0:
                                    continue
                                if q_add(s123, bf_mults[3][c4], a2, a3, a4) is None:
                                    bf_found = True
                assert bf_found == check_small_relations_q(lifts, a2, a3, a4, a6, bound=2)

            if check_small_relations_q(lifts, a2, a3, a4, a6, bound=2):
                relations_bound2 += 1
            if check_small_relations_q(lifts, a2, a3, a4, a6, bound=3):
                relations_bound3 += 1

            # Measure logarithmic height explosion: P1~ -> [2]P1~ -> [4]P1~.
            P1q = (F(lifts[0][0]), F(lifts[0][1]))
            P2q = q_add(P1q, P1q, a2, a3, a4)
            assert P2q is not None and on_curve_q(P2q, a2, a3, a4, a6)
            P4q = q_add(P2q, P2q, a2, a3, a4)
            assert P4q is not None and on_curve_q(P4q, a2, a3, a4, a6)

            h1 = naive_height(P1q[0])
            h2 = naive_height(P2q[0])
            h4 = naive_height(P4q[0])
            hE = max(naive_height(a2), naive_height(a3), naive_height(a4), naive_height(a6))

            r1 = h2 / h1
            r2 = h4 / h2
            first_ratios.append(r1)
            second_ratios.append(r2)
            p1_height_over_logp.append(h1 / logp)
            curve_height_over_logp.append(hE / logp)

            c_first.append(r1)
            c_second.append(r2)
            c_h1_logp.append(h1 / logp)
            c_he_logp.append(hE / logp)

        per_curve_summary[bits] = {
            "p": p,
            "r": r,
            "mean_first_doubling_ratio": round(sum(c_first) / len(c_first), 4),
            "mean_second_doubling_ratio": round(sum(c_second) / len(c_second), 4),
            "mean_hP1_over_logp": round(sum(c_h1_logp) / len(c_h1_logp), 4),
            "mean_hE_over_logp": round(sum(c_he_logp) / len(c_he_logp), 4),
        }

    elapsed = time.time() - t0
    assert elapsed < 45.0
    assert total_trials == 60
    assert total_lifts_ok == 60
    assert total_reductions_ok == 60
    assert total_nonsingular == 60
    assert total_modr_dep_ok == 60

    out = {
        "ok": (
            total_trials == 60
            and total_lifts_ok == 60
            and total_reductions_ok == 60
            and relations_bound2 == 0
            and relations_bound3 == 0
        ),
        "curves": len(CURVES),
        "trials": total_trials,
        "exact_rational_lifts": total_lifts_ok,
        "nonsingular_lifts": total_nonsingular,
        "reductions_verified": total_reductions_ok,
        "mod_r_dependencies_verified": total_modr_dep_ok,
        "relations_bound2_624_combos": relations_bound2,
        "relations_bound3_2400_combos": relations_bound3,
        "no_post_selection_filter": True,
        "mean_first_doubling_height_ratio": round(sum(first_ratios) / len(first_ratios), 4),
        "min_first_doubling_height_ratio": round(min(first_ratios), 4),
        "max_first_doubling_height_ratio": round(max(first_ratios), 4),
        "mean_second_doubling_height_ratio": round(sum(second_ratios) / len(second_ratios), 4),
        "min_second_doubling_height_ratio": round(min(second_ratios), 4),
        "max_second_doubling_height_ratio": round(max(second_ratios), 4),
        "mean_hP1_over_logp": round(sum(p1_height_over_logp) / len(p1_height_over_logp), 4),
        "mean_hE_over_logp": round(sum(curve_height_over_logp) / len(curve_height_over_logp), 4),
        "p12": per_curve_summary[12]["p"],
        "r12": per_curve_summary[12]["r"],
        "c12_first_ratio": per_curve_summary[12]["mean_first_doubling_ratio"],
        "c12_second_ratio": per_curve_summary[12]["mean_second_doubling_ratio"],
        "p16": per_curve_summary[16]["p"],
        "r16": per_curve_summary[16]["r"],
        "c16_first_ratio": per_curve_summary[16]["mean_first_doubling_ratio"],
        "c16_second_ratio": per_curve_summary[16]["mean_second_doubling_ratio"],
        "p20": per_curve_summary[20]["p"],
        "r20": per_curve_summary[20]["r"],
        "c20_first_ratio": per_curve_summary[20]["mean_first_doubling_ratio"],
        "c20_second_ratio": per_curve_summary[20]["mean_second_doubling_ratio"],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
