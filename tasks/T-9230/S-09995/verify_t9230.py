#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9230 (ECDLP.R399.H2):
fast Jacobi intersection doubling and 2-/4-torsion collapse on J_5/F_1000003.

Curve J_a: s^2 + c^2 = 1, a s^2 + d^2 = 1 with a = 5, p = 1000003 (3 mod 4).
Unified doubling:
  S = 2 s c d, C = c^2 - s^2 d^2, E = d^2 - a s^2 c^2, D = 1 - a s^4.
Fast doubling:
  (2 s c d, 2 c^2 - D, 2 d^2 - D).

Checks:
  - 50 seeded generic affine points: exact equality of unified raw/affine
    doubling with fast doubling, and the doubled points remain on J_5;
  - exact point count #J_5(F_p) = 999396 via character summation;
  - rational 2-torsion: four points (0,+-1,+-1), all nonzero ones double
    to the identity (0,1,1) and have exact order 2;
  - F_p rational 4-torsion absence: d^2 = 1 - a = -4 is nonsquare;
  - F_{p^2} = F_p[i]/(i^2+1) 4-torsion: d = 2i satisfies d^2 = -4 = 1-a,
    P=(1,0,2i) lies on J_5, doubles to (0,-d^2,d^2) = (0,4,-4) with
    denominator d^2 = -4, normalized double (0,-1,1), and [4]P=(0,1,1).

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9230
P_MOD = 1000003
A_CURVE = 5
N_POINTS = 50


def is_prime_trial(n):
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


def on_J(Pt, p, a):
    s, c, d = Pt
    return (s * s + c * c - 1) % p == 0 and (a * s * s + d * d - 1) % p == 0


def jac_add(P, Q, p, a):
    """Unified Jacobi intersection addition; returns None if D=0."""
    s1, c1, d1 = P
    s2, c2, d2 = Q
    S = (s1 * c2 * d2 + s2 * c1 * d1) % p
    C = (c1 * c2 - s1 * d1 * s2 * d2) % p
    E = (d1 * d2 - a * s1 * c1 * s2 * c2) % p
    D = (1 - a * (s1 * s1 % p) * (s2 * s2 % p)) % p
    if D == 0:
        return None
    invD = pow(D, -1, p)
    return (S * invD % p, C * invD % p, E * invD % p)


def fast_double_components(P, p, a):
    """Return (S, C, E, D) for fast doubling formulas."""
    s, c, d = P
    D = (1 - a * pow(s, 4, p)) % p
    S = (2 * s * c * d) % p
    C = (2 * c * c - D) % p
    E = (2 * d * d - D) % p
    return S, C, E, D


def unified_double_components(P, p, a):
    s, c, d = P
    S = (2 * s * c * d) % p
    C = (c * c - s * s * d * d) % p
    E = (d * d - a * s * s * c * c) % p
    D = (1 - a * pow(s, 4, p)) % p
    return S, C, E, D


# F_{p^2} = F_p[i]/(i^2+1), represented as pairs (re, im).
def f2_add(x, y, p):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)


def f2_neg(x, p):
    return ((-x[0]) % p, (-x[1]) % p)


def f2_mul(x, y, p):
    return ((x[0] * y[0] - x[1] * y[1]) % p,
            (x[0] * y[1] + x[1] * y[0]) % p)


def f2_inv(x, p):
    nrm = (x[0] * x[0] + x[1] * x[1]) % p
    iv = pow(nrm, -1, p)
    return (x[0] * iv % p, (-x[1]) * iv % p)


def f2_div(x, y, p):
    return f2_mul(x, f2_inv(y, p), p)


def on_J_f2(Pt, p, a):
    s, c, d = Pt
    one = (1 % p, 0)
    zero = (0, 0)
    return (f2_add(f2_mul(s, s, p), f2_mul(c, c, p), p) == one and
            f2_add(f2_mul((a % p, 0), f2_mul(s, s, p), p),
                   f2_mul(d, d, p), p) == one)


def jac_add_f2(P, Q, p, a):
    s1, c1, d1 = P
    s2, c2, d2 = Q
    S = f2_add(f2_mul(f2_mul(s1, c2, p), d2, p),
               f2_mul(f2_mul(s2, c1, p), d1, p), p)
    C = f2_add(f2_mul(c1, c2, p),
               f2_neg(f2_mul(f2_mul(f2_mul(s1, d1, p), s2, p), d2, p), p), p)
    ta = f2_mul((a % p, 0), f2_mul(f2_mul(s1, c1, p),
                                  f2_mul(s2, c2, p), p), p)
    E = f2_add(f2_mul(d1, d2, p), f2_neg(ta, p), p)
    s1sq = f2_mul(s1, s1, p)
    s2sq = f2_mul(s2, s2, p)
    D = f2_add((1 % p, 0), f2_neg(f2_mul((a % p, 0),
                                         f2_mul(s1sq, s2sq, p), p), p), p)
    if D == (0, 0):
        return None
    invD = f2_inv(D, p)
    return (f2_mul(S, invD, p), f2_mul(C, invD, p), f2_mul(E, invD, p))


def main():
    t0 = time.perf_counter()
    p = P_MOD
    a = A_CURVE
    violations = 0
    prime_ok = is_prime_trial(p)
    p_mod4 = p % 4
    if not (prime_ok and p_mod4 == 3):
        violations += 1

    # Quadratic-residue table for exact character/order computations.
    quad = [-1] * p
    quad[0] = 0
    for y in range(1, (p - 1) // 2 + 1):
        quad[(y * y) % p] = 1

    # Exact #J_a(F_p) = sum_s (#c sols) * (#d sols).
    def sol_count(t):
        t %= p
        if t == 0:
            return 1
        return 2 if quad[t] == 1 else 0

    order_J = 0
    for s in range(p):
        s2 = s * s % p
        order_J += sol_count(1 - s2) * sol_count(1 - a * s2)
    v2_order = (order_J & -order_J).bit_length() - 1

    # Deterministic sampling of generic points on J_5/F_p.
    rng = random.Random(SEED)
    pts = []
    seen = set()
    guard = 0
    dbl_denom_nonzero = 0
    while len(pts) < N_POINTS and guard < 50000:
        guard += 1
        s = rng.randrange(1, p)
        c2 = (1 - s * s) % p
        d2 = (1 - a * s * s) % p
        if c2 == 0:
            c = 0
        elif quad[c2] == 1:
            c = pow(c2, (p + 1) // 4, p)
            if rng.randrange(2):
                c = (-c) % p
        else:
            continue
        if d2 == 0:
            d = 0
        elif quad[d2] == 1:
            d = pow(d2, (p + 1) // 4, p)
            if rng.randrange(2):
                d = (-d) % p
        else:
            continue
        Pt = (s, c, d)
        if Pt in seen or not on_J(Pt, p, a):
            continue
        D_den = (1 - a * pow(s, 4, p)) % p
        if D_den == 0:
            continue
        seen.add(Pt)
        pts.append(Pt)
        dbl_denom_nonzero += 1
    points_ok = (len(pts) == N_POINTS and dbl_denom_nonzero == N_POINTS)
    if not points_ok:
        violations += 1

    raw_match = 0
    affine_match = 0
    doubled_on_J = 0
    for Pt in pts:
        Su, Cu, Eu, Du = unified_double_components(Pt, p, a)
        Sf, Cf, Ef, Df = fast_double_components(Pt, p, a)
        if Su == Sf and Cu == Cf and Eu == Ef and Du == Df:
            raw_match += 1
        else:
            violations += 1
        invD = pow(Du, -1, p)
        unif_aff = (Su * invD % p, Cu * invD % p, Eu * invD % p)
        fast_aff = (Sf * invD % p, Cf * invD % p, Ef * invD % p)
        if unif_aff == fast_aff and on_J(unif_aff, p, a):
            affine_match += 1
            doubled_on_J += 1
        else:
            violations += 1

    # Rational 2-torsion: s=0, c=+-1, d=+-1.
    two_torsion = []
    for c in (1, p - 1):
        for d in (1, p - 1):
            Pt = (0, c, d)
            if on_J(Pt, p, a):
                two_torsion.append(Pt)
    rational_2tor_count = len(two_torsion)
    identity = (0, 1, 1)
    nonid_2tor = [Pt for Pt in two_torsion if Pt != identity]
    nonid_2tor_double_identity = 0
    nonid_2tor_exact_order2 = 0
    for Pt in nonid_2tor:
        Sf, Cf, Ef, Df = fast_double_components(Pt, p, a)
        invD = pow(Df, -1, p)
        dbl = (Sf * invD % p, Cf * invD % p, Ef * invD % p)
        dbl2 = jac_add(Pt, Pt, p, a)
        if dbl == identity and dbl2 == identity:
            nonid_2tor_double_identity += 1
        if Pt != identity and dbl == identity and dbl2 == identity:
            nonid_2tor_exact_order2 += 1
    named_2tor_ok = (
        (0, p - 1, 1) in nonid_2tor and (0, 1, p - 1) in nonid_2tor and
        jac_add((0, p - 1, 1), (0, p - 1, 1), p, a) == identity and
        jac_add((0, 1, p - 1), (0, 1, p - 1), p, a) == identity
    )

    # F_p rational 4-torsion with s=1 requires d^2 = 1 - a = -4.
    minus4_nonsquare_ok = (quad[(1 - a) % p] == -1)

    # 4-torsion over F_{p^2}: d = 2i has d^2 = -4 = 1-a.
    zero2 = (0, 0)
    one2 = (1, 0)
    two2 = (2, 0)
    a2 = (a % p, 0)
    d_f2 = (0, 2)
    d2_f2 = f2_mul(d_f2, d_f2, p)
    d_sq_ok = (d2_f2 == ((-4) % p, 0) and
               d2_f2 == f2_add(one2, f2_neg(a2, p), p))
    P4 = (one2, zero2, d_f2)
    P4_on_curve_ok = on_J_f2(P4, p, a)

    # Fast doubling components over F_{p^2}.
    s4, c4, dd4 = P4
    s4sq = f2_mul(s4, s4, p)
    s4_4 = f2_mul(s4sq, s4sq, p)
    D4 = f2_add(one2, f2_neg(f2_mul(a2, s4_4, p), p), p)
    S4 = f2_mul(two2, f2_mul(f2_mul(s4, c4, p), dd4, p), p)
    zero_four = (0, 0)
    four2 = (4, 0)
    neg_four2 = ((-4) % p, 0)
    C4 = f2_add(f2_mul(two2, f2_mul(c4, c4, p), p), f2_neg(D4, p), p)
    E4 = f2_add(f2_mul(two2, f2_mul(dd4, dd4, p), p), f2_neg(D4, p), p)
    # Expected: S4=0, C4=-d^2=4, E4=d^2=-4, D4=-4.
    f2_fast_triple_ok = (
        S4 == zero_four and C4 == four2 and E4 == neg_four2 and
        D4 == neg_four2 and D4 == d2_f2
    )
    invD4 = f2_inv(D4, p)
    P4_double = (f2_mul(S4, invD4, p),
                 f2_mul(C4, invD4, p),
                 f2_mul(E4, invD4, p))
    P4_double_ok = (P4_double == (zero2, (p - 1, 0), one2))
    # Exact order 4 via generic additions: P, 2P, 3P, 4P.
    P4_2 = jac_add_f2(P4, P4, p, a)
    P4_3 = jac_add_f2(P4_2, P4, p, a) if P4_2 is not None else None
    P4_4 = jac_add_f2(P4_3, P4, p, a) if P4_3 is not None else None
    P4_identity = (zero2, one2, one2)
    P4_order4_ok = (
        P4 != P4_identity and P4_2 is not None and P4_2 != P4_identity and
        P4_3 is not None and P4_3 != P4_identity and P4_4 == P4_identity
    )

    if rational_2tor_count != 4:
        violations += 1
    if nonid_2tor_double_identity != 3:
        violations += 1
    if nonid_2tor_exact_order2 != 3:
        violations += 1
    if not named_2tor_ok:
        violations += 1
    if not minus4_nonsquare_ok:
        violations += 1
    if not (d_sq_ok and P4_on_curve_ok and f2_fast_triple_ok and
            P4_double_ok and P4_order4_ok):
        violations += 1
    if order_J != 999396:
        violations += 1

    all_ok = (
        violations == 0
        and prime_ok and p_mod4 == 3
        and points_ok
        and raw_match == N_POINTS
        and affine_match == N_POINTS
        and doubled_on_J == N_POINTS
        and rational_2tor_count == 4
        and nonid_2tor_double_identity == 3
        and nonid_2tor_exact_order2 == 3
        and named_2tor_ok
        and minus4_nonsquare_ok
        and d_sq_ok and P4_on_curve_ok and f2_fast_triple_ok
        and P4_double_ok and P4_order4_ok
        and order_J == 999396
    )
    out = {
        "task_id": "T-9230",
        "seed": SEED,
        "p": p,
        "a": a,
        "p_mod4": p_mod4,
        "prime_ok": prime_ok,
        "points_checked": len(pts),
        "distinct_points_ok": len(seen) == N_POINTS,
        "fast_doubling_raw_ok": raw_match,
        "fast_doubling_affine_ok": affine_match,
        "doubled_points_on_J_ok": doubled_on_J,
        "j5_order": order_J,
        "j5_order_v2": v2_order,
        "j5_order_expected_ok": order_J == 999396,
        "rational_2torsion_count": rational_2tor_count,
        "nonzero_2torsion_count": len(nonid_2tor),
        "nonzero_2torsion_double_identity_ok": nonid_2tor_double_identity,
        "nonzero_2torsion_exact_order2_ok": nonid_2tor_exact_order2,
        "named_2tor_collapse_ok": named_2tor_ok,
        "minus4_nonsquare_no_fp_d_ok": minus4_nonsquare_ok,
        "f_p2_d_sq_eq_1_minus_a_ok": d_sq_ok,
        "f_p2_4torsion_on_curve_ok": P4_on_curve_ok,
        "f_p2_fast_triple_ok": f2_fast_triple_ok,
        "f_p2_double_normalized_ok": P4_double_ok,
        "f_p2_4torsion_exact_order4_ok": P4_order4_ok,
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9230 in {elapsed:.3f}s; p={p}, a={a}, "
        f"points={len(pts)}, fast_raw={raw_match}/{N_POINTS}, "
        f"fast_affine={affine_match}/{N_POINTS}, #J5={order_J} "
        f"(v2={v2_order}), rat2tor={rational_2tor_count}, "
        f"Fp2_4tor_order4={P4_order4_ok}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
