#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9152 (ECDLP.R392.H3):
general Weierstrass negation (x,y)->(x,-y-a1*x-a3), involution,
P+iota(P)=O, and 2-torsion fixed-point locus 2y+a1*x+a3=0 across 5
general Weierstrass curves, plus short-Weierstrass invariant collapse.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import sys
import time

SEED_NOTE = "deterministic"
CURVES = (
    (1009, (1, 2, 3, 4, 5)),
    (1013, (2, -1, 3, 5, 7)),
    (1019, (-1, 3, 1, -2, 4)),
    (1021, (3, 1, -2, 6, -5)),
    (1031, (1, -2, 1, 3, 2)),
)
SHORT_PAIRS = ((4, 5), (7, -2), (1, 3), (6, 2), (3, 8))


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


def sqrt_table(p):
    sq = [None] * p
    for y in range(p):
        v = y * y % p
        if sq[v] is None:
            sq[v] = y
    return sq


def invariants(a1, a2, a3, a4, a6, p):
    b2 = (a1 * a1 + 4 * a2) % p
    b4 = (2 * a4 + a1 * a3) % p
    b6 = (a3 * a3 + 4 * a6) % p
    b8 = (a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 +
          a2 * a3 * a3 - a4 * a4) % p
    c4 = (b2 * b2 - 24 * b4) % p
    c6 = (-b2 ** 3 + 36 * b2 * b4 - 216 * b6) % p
    delta = (-b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 +
             9 * b2 * b4 * b6) % p
    return b2, b4, b6, b8, c4, c6, delta


def neg_point(P, a1, a3, p):
    if P is None:
        return None
    x, y = P
    return (x, (-y - a1 * x - a3) % p)


def add_gen(P, Q, coeffs, p):
    a1, a2, a3, a4, a6 = coeffs
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2 + a1 * x1 + a3) % p == 0:
            return None
        den = (2 * y1 + a1 * x1 + a3) % p
        if den == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) % p *
               pow(den, -1, p)) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    nu = (y1 - lam * x1) % p
    x3 = (lam * lam + a1 * lam - a2 - x1 - x2) % p
    y3 = (-(lam + a1) * x3 - nu - a3) % p
    return (x3, y3)


def enum_general(coeffs, p, sq):
    a1, a2, a3, a4, a6 = coeffs
    inv2 = pow(2, -1, p)
    pts = []
    for x in range(p):
        B = (a1 * x + a3) % p
        C = (x * x % p * x + a2 * x * x + a4 * x + a6) % p
        D = (B * B + 4 * C) % p
        s = sq[D]
        if s is None:
            continue
        base = (-B) % p * inv2 % p
        y1 = (base + s * inv2) % p
        y2 = (base - s * inv2) % p
        pts.append((x, y1))
        if y2 != y1:
            pts.append((x, y2))
    return pts


def on_curve(P, coeffs, p):
    if P is None:
        return True
    a1, a2, a3, a4, a6 = coeffs
    x, y = P
    return (y * y + a1 * x * y + a3 * y -
            (x ** 3 + a2 * x * x + a4 * x + a6)) % p == 0


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task_id": "T-9152",
        "curves_total": len(CURVES),
        "all_prime_nonsingular_ok": True,
        "all_neg_preserves_curve_ok": True,
        "all_neg_involution_ok": True,
        "all_P_plus_neg_identity_ok": True,
        "all_fixed_locus_equiv_ok": True,
        "all_fixed_points_2torsion_ok": True,
        "all_short_invariant_collapse_ok": True,
        "total_domain_points": 0,
        "total_fixed_points": 0,
        "short_collapse_checks": 0,
        "no_ecdlp_security_claim": True,
    }
    print("| p | coeffs | #E | fixed pts | 2-torsion | short collapse |",
          file=sys.stderr)
    print("|---:|---|---:|---:|---|---|", file=sys.stderr)

    for idx, (p, coeff_raw) in enumerate(CURVES):
        coeffs = tuple(c % p for c in coeff_raw)
        a1, a2, a3, a4, a6 = coeffs
        prime_ok = is_prime_trial(p)
        b2, b4, b6, b8, c4, c6, delta = invariants(a1, a2, a3, a4, a6, p)
        nonsing = (delta != 0)
        sq = sqrt_table(p)
        pts = enum_general(coeffs, p, sq)
        neg_curve_ok = True
        involution_ok = True
        sum_identity_ok = True
        fixed_equiv_ok = True
        fixed_2tor_ok = True
        fixed_count = 0
        for P in pts:
            Pn = neg_point(P, a1, a3, p)
            if not on_curve(Pn, coeffs, p):
                neg_curve_ok = False
                violations += 1
            if neg_point(Pn, a1, a3, p) != P:
                involution_ok = False
                violations += 1
            if add_gen(P, Pn, coeffs, p) is not None:
                sum_identity_ok = False
                violations += 1
            x, y = P
            is_fixed = (Pn == P)
            locus = ((2 * y + a1 * x + a3) % p == 0)
            if is_fixed != locus:
                fixed_equiv_ok = False
                violations += 1
            if is_fixed:
                fixed_count += 1
                if add_gen(P, P, coeffs, p) is not None:
                    fixed_2tor_ok = False
                    violations += 1
            else:
                if add_gen(P, P, coeffs, p) is None:
                    fixed_2tor_ok = False
                    violations += 1
        # Short Weierstrass specialization checks a1=a2=a3=0.
        short_ok = True
        for j, (sa4, sa6) in enumerate(SHORT_PAIRS):
            # tie each short pair to prime p + j? use mod p deterministically
            modp = p
            aa4, aa6 = sa4 % modp, sa6 % modp
            _, _, _, _, sc4, sc6, sD = invariants(0, 0, 0, aa4, aa6, modp)
            if not (sc4 == (-48 * aa4) % modp and
                    sc6 == (-864 * aa6) % modp and
                    sD == (-16 * (4 * aa4 ** 3 + 27 * aa6 ** 2)) % modp):
                short_ok = False
                violations += 1
            out["short_collapse_checks"] += 1
        local_ok = (prime_ok and nonsing and neg_curve_ok and involution_ok
                    and sum_identity_ok and fixed_equiv_ok and
                    fixed_2tor_ok and short_ok)
        if not local_ok:
            violations += 1
        out["all_prime_nonsingular_ok"] &= (prime_ok and nonsing)
        out["all_neg_preserves_curve_ok"] &= neg_curve_ok
        out["all_neg_involution_ok"] &= involution_ok
        out["all_P_plus_neg_identity_ok"] &= sum_identity_ok
        out["all_fixed_locus_equiv_ok"] &= fixed_equiv_ok
        out["all_fixed_points_2torsion_ok"] &= fixed_2tor_ok
        out["all_short_invariant_collapse_ok"] &= short_ok
        out["total_domain_points"] += len(pts)
        out["total_fixed_points"] += fixed_count
        out.update({
            f"p{idx}": p,
            f"a1_{idx}": coeff_raw[0],
            f"a2_{idx}": coeff_raw[1],
            f"a3_{idx}": coeff_raw[2],
            f"a4_{idx}": coeff_raw[3],
            f"a6_{idx}": coeff_raw[4],
            f"order{idx}": len(pts) + 1,
            f"fixed_points{idx}": fixed_count,
            f"neg_curve_ok{idx}": neg_curve_ok,
            f"involution_ok{idx}": involution_ok,
            f"sum_identity_ok{idx}": sum_identity_ok,
            f"fixed_locus_ok{idx}": fixed_equiv_ok,
            f"fixed_2tor_ok{idx}": fixed_2tor_ok,
            f"short_ok{idx}": short_ok,
            f"ok{idx}": local_ok,
        })
        print(f"| {p} | {coeff_raw} | {len(pts)+1} | {fixed_count} | "
              f"{fixed_2tor_ok} | {short_ok} |", file=sys.stderr)

    all_ok = (
        violations == 0
        and out["all_prime_nonsingular_ok"]
        and out["all_neg_preserves_curve_ok"]
        and out["all_neg_involution_ok"]
        and out["all_P_plus_neg_identity_ok"]
        and out["all_fixed_locus_equiv_ok"]
        and out["all_fixed_points_2torsion_ok"]
        and out["all_short_invariant_collapse_ok"]
    )
    out["violations"] = violations
    out["hypothesis_verdict"] = "verified" if all_ok else "falsified"
    out["ok"] = all_ok
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9152 in {elapsed:.3f}s; curves={len(CURVES)}, "
        f"domain_points={out['total_domain_points']}, "
        f"fixed={out['total_fixed_points']}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
