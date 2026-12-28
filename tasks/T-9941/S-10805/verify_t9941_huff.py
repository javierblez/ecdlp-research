#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for the parameter-free Huff addition law.

Checks, over affine points on Huff curves H_{a,b}: a*x*(y^2-1) = b*y*(x^2-1)
in F_p for many small primes p > 3 and several smooth (a,b) pairs per prime:

  1. (0,0) lies on the curve;
  2. negation (-x,-y) preserves the curve;
  3. unified addition preserves the curve whenever all four denominators
     1 + x1*x2, 1 - x1*x2, 1 + y1*y2, 1 - y1*y2 are nonzero;
  4. identity (x,y) + (0,0) = (x,y) and (0,0) + (x,y) = (x,y);
  5. commutativity of the unified addition (where defined);
  6. inverse (x,y) + (-x,-y) = (0,0) when 1-x^2 != 0 and 1-y^2 != 0
     (including the degenerate zero-numerator case handled by Lean's
     total field division);
  7. negation-equivariance (-P1)+(-P2) = -(P1+P2) where defined.

No third-party packages, no randomness, no network.  The final stdout line is
exactly the JSON object consumed by the ECDLP reproduction harness.
"""

import json
import sys

PRIMES = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
          67, 71, 73, 79, 83, 89, 97, 101]


def on_huff(a, b, x, y, p):
    """Return True iff (x,y) satisfies a*x*(y^2-1) = b*y*(x^2-1) mod p."""
    return (a * x * ((y * y - 1) % p) - b * y * ((x * x - 1) % p)) % p == 0


def huff_add_x(x1, y1, x2, y2, p):
    """x-coordinate of the unified addition, or None if a denominator vanishes."""
    num = ((x1 + x2) % p) * ((1 + y1 * y2) % p) % p
    den = ((1 + x1 * x2) % p) * ((1 - y1 * y2) % p) % p
    if den == 0:
        return None
    return num * pow(den, p - 2, p) % p


def huff_add_y(x1, y1, x2, y2, p):
    """y-coordinate of the unified addition, or None if a denominator vanishes."""
    num = ((y1 + y2) % p) * ((1 + x1 * x2) % p) % p
    den = ((1 - x1 * x2) % p) * ((1 + y1 * y2) % p) % p
    if den == 0:
        return None
    return num * pow(den, p - 2, p) % p


def huff_add(P, Q, p):
    """Return P+Q as an affine point, or None if the formula is undefined."""
    x1, y1 = P
    x2, y2 = Q
    x3 = huff_add_x(x1, y1, x2, y2, p)
    y3 = huff_add_y(x1, y1, x2, y2, p)
    if x3 is None or y3 is None:
        return None
    return (x3, y3)


def neg(P, p):
    x, y = P
    return ((-x) % p, (-y) % p)


def is_defined(P, Q, p):
    """True iff all four denominators in the unified law are nonzero."""
    x1, y1 = P
    x2, y2 = Q
    return ((1 + x1 * x2) % p != 0 and (1 - x1 * x2) % p != 0 and
            (1 + y1 * y2) % p != 0 and (1 - y1 * y2) % p != 0)


def choose_curves(p, count=6):
    """Deterministically choose smooth Huff curves with a,b nonzero."""
    curves = []
    for a in range(1, 40):
        for b in range(1, 40):
            if (4 * a ** 3 + 27 * b ** 2) % p == 0:
                continue
            curves.append((a % p, b % p))
            if len(curves) >= count:
                return curves
    raise RuntimeError("could not find enough curves")


def main():
    violations = 0
    curves_tested = 0
    points_total = 0
    closure_checks = 0
    identity_checks = 0
    comm_checks = 0
    inverse_checks = 0
    neg_equiv_checks = 0
    skipped_undefined = 0

    for p in PRIMES:
        for (a, b) in choose_curves(p, 6):
            curves_tested += 1
            # Affine points on the curve.
            pts = [(x, y) for x in range(p) for y in range(p)
                   if on_huff(a, b, x, y, p)]
            points_total += len(pts)
            if not pts:
                violations += 1
                print(f"VIOLATION: no affine points on p={p}, a={a}, b={b}",
                      file=sys.stderr)
                continue

            # (1) neutral element (0,0) lies on H_{a,b}.
            if not on_huff(a, b, 0, 0, p):
                violations += 1
                print(f"VIOLATION: (0,0) not on curve p={p}, a={a}, b={b}",
                      file=sys.stderr)

            # (2) negation preserves the curve, and closure/commutativity
            # over all defined ordered pairs.
            for P in pts:
                if not on_huff(a, b, neg(P, p)[0], neg(P, p)[1], p):
                    violations += 1
                    print(f"VIOLATION: negation not preserving curve "
                          f"p={p}, a={a}, b={b}, P={P}", file=sys.stderr)
                for Q in pts:
                    if not is_defined(P, Q, p):
                        skipped_undefined += 1
                        continue
                    closure_checks += 1
                    R = huff_add(P, Q, p)
                    if R is None or not on_huff(a, b, R[0], R[1], p):
                        violations += 1
                        print(f"VIOLATION: closure p={p}, a={a}, b={b}, "
                              f"P={P}, Q={Q}, R={R}", file=sys.stderr)
                    comm_checks += 1
                    R2 = huff_add(Q, P, p)
                    if R != R2:
                        violations += 1
                        print(f"VIOLATION: commutativity p={p}, a={a}, b={b}, "
                              f"P={P}, Q={Q}, P+Q={R}, Q+P={R2}", file=sys.stderr)

            # (4) identity: P + (0,0) = P and (0,0) + P = P.
            O = (0, 0)
            for P in pts:
                identity_checks += 1
                if huff_add(P, O, p) != P:
                    violations += 1
                    print(f"VIOLATION: right identity p={p}, a={a}, b={b}, "
                          f"P={P}, P+O={huff_add(P, O, p)}", file=sys.stderr)
                identity_checks += 1
                if huff_add(O, P, p) != P:
                    violations += 1
                    print(f"VIOLATION: left identity p={p}, a={a}, b={b}, "
                          f"P={P}, O+P={huff_add(O, P, p)}", file=sys.stderr)

            # (6) inverse: P + (-P) = (0,0) when 1-x^2 != 0 and 1-y^2 != 0.
            # Check the zero numerators; when both denominators are nonzero,
            # also check the computed result is (0,0).
            for P in pts:
                x, y = P
                if (1 - x * x) % p == 0 or (1 - y * y) % p == 0:
                    continue
                Nx = ((x + (-x) % p) % p) * ((1 + y * (-y % p)) % p) % p
                Ny = ((y + (-y) % p) % p) * ((1 + x * (-x % p)) % p) % p
                if Nx != 0 or Ny != 0:
                    violations += 1
                    print(f"VIOLATION: inverse numerator nonzero "
                          f"p={p}, a={a}, b={b}, P={P}, Nx={Nx}, Ny={Ny}",
                          file=sys.stderr)
                invP = neg(P, p)
                R = huff_add(P, invP, p)
                if R is not None and R != O:
                    violations += 1
                    print(f"VIOLATION: inverse p={p}, a={a}, b={b}, "
                          f"P={P}, P+(-P)={R}", file=sys.stderr)
                inverse_checks += 1

            # (7) negation-equivariance: (-P1)+(-P2) = -(P1+P2) where defined.
            for P in pts:
                for Q in pts:
                    if not is_defined(P, Q, p):
                        continue
                    PQ = huff_add(P, Q, p)
                    if PQ is None:
                        continue
                    negPQ = neg(PQ, p)
                    left = huff_add(neg(P, p), neg(Q, p), p)
                    neg_equiv_checks += 1
                    if left != negPQ:
                        violations += 1
                        print(f"VIOLATION: negation-equivariance p={p}, "
                              f"a={a}, b={b}, P={P}, Q={Q}, "
                              f"(-P)+(-Q)={left}, -(P+Q)={negPQ}",
                              file=sys.stderr)

    ok = (violations == 0)
    summary = {
        "ok": ok,
        "violations": violations,
        "curves": curves_tested,
        "points": points_total,
        "closure_checks": closure_checks,
        "identity_checks": identity_checks,
        "commutativity_checks": comm_checks,
        "inverse_checks": inverse_checks,
        "negation_equivariance_checks": neg_equiv_checks,
        "skipped_undefined_pairs": skipped_undefined,
        "primes": len(PRIMES),
        "curves_per_prime": 6,
    }
    # Stats on stderr so the final stdout line is a clean JSON object.
    print("ECDLP_VERIFIER_STATS " + json.dumps(summary, sort_keys=True),
          file=sys.stderr)
    print(json.dumps({"ok": ok}, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
