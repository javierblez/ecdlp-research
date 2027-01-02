#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11212 (Tate 5-torsion Velu
5-isogeny, X_0(5) Hauptmodul j-invariants, and Fricke involution).

Checks over finite fields F_p for p in {5,7,11,13,17,19,23,29,31,37,41,43}
and admissible b (b != 0, b^2-11b-1 != 0):
  * discriminant formulas Delta(E_b)=b^5(b^2-11b-1) and
    Delta(E'_b)=b(b^2-11b-1)^5 via general Weierstrass invariants;
  * five-torsion model points (0,0),(b,b^2),(b,0),(0,b) on E_b;
  * explicit Velu 5-isogeny (X,Y)=phi(x,y) maps every E_b(F_p) affine point
    with x!=0,x!=b to E'_b(F_p);
  * j(E_b)=jE_s(s), j(E'_b)=jEp_s(s) with s=(b^2-11b-1)/b;
  * Fricke involution w5(s)=125/s swaps jE_s and jEp_s for p != 5
    (125 != 0 in F_p; char-5 Fricke skipped as documented).
Also checks exact rational identities over Q with Fraction arithmetic.
Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
from fractions import Fraction

PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
B_CANDIDATES = (1, 2, 3, 4, 5, 6, 7, 8, 11, 13)


def inv(a, p):
    return pow(a % p, p - 2, p)


def div(a, b, p):
    return (a % p) * inv(b, p) % p


def curveE(b, x, y, p):
    return (y * y + (1 - b) * x * y - b * y - (x ** 3 - b * x * x)) % p == 0


def curveEp(b, X, Y, p):
    A4 = (-5 * b ** 3 - 10 * b ** 2 + 5 * b) % p
    A6 = (-b ** 5 - 10 * b ** 4 + 5 * b ** 3 -
          15 * b ** 2 + b) % p
    return (Y * Y + (1 - b) * X * Y - b * Y -
            (X ** 3 - b * X * X + A4 * X + A6)) % p == 0


def phi_point(b, x, y, p):
    v1 = (-b * (1 - b)) % p
    u1 = b * b % p
    v2 = (b ** 3 + b * b) % p
    u2 = pow(b, 4, p)
    xm = (x - b) % p
    x2 = x * x % p
    x3 = x2 * x % p
    xm2 = xm * xm % p
    xm3 = xm2 * xm % p
    X = (x + v1 * inv(x, p) + u1 * inv(x2, p) +
         v2 * inv(xm, p) + u2 * inv(xm2, p)) % p
    term1 = (u1 * (2 * y + (1 - b) * x - b) * inv(x3, p) +
             v1 * ((1 - b) * x + y) * inv(x2, p) +
             (1 - b) * u1 * inv(x2, p)) % p
    term2 = (u2 * (2 * y + (1 - b) * x - b) * inv(xm3, p) +
             v2 * ((1 - b) * xm + y - b * b) * inv(xm2, p) +
             ((1 - b) * u2 + pow(b, 5, p)) * inv(xm2, p)) % p
    Y = (y - term1 - term2) % p
    return X, Y


def invariants_mod(p, a1, a2, a3, a4, a6):
    b2 = (a1 * a1 + 4 * a2) % p
    b4 = (2 * a4 + a1 * a3) % p
    b6 = (a3 * a3 + 4 * a6) % p
    b8 = (a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 +
          a2 * a3 * a3 - a4 * a4) % p
    c4 = (b2 * b2 - 24 * b4) % p
    disc = (-b2 * b2 * b8 - 8 * pow(b4, 3, p) - 27 * b6 * b6 +
            9 * b2 * b4 * b6) % p
    return c4, disc


def jE_s_mod(s, p):
    return div(pow((s * s + 10 * s + 5) % p, 3, p), s, p)


def jEp_s_mod(s, p):
    return div(pow((s * s + 250 * s + 3125) % p, 3, p),
               pow(s, 5, p), p)


def invariants_q(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = (a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 +
          a2 * a3 * a3 - a4 * a4)
    c4 = b2 * b2 - 24 * b4
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
    return c4, disc


def j_q(c4, disc):
    return c4 ** 3 / disc


def main():
    out = {
        "task": "T-11212",
        "fields_tested": 0,
        "configs_tested": 0,
        "discriminant_checks": 0,
        "torsion_point_checks": 0,
        "phi_map_checks": 0,
        "j_invariant_checks": 0,
        "fricke_checks": 0,
        "char5_fricke_skipped": True,
        "rational_checks": 0,
        "rational_fricke_checks": 0,
        "violations": 0,
    }
    fields = set()
    for p in PRIMES:
        fields.add(p)
        for b0 in B_CANDIDATES:
            b = b0 % p
            if b == 0:
                continue
            D = (b * b - 11 * b - 1) % p
            if D == 0:
                continue
            out["configs_tested"] += 1
            out["discriminant_checks"] += 1
            c4E, discE = invariants_mod(p, 1 - b, -b, -b, 0, 0)
            A4 = (-5 * b ** 3 - 10 * b ** 2 + 5 * b) % p
            A6 = (-b ** 5 - 10 * b ** 4 + 5 * b ** 3 -
                  15 * b ** 2 + b) % p
            c4Ep, discEp = invariants_mod(p, 1 - b, -b, -b, A4, A6)
            if discE != pow(b, 5, p) * D % p:
                out["violations"] += 1
            if discEp != b * pow(D, 5, p) % p:
                out["violations"] += 1
            if discE == 0 or discEp == 0:
                out["violations"] += 1
            # Torsion model points on curve.
            for x, y in ((0, 0), (b, b * b % p), (b, 0), (0, b)):
                out["torsion_point_checks"] += 1
                if not curveE(b, x, y, p):
                    out["violations"] += 1
            s = D * inv(b, p) % p
            if s == 0:
                out["violations"] += 1
            # j invariants via Weierstrass c4^3/disc.
            out["j_invariant_checks"] += 1
            jE = div(pow(c4E, 3, p), discE, p)
            jEp = div(pow(c4Ep, 3, p), discEp, p)
            if jE != jE_s_mod(s, p) or jEp != jEp_s_mod(s, p):
                out["violations"] += 1
            # Velu map on all affine points with x != 0, b.
            for x in range(p):
                if x == 0 or x == b:
                    continue
                for y in range(p):
                    if curveE(b, x, y, p):
                        out["phi_map_checks"] += 1
                        X, Y = phi_point(b, x, y, p)
                        if not curveEp(b, X, Y, p):
                            out["violations"] += 1
            # Fricke requires 125 != 0 mod p (p != 5).
            if p != 5:
                out["fricke_checks"] += 1
                w = div(125, s, p)
                if div(125, w, p) != s:
                    out["violations"] += 1
                if jE_s_mod(w, p) != jEp_s_mod(s, p):
                    out["violations"] += 1
                if jEp_s_mod(w, p) != jE_s_mod(s, p):
                    out["violations"] += 1
    out["fields_tested"] = len(fields)
    # Exact Q rational checks.
    for b in (-4, -3, -2, -1, 1, 2, 3, 4):
        D = b * b - 11 * b - 1
        if b == 0 or D == 0:
            continue
        out["rational_checks"] += 1
        a1 = Fraction(1 - b)
        a2 = Fraction(-b)
        a3 = Fraction(-b)
        c4E, discE = invariants_q(a1, a2, a3, Fraction(0), Fraction(0))
        A4 = Fraction(-5 * b ** 3 - 10 * b ** 2 + 5 * b)
        A6 = Fraction(-b ** 5 - 10 * b ** 4 + 5 * b ** 3 -
                      15 * b ** 2 + b)
        c4Ep, discEp = invariants_q(a1, a2, a3, A4, A6)
        if discE != Fraction(b ** 5 * D) or discEp != Fraction(b * D ** 5):
            out["violations"] += 1
        s = Fraction(D, b)
        jE = j_q(c4E, discE)
        jEp = j_q(c4Ep, discEp)
        jE_formula = (s * s + 10 * s + 5) ** 3 / s
        jEp_formula = (s * s + 250 * s + 3125) ** 3 / s ** 5
        if jE != jE_formula or jEp != jEp_formula:
            out["violations"] += 1
        out["rational_fricke_checks"] += 1
        w = Fraction(125, 1) / s
        if Fraction(125, 1) / w != s:
            out["violations"] += 1
        if ((w * w + 10 * w + 5) ** 3 / w != jEp_formula or
                (w * w + 250 * w + 3125) ** 3 / w ** 5 != jE_formula):
            out["violations"] += 1
    out["ok"] = out["violations"] == 0
    print("T-11212 Tate 5-torsion Velu 5-isogeny and X_0(5) verifier")
    print(f"fields={out['fields_tested']} configs={out['configs_tested']} "
          f"phi={out['phi_map_checks']} j={out['j_invariant_checks']} "
          f"fricke={out['fricke_checks']} rational={out['rational_checks']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
