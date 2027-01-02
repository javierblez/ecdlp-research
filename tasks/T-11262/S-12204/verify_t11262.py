#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11262 (Tate 3-torsion).

Checks over F_p (primes p <= 43 including p=3 for algebraic identities;
Fricke w3 identities are checked when 729 != 0 mod p, i.e. p != 3, matching
the Lean hypothesis h729 : (729 : K) != 0) and over Q:

  * E_c : y^2 + xy + cy = x^3, c != 0, 1-27c != 0;
  * kernel points (0,0), (0,-c) lie on E_c and are negatives;
  * discriminants c^3(1-27c), c(1-27c)^3 and c4 values 1-24c, 1+216c;
  * explicit Velu map maps every affine point with x != 0 onto
    E'_c : y^2 + xy + cy = x^3 - 5cx - c(1+7c);
  * phi commutes with negation and is invariant under translation by
    Q=(0,0) with x_{P+Q}=-cy/x^2, y_{P+Q}=cy(x+y)/x^3-c for x,y != 0;
  * Hauptmodul u=(1-27c)/c identities j(E_c)=(u+3)^3(u+27)/u,
    j(E'_c)=(u+243)^3(u+27)/u^3, and Fricke w3(u)=729/u involution and
    j(w3(u))=jCodomain(u) when 729 != 0.

Final stdout line: ECDLP_RESULT_JSON: <flat timing-free scalar JSON>.
"""
import json
from fractions import Fraction

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)


def inv(a, p):
    return pow(a % p, p - 2, p)


def div(a, b, p):
    return (a % p) * inv(b, p) % p


def shape_mod(c, p):
    return (1 - 27 * c) % p


def invariants(p, a1, a2, a3, a4, a6):
    b2 = (a1 * a1 + 4 * a2) % p
    b4 = (2 * a4 + a1 * a3) % p
    b6 = (a3 * a3 + 4 * a6) % p
    b8 = (a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 +
          a2 * a3 * a3 - a4 * a4) % p
    c4 = (b2 * b2 - 24 * b4) % p
    disc = (-b2 * b2 * b8 - 8 * pow(b4, 3, p) - 27 * b6 * b6 +
            9 * b2 * b4 * b6) % p
    return c4, disc


def on_E(c, x, y, p):
    return (y * y + x * y + c * y - x * x % p * x) % p == 0


def on_Ep(c, A4, A6, X, Y, p):
    return (Y * Y + X * Y + c * Y -
            (X * X % p * X + A4 * X + A6)) % p == 0


def phi_mod(c, x, y, p, invp):
    ix = invp[x % p]
    X = (x + c * ix + c * c * ix * ix) % p
    ix2 = ix * ix % p
    ix3 = ix2 * ix % p
    Y = (y - c * c * (2 * y + x + c) % p * ix3 -
         c * (x + y + c) % p * ix2) % p
    return X, Y


def j_main_mod(u, p):
    return div(pow((u + 3) % p, 3, p) * ((u + 27) % p), u, p)


def j_cod_mod(u, p):
    return div(pow((u + 243) % p, 3, p) * ((u + 27) % p),
               pow(u, 3, p), p)


def inv_table(p):
    return [0] + [pow(i, p - 2, p) for i in range(1, p)]


def frac_invariants(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
    return c4, disc


def main():
    out = {
        "task": "T-11262",
        "seed": 112620,
        "fields_tested": 0,
        "char3_fricke_skipped": True,
        "configs_tested": 0,
        "kernel_point_checks": 0,
        "kernel_point_violations": 0,
        "negation_checks": 0,
        "negation_violations": 0,
        "discriminant_c4_checks": 0,
        "discriminant_c4_violations": 0,
        "phi_map_checks": 0,
        "phi_map_violations": 0,
        "phi_neg_checks": 0,
        "phi_neg_violations": 0,
        "translation_checks": 0,
        "translation_violations": 0,
        "j_invariant_checks": 0,
        "j_invariant_violations": 0,
        "fricke_checks": 0,
        "fricke_violations": 0,
        "rational_configs_tested": 0,
        "rational_discriminant_j_checks": 0,
        "rational_fricke_checks": 0,
        "rational_violations": 0,
    }
    for p in PRIMES:
        out["fields_tested"] += 1
        invp = inv_table(p)
        for c in range(1, p):
            sh = shape_mod(c, p)
            if sh == 0:
                continue
            out["configs_tested"] += 1
            A4 = (-5 * c) % p
            A6 = (-c * (1 + 7 * c)) % p
            # Kernel points and exact negation.
            out["kernel_point_checks"] += 2
            if not on_E(c, 0, 0, p) or not on_E(c, 0, (-c) % p, p):
                out["kernel_point_violations"] += 1
            out["negation_checks"] += 2
            neg00 = (0, (-0 - 0 - c) % p)
            neg0c = (0, (-((-c) % p) - 0 - c) % p)
            if neg00 != (0, (-c) % p) or neg0c != (0, 0):
                out["negation_violations"] += 1
            # Discriminants and c4.
            out["discriminant_c4_checks"] += 1
            c4E, discE = invariants(p, 1, 0, c, 0, 0)
            c4Ep, discEp = invariants(p, 1, 0, c, A4, A6)
            expDE = pow(c, 3, p) * sh % p
            expDEp = c * pow(sh, 3, p) % p
            if (discE != expDE or discEp != expDEp or
                    discE == 0 or discEp == 0 or
                    c4E != (1 - 24 * c) % p or
                    c4Ep != (1 + 216 * c) % p):
                out["discriminant_c4_violations"] += 1
            # Map, negation commutation, translation on all affine points.
            for x in range(p):
                if x == 0:
                    continue
                for y in range(p):
                    if not on_E(c, x, y, p):
                        continue
                    out["phi_map_checks"] += 1
                    X, Y = phi_mod(c, x, y, p, invp)
                    if not on_Ep(c, A4, A6, X, Y, p):
                        out["phi_map_violations"] += 1
                    # phi commutes with negation
                    out["phi_neg_checks"] += 1
                    Xn, Yn = phi_mod(c, x, (-y - x - c) % p, p, invp)
                    negY = (-Y - X - c) % p
                    if (Xn, Yn) != (X, negY):
                        out["phi_neg_violations"] += 1
                    if y == 0:
                        continue
                    # translation by Q=(0,0)
                    xq = (-c * y * invp[(x * x) % p]) % p
                    yq = (c * y * (x + y) * invp[pow(x, 3, p)] - c) % p
                    out["translation_checks"] += 1
                    if not on_E(c, xq, yq, p):
                        out["translation_violations"] += 1
                    if xq % p == 0:
                        # hypothetical; denominator would fail; skip phi check
                        out["translation_violations"] += 1
                    else:
                        Xq, Yq = phi_mod(c, xq, yq, p, invp)
                        if (Xq, Yq) != (X, Y):
                            out["translation_violations"] += 1
            # Hauptmodul j identities.
            u = sh * invp[c] % p
            out["j_invariant_checks"] += 1
            jE = div(pow(c4E, 3, p), discE, p)
            jEp = div(pow(c4Ep, 3, p), discEp, p)
            j_ok = (jE == j_main_mod(u, p) and
                    jEp == j_cod_mod(u, p))
            if p != 3:
                w = 729 * invp[u] % p
                j_ok = (j_ok and j_main_mod(w, p) == j_cod_mod(u, p))
            if not j_ok:
                out["j_invariant_violations"] += 1
            # Fricke involution requires 729 != 0 mod p (p != 3).
            if p != 3:
                out["fricke_checks"] += 1
                w = 729 * invp[u] % p
                if (729 * invp[w] % p != u or
                        729 * invp[u] % p != w or
                        j_main_mod(w, p) != j_cod_mod(u, p)):
                    out["fricke_violations"] += 1
    # Exact Q rational checks.
    cs = (Fraction(1, 2), Fraction(1), Fraction(2), Fraction(3),
          Fraction(-1), Fraction(-2), Fraction(5), Fraction(7))
    for c in cs:
        if c == 0 or 1 - 27 * c == 0:
            continue
        out["rational_configs_tested"] += 1
        c4E, discE = frac_invariants(Fraction(1), Fraction(0),
                                     c, Fraction(0), Fraction(0))
        A4 = -5 * c
        A6 = -c * (1 + 7 * c)
        c4Ep, discEp = frac_invariants(Fraction(1), Fraction(0),
                                       c, A4, A6)
        sh = 1 - 27 * c
        out["rational_discriminant_j_checks"] += 1
        if (discE != c ** 3 * sh or discEp != c * sh ** 3 or
                c4E != 1 - 24 * c or c4Ep != 1 + 216 * c):
            out["rational_violations"] += 1
        u = sh / c
        jE = c4E ** 3 / discE
        jEp = c4Ep ** 3 / discEp
        jM = (u + 3) ** 3 * (u + 27) / u
        jC = (u + 243) ** 3 * (u + 27) / u ** 3
        w = Fraction(729, 1) / u
        jW = (w + 3) ** 3 * (w + 27) / w
        if jE != jM or jEp != jC or jW != jC:
            out["rational_violations"] += 1
        out["rational_fricke_checks"] += 1
        if Fraction(729, 1) / w != u:
            out["rational_violations"] += 1
    out["total_violations"] = (
        out["kernel_point_violations"] + out["negation_violations"] +
        out["discriminant_c4_violations"] + out["phi_map_violations"] +
        out["phi_neg_violations"] + out["translation_violations"] +
        out["j_invariant_violations"] + out["fricke_violations"] +
        out["rational_violations"])
    out["ok"] = bool(
        out["total_violations"] == 0
        and out["fields_tested"] > 0
        and out["configs_tested"] > 0
        and out["kernel_point_checks"] > 0
        and out["discriminant_c4_checks"] > 0
        and out["phi_map_checks"] > 0
        and out["phi_neg_checks"] > 0
        and out["translation_checks"] > 0
        and out["j_invariant_checks"] > 0
        and out["fricke_checks"] > 0
        and out["rational_configs_tested"] == 8)
    print("T-11262 Tate 3-torsion Velu 3-isogeny / X_0(3) verifier")
    print(f"fields={out['fields_tested']} configs={out['configs_tested']} "
          f"kernel={out['kernel_point_checks']} phi={out['phi_map_checks']} "
          f"neg={out['phi_neg_checks']} trans={out['translation_checks']} "
          f"j={out['j_invariant_checks']} fricke={out['fricke_checks']} "
          f"rational={out['rational_configs_tested']} "
          f"violations={out['total_violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
