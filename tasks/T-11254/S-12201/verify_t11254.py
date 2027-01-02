#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11254 (Tate 5-torsion).

Checks over F_p (primes p <= 43, including p=5 for algebraic identities;
Fricke involution is checked when 125 != 0 mod p, i.e. p != 5, matching the
Lean hypothesis h125 : (125 : K) != 0) and over Q:

  * four kernel points (0,0), (b,b^2), (b,0), (0,b) on
    E_b : y^2 + (1-b)xy - by = x^3 - bx^2;
  * Velu sums v=b(b^2+2b-1), w=b^2(2b^2+b+1), A4=-5v, A6=...;
  * exact discriminants Delta(E_b)=b^5(b^2-11b-1) and
    Delta(E'_b)=b(b^2-11b-1)^5, nonzero;
  * explicit rational Velu map (phiX, phiY) maps every affine point of E_b
    with x not in {0,b} onto E'_b;
  * Hauptmodul s=(b^2-11b-1)/b: j(E_b)=j5(s),
    j(E'_b)=j5(w5(s))=(s^2+250s+3125)^3/s^5;
  * Fricke w5(s)=125/s satisfies w5(w5(s))=s and j5(w5(s)) formula when
    125 != 0 in the field.

Final stdout line: ECDLP_RESULT_JSON: <flat timing-free scalar JSON>.
"""
import json
from fractions import Fraction

PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)


def inv(a, p):
    return pow(a % p, p - 2, p)


def div(a, b, p):
    return (a % p) * inv(b, p) % p


def shape_mod(b, p):
    return (b * b - 11 * b - 1) % p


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


def j5_mod(s, p):
    return div(pow((s * s + 10 * s + 5) % p, 3, p), s, p)


def j5_ep_mod(s, p):
    return div(pow((s * s + 250 * s + 3125) % p, 3, p),
               pow(s, 5, p), p)


def on_curveE(b, x, y, p):
    return (y * y + (1 - b) * x * y - b * y -
            (x * x % p * x - b * x * x)) % p == 0


def on_curveEp(b, A4, A6, X, Y, p):
    return (Y * Y + (1 - b) * X * Y - b * Y -
            (X * X % p * X - b * X * X + A4 * X + A6)) % p == 0


def gx_mod(b, qx, qy, p):
    return (3 * qx * qx - 2 * b * qx - (1 - b) * qy) % p


def gy_mod(b, qx, qy, p):
    return (-(2 * qy + (1 - b) * qx - b)) % p


def velu_quantities_mod(b, p):
    pts = ((0, 0), (b, b * b % p))
    vsum = 0
    wsum = 0
    for qx, qy in pts:
        gx = gx_mod(b, qx, qy, p)
        gy = gy_mod(b, qx, qy, p)
        vq = (2 * gx - (1 - b) * gy) % p
        uq = gy * gy % p
        vsum = (vsum + vq) % p
        wsum = (wsum + uq + qx * vq) % p
    return vsum, wsum


def phi_mod(b, x, y, p, invp):
    V1 = b * (b - 1) % p
    U1 = b * b % p
    V2 = b * b % p * (b + 1) % p
    U2 = pow(b, 4, p)
    dx0 = x % p
    dxb = (x - b) % p
    i0 = invp[dx0]
    ib = invp[dxb]
    X = (x + V1 * i0 + U1 * i0 * i0 +
         V2 * ib + U2 * ib * ib) % p
    a1 = (1 - b) % p
    two_term = (2 * y + a1 * x - b) % p
    i0_3 = i0 * i0 * i0
    ib_3 = ib * ib * ib
    term1 = (U1 * two_term % p * i0_3 +
             V1 * ((a1 * x + y) % p) % p * i0 * i0 +
             (a1 * U1 % p) * i0 * i0) % p
    term2 = (U2 * two_term % p * ib_3 +
             V2 * ((a1 * dxb + y - b * b) % p) % p * ib * ib +
             U2 * ib * ib) % p
    Y = (y - term1 - term2) % p
    return X, Y


def inv_table(p):
    return [0] + [pow(i, p - 2, p) for i in range(1, p)]


def fraction_invariants(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
    return c4, disc


def main():
    out = {
        "task": "T-11254",
        "seed": 112540,
        "fields_tested": 0,
        "char5_fricke_skipped": True,
        "configs_tested": 0,
        "kernel_point_checks": 0,
        "kernel_point_violations": 0,
        "discriminant_checks": 0,
        "discriminant_violations": 0,
        "velu_coeff_checks": 0,
        "velu_coeff_violations": 0,
        "phi_map_checks": 0,
        "phi_map_violations": 0,
        "j_invariant_checks": 0,
        "j_invariant_violations": 0,
        "fricke_checks": 0,
        "fricke_violations": 0,
        "rational_configs_tested": 0,
        "rational_discriminant_j_checks": 0,
        "rational_fricke_checks": 0,
        "rational_violations": 0,
        "total_violations": 0,
    }
    for p in PRIMES:
        out["fields_tested"] += 1
        invp = inv_table(p)
        for b in range(1, p):
            sh = shape_mod(b, p)
            if sh == 0:
                continue
            out["configs_tested"] += 1
            A4 = (-5 * b * (b * b + 2 * b - 1)) % p
            A6 = (-b * (b ** 4 + 10 * b ** 3 - 5 * b * b +
                        15 * b - 1)) % p
            # Kernel points (all four).
            for x, y in ((0, 0), (b, b * b % p), (b, 0), (0, b)):
                out["kernel_point_checks"] += 1
                if not on_curveE(b, x, y, p):
                    out["kernel_point_violations"] += 1
            # Discriminants.
            out["discriminant_checks"] += 1
            _c4E, discE = invariants(p, (1 - b) % p, (-b) % p, (-b) % p,
                                     0, 0)
            _c4Ep, discEp = invariants(p, (1 - b) % p, (-b) % p, (-b) % p,
                                       A4, A6)
            expE = pow(b, 5, p) * sh % p
            expEp = b * pow(sh, 5, p) % p
            if (discE != expE or discEp != expEp or
                    discE == 0 or discEp == 0):
                out["discriminant_violations"] += 1
            # Velu sums/coefficients.
            vsum, wsum = velu_quantities_mod(b, p)
            out["velu_coeff_checks"] += 1
            exp_v = b * (b * b + 2 * b - 1) % p
            exp_w = b * b % p * (2 * b * b + b + 1) % p
            if (vsum != exp_v or wsum != exp_w or
                    A4 != (-5 * vsum) % p):
                out["velu_coeff_violations"] += 1
            if A6 != (-((1 - b) * (1 - b) - 4 * b) * vsum -
                      7 * wsum) % p:
                out["velu_coeff_violations"] += 1
            # Explicit Velu map on all affine points with x not in {0,b}.
            for x in range(p):
                if x == 0 or x == b:
                    continue
                for y in range(p):
                    if on_curveE(b, x, y, p):
                        out["phi_map_checks"] += 1
                        X, Y = phi_mod(b, x, y, p, invp)
                        if not on_curveEp(b, A4, A6, X, Y, p):
                            out["phi_map_violations"] += 1
            # Hauptmodul j identities.
            s = sh * invp[b] % p
            out["j_invariant_checks"] += 1
            jE_actual = div(pow(_c4E, 3, p), discE, p)
            jEp_actual = div(pow(_c4Ep, 3, p), discEp, p)
            j_ok = (jE_actual == j5_mod(s, p) and
                    jEp_actual == j5_ep_mod(s, p))
            if p != 5:
                j_ok = (j_ok and
                        jEp_actual == j5_mod(125 * invp[s] % p, p) and
                        j5_ep_mod(s, p) == j5_mod(125 * invp[s] % p, p))
            if not j_ok:
                out["j_invariant_violations"] += 1
            # Fricke requires 125 != 0 mod p (p != 5).
            if p != 5:
                out["fricke_checks"] += 1
                w = 125 * invp[s] % p
                if (125 * invp[w] % p != s or
                        j5_mod(w, p) != j5_ep_mod(s, p)):
                    out["fricke_violations"] += 1
    # Exact Q rational checks.
    for b in (Fraction(1, 2), Fraction(2), Fraction(3), Fraction(-1),
              Fraction(-2), Fraction(5), Fraction(7), Fraction(11, 3)):
        if b == 0 or b * b - 11 * b - 1 == 0:
            continue
        out["rational_configs_tested"] += 1
        a1 = 1 - b
        c4E, discE = fraction_invariants(a1, -b, -b, Fraction(0), Fraction(0))
        A4 = Fraction(-5) * b * (b * b + 2 * b - 1)
        A6 = -b * (b ** 4 + 10 * b ** 3 - 5 * b * b + 15 * b - 1)
        c4Ep, discEp = fraction_invariants(a1, -b, -b, A4, A6)
        D = b * b - 11 * b - 1
        out["rational_discriminant_j_checks"] += 1
        if (discE != b ** 5 * D or discEp != b * D ** 5 or
                discE == 0 or discEp == 0):
            out["rational_violations"] += 1
        s = D / b
        jE = c4E ** 3 / discE
        jEp = c4Ep ** 3 / discEp
        jE5 = (s * s + 10 * s + 5) ** 3 / s
        j5w = (((Fraction(125) / s) ** 2 + 10 * (Fraction(125) / s) + 5) ** 3
               / (Fraction(125) / s))
        jEp5 = (s * s + 250 * s + 3125) ** 3 / s ** 5
        if jE != jE5 or jEp != j5w or j5w != jEp5:
            out["rational_violations"] += 1
        out["rational_fricke_checks"] += 1
        w = Fraction(125) / s
        if Fraction(125) / w != s or jE5 != jEp5:
            # Also check the Fricke swap identity j5(w5(s))=jEp5.
            if Fraction(125) / w != s:
                out["rational_violations"] += 1
        if (((Fraction(125) / s) ** 2 + 10 * (Fraction(125) / s) + 5) ** 3
                / (Fraction(125) / s)) != jEp5:
            out["rational_violations"] += 1
    out["total_violations"] = (
        out["kernel_point_violations"] + out["discriminant_violations"] +
        out["velu_coeff_violations"] + out["phi_map_violations"] +
        out["j_invariant_violations"] + out["fricke_violations"] +
        out["rational_violations"])
    out["ok"] = bool(
        out["total_violations"] == 0
        and out["fields_tested"] > 0
        and out["configs_tested"] > 0
        and out["kernel_point_checks"] > 0
        and out["discriminant_checks"] > 0
        and out["velu_coeff_checks"] > 0
        and out["phi_map_checks"] > 0
        and out["j_invariant_checks"] > 0
        and out["fricke_checks"] > 0
        and out["rational_configs_tested"] == 8)
    print("T-11254 Tate 5-torsion Velu 5-isogeny / X_0(5) verifier")
    print(f"fields={out['fields_tested']} configs={out['configs_tested']} "
          f"kernel={out['kernel_point_checks']} disc={out['discriminant_checks']} "
          f"phi={out['phi_map_checks']} j={out['j_invariant_checks']} "
          f"fricke={out['fricke_checks']} "
          f"rational={out['rational_configs_tested']} "
          f"violations={out['total_violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
