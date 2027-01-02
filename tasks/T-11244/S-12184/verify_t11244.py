#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11244 (Tate 7-torsion).

Checks over F_p (primes p <= 43, including characteristic 5 and 7) and over Q:

  * b=d^3-d^2, c=d^2-d, shape=d^3-8d^2+5d+1;
  * exact discriminants:
      Delta(E_d)  = d^7 (d-1)^7 shape,
      Delta(E'_d) = d (d-1) shape^7;
  * kernel points (0,0), (b,bc), (c,b-c) lie on E_d;
  * Velu coefficients A4=-5v, A6=-((1-c)^2-4b)v-7w using the stated
    g_x, g_y, v_Q, u_Q sums;
  * explicit Velu 7-isogeny maps every affine point with
    x not in {0,b,c} into E'_d;
  * Hauptmodul s=shape/(d(d-1)) satisfies j(E_d)=jE_s(s) and
    j(E'_d)=jEp_s(s);
  * Fricke w7(s)=49/s is an involution swapping jE_s and jEp_s for p != 7
    (49 != 0 in F_p), skipped in characteristic 7 as documented.

Final stdout line: ECDLP_RESULT_JSON: <flat timing-free scalar JSON>.
"""
import json
from fractions import Fraction

PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)


def inv(a, p):
    return pow(a % p, p - 2, p)


def div(a, b, p):
    return (a % p) * inv(b, p) % p


def shape_mod(d, p):
    return (d ** 3 - 8 * d ** 2 + 5 * d + 1) % p


def b_mod(d, p):
    return (d ** 3 - d ** 2) % p


def c_mod(d, p):
    return (d ** 2 - d) % p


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


def jE_s_mod(s, p):
    return div((s * s + 13 * s + 49) % p *
               pow((s * s + 5 * s + 1) % p, 3, p), s, p)


def jEp_s_mod(s, p):
    return div((s * s + 13 * s + 49) % p *
               pow((s * s + 245 * s + 2401) % p, 3, p),
               pow(s, 7, p), p)


def on_curveE(b, c, x, y, p):
    return (y * y + (1 - c) * x * y - b * y -
            (x ** 3 - b * x * x)) % p == 0


def on_curveEp(b, c, A4, A6, X, Y, p):
    return (Y * Y + (1 - c) * X * Y - b * Y -
            (X ** 3 - b * X ** 2 + A4 * X + A6)) % p == 0


def gx_mod(b, c, qx, qy, p):
    return (3 * qx * qx - 2 * b * qx - (1 - c) * qy) % p


def gy_mod(b, c, qx, qy, p):
    return (-(2 * qy + (1 - c) * qx - b)) % p


def velu_quantities_mod(b, c, p):
    pts = ((0, 0), (b, b * c % p), (c, (b - c) % p))
    vsum = 0
    wsum = 0
    per = []
    for qx, qy in pts:
        gx = gx_mod(b, c, qx, qy, p)
        gy = gy_mod(b, c, qx, qy, p)
        vq = (2 * gx - (1 - c) * gy) % p
        uq = gy * gy % p
        vsum = (vsum + vq) % p
        wsum = (wsum + uq + qx * vq) % p
        per.append((qx, qy, gx, gy, vq, uq))
    return pts, per, vsum, wsum


def phi_mod(b, c, per, x, y, p, invp):
    X = x
    Y = y
    for (qx, qy, _gx, _gy, vq, uq) in per:
        dx = (x - qx) % p
        invdx = invp[dx]
        invdx2 = invdx * invdx % p
        invdx3 = invdx2 * invdx % p
        X = (X + vq * invdx + uq * invdx2) % p
        term = (uq * ((2 * y + (1 - c) * x - b) % p) % p * invdx3 +
                vq * (((1 - c) * dx + y - qy) % p) * invdx2 +
                ((1 - c) * uq - _gx * _gy) % p * invdx2) % p
        Y = (Y - term) % p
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
        "task": "T-11244",
        "fields_tested": 0,
        "char7_fricke_skipped": True,
        "configs_tested": 0,
        "discriminant_checks": 0,
        "discriminant_violations": 0,
        "velu_coeff_checks": 0,
        "velu_coeff_violations": 0,
        "kernel_point_checks": 0,
        "kernel_point_violations": 0,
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
    }
    for p in PRIMES:
        out["fields_tested"] += 1
        invp = inv_table(p)
        for d in range(p):
            if d == 0 or d == 1:
                continue
            sh = shape_mod(d, p)
            if sh == 0:
                continue
            out["configs_tested"] += 1
            b = b_mod(d, p)
            c = c_mod(d, p)
            out["discriminant_checks"] += 1
            _c4E, discE = invariants(p, 1 - c, -b, -b, 0, 0)
            A4 = (-5 * d * (d - 1) * (d * d - d + 1) *
                  (d ** 3 + 2 * d * d - 5 * d + 1)) % p
            A6 = (-d * (d - 1) * (d ** 9 + 9 * d ** 8 - 37 * d ** 7 +
                  70 * d ** 6 - 132 * d ** 5 + 211 * d ** 4 -
                  182 * d ** 3 + 76 * d ** 2 - 18 * d + 1)) % p
            _c4Ep, discEp = invariants(p, 1 - c, -b, -b, A4, A6)
            expE = pow(d, 7, p) * pow((d - 1) % p, 7, p) % p * sh % p
            expEp = d * ((d - 1) % p) % p * pow(sh, 7, p) % p
            if discE != expE or discEp != expEp or discE == 0 or discEp == 0:
                out["discriminant_violations"] += 1
            # Velu coefficients from general gx,gy,vQ,uQ sums.
            pts, per, vsum, wsum = velu_quantities_mod(b, c, p)
            out["velu_coeff_checks"] += 1
            if A4 != (-5 * vsum) % p or A6 != (
                    -(((1 - c) ** 2 - 4 * b) % p) * vsum - 7 * wsum) % p:
                out["velu_coeff_violations"] += 1
            # Kernel points on E.
            for qx, qy in pts:
                out["kernel_point_checks"] += 1
                if not on_curveE(b, c, qx, qy, p):
                    out["kernel_point_violations"] += 1
            # Velu map over all affine points with x avoiding 0,b,c.
            for x in range(p):
                if x == 0 or x == b or x == c:
                    continue
                for y in range(p):
                    if on_curveE(b, c, x, y, p):
                        out["phi_map_checks"] += 1
                        X, Y = phi_mod(b, c, per, x, y, p, invp)
                        if not on_curveEp(b, c, A4, A6, X, Y, p):
                            out["phi_map_violations"] += 1
            # j invariants via Hauptmodul.
            s = sh * invp[(d * (d - 1)) % p] % p
            out["j_invariant_checks"] += 1
            jE_actual = div(pow(_c4E, 3, p), discE, p)
            jEp_actual = div(pow(_c4Ep, 3, p), discEp, p)
            if (jE_actual != jE_s_mod(s, p) or
                    jEp_actual != jEp_s_mod(s, p)):
                out["j_invariant_violations"] += 1
            # Fricke: requires 49 != 0 mod p (skip p=7).
            if p != 7:
                out["fricke_checks"] += 1
                w = 49 * invp[s] % p
                if (49 * invp[w] % p != s or
                        jE_s_mod(w, p) != jEp_s_mod(s, p) or
                        jEp_s_mod(w, p) != jE_s_mod(s, p)):
                    out["fricke_violations"] += 1
    # Exact Q rational checks.
    for d in (-4, -3, -2, -1, 2, 3, 4, 5):
        sh = d ** 3 - 8 * d ** 2 + 5 * d + 1
        if sh == 0:
            continue
        out["rational_configs_tested"] += 1
        b = Fraction(d ** 3 - d ** 2)
        c = Fraction(d ** 2 - d)
        a1 = 1 - c
        _c4E, discE = fraction_invariants(a1, -b, -b, Fraction(0), Fraction(0))
        A4 = Fraction(-5 * d * (d - 1) * (d * d - d + 1) *
                      (d ** 3 + 2 * d * d - 5 * d + 1))
        A6 = Fraction(-d * (d - 1) * (
            d ** 9 + 9 * d ** 8 - 37 * d ** 7 + 70 * d ** 6 -
            132 * d ** 5 + 211 * d ** 4 - 182 * d ** 3 + 76 * d ** 2 -
            18 * d + 1))
        _c4Ep, discEp = fraction_invariants(a1, -b, -b, A4, A6)
        out["rational_discriminant_j_checks"] += 1
        if (discE != Fraction(d ** 7 * (d - 1) ** 7 * sh) or
                discEp != Fraction(d * (d - 1) * sh ** 7)):
            out["rational_violations"] += 1
        s = Fraction(sh, d * (d - 1))
        jE = _c4E ** 3 / discE
        jEp = _c4Ep ** 3 / discEp
        jEf = ((s * s + 13 * s + 49) * (s * s + 5 * s + 1) ** 3) / s
        jEpf = ((s * s + 13 * s + 49) * (s * s + 245 * s + 2401) ** 3) / s ** 7
        if jE != jEf or jEp != jEpf:
            out["rational_violations"] += 1
        out["rational_fricke_checks"] += 1
        w = Fraction(49, 1) / s
        if (Fraction(49, 1) / w != s or
                ((w * w + 13 * w + 49) * (w * w + 5 * w + 1) ** 3) / w != jEpf or
                ((w * w + 13 * w + 49) * (w * w + 245 * w + 2401) ** 3) / w ** 7 != jEf):
            out["rational_violations"] += 1
    out["total_violations"] = (
        out["discriminant_violations"] + out["velu_coeff_violations"] +
        out["kernel_point_violations"] + out["phi_map_violations"] +
        out["j_invariant_violations"] + out["fricke_violations"] +
        out["rational_violations"])
    out["ok"] = bool(out["total_violations"] == 0 and out["fields_tested"] > 0
                     and out["configs_tested"] > 0
                     and out["phi_map_checks"] > 0
                     and out["fricke_checks"] > 0)
    print("T-11244 Tate 7-torsion Velu 7-isogeny / X_0(7) verifier")
    print(f"fields={out['fields_tested']} configs={out['configs_tested']} "
          f"disc={out['discriminant_checks']} phi={out['phi_map_checks']} "
          f"j={out['j_invariant_checks']} fricke={out['fricke_checks']} "
          f"rational={out['rational_configs_tested']} "
          f"violations={out['total_violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
