#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11183 (Velu 2-isogeny).

Checks over several finite fields F_p (p>3):
  * codomain nonsingularity conditions b' = a^2-4b != 0 and
    (a')^2 - 4b' = 16b != 0;
  * phi maps every E_{a,b} point with x != 0 to E'_{a',b'};
  * dual phi maps every E'_{a',b'} point with X != 0 to E_{a,b};
  * for every E point with x != 0 and y != 0, dual(phi(P)) equals the
    affine doubling formula [2]P;
  * the level-2 modular polynomial identity Phi_2(j(E),j(E')) = 0 holds
    over finite fields and exactly over Q (Fraction arithmetic).

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
from fractions import Fraction

PRIMES = (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
AB_CANDIDATES = ((1, 1), (1, 2), (2, 1), (3, 2), (2, 3), (5, 1), (1, 3))


def inv(a, p):
    return pow(a % p, p - 2, p)


def div(a, b, p):
    return (a % p) * inv(b, p) % p


def curveE(a, b, x, y, p):
    return (y * y - x * (x * x + a * x + b)) % p == 0


def curveEp(a, b, X, Y, p):
    ap = -2 * a
    bp = a * a - 4 * b
    return (Y * Y - X * (X * X + ap * X + bp)) % p == 0


def phiX(x, y, p):
    return div(y * y, x * x, p)


def phiY(b, x, y, p):
    return div(y * (x * x - b), x * x, p)


def dualX(X, Y, p):
    return div(Y * Y, 4 * X * X, p)


def dualY(a, b, X, Y, p):
    return div(Y * (X * X - (a * a - 4 * b)), 8 * X * X, p)


def double_formula(a, b, x, y, p):
    lam = div(3 * x * x + 2 * a * x + b, 2 * y, p)
    x2 = (lam * lam - a - 2 * x) % p
    y2 = (lam * (x - x2) - y) % p
    return x2, y2


def j_inv_mod(a, b, p):
    d = (a * a - 4 * b) % p
    den = b * b % p * d % p
    num = 256 * pow((a * a - 3 * b) % p, 3, p) % p
    return div(num, den, p)


def phi2_mod(X, Y, p):
    val = (pow(X, 3, p) + pow(Y, 3, p) - X * X * Y * Y
           + 1488 * (X * X * Y + X * Y * Y)
           - 162000 * (X * X + Y * Y)
           + 40773375 * X * Y
           + 8748000000 * (X + Y)
           - 157464000000000) % p
    return val


def j_inv_q(a, b):
    return Fraction(256) * (a * a - 3 * b) ** 3 / (
        b * b * (a * a - 4 * b))


def phi2_q(X, Y):
    return (X ** 3 + Y ** 3 - X ** 2 * Y ** 2
            + 1488 * (X ** 2 * Y + X * Y ** 2)
            - 162000 * (X ** 2 + Y ** 2)
            + 40773375 * X * Y
            + 8748000000 * (X + Y)
            - 157464000000000)


def main():
    fields = set()
    configs = 0
    nonsing = phi_c = dual_c = double_c = mod_c = 0
    pts_E = pts_Ep = 0
    violations = 0
    for p in PRIMES:
        fields.add(p)
        for a, b in AB_CANDIDATES:
            a %= p
            b %= p
            if b == 0 or (a * a - 4 * b) % p == 0:
                continue
            configs += 1
            bp = (a * a - 4 * b) % p
            ap = (-2 * a) % p
            nonsing += 1
            if bp == 0 or (ap * ap - 4 * bp - 16 * b) % p != 0 or (16 * b) % p == 0:
                violations += 1
            Epts = []
            for x in range(p):
                for y in range(p):
                    if curveE(a, b, x, y, p):
                        Epts.append((x, y))
            Eppts = []
            for X in range(p):
                for Y in range(p):
                    if curveEp(a, b, X, Y, p):
                        Eppts.append((X, Y))
            pts_E += len(Epts)
            pts_Ep += len(Eppts)
            for x, y in Epts:
                if x % p == 0:
                    continue
                X = phiX(x, y, p)
                Y = phiY(b, x, y, p)
                phi_c += 1
                if not curveEp(a, b, X, Y, p):
                    violations += 1
                if y % p != 0:
                    xh = dualX(X, Y, p)
                    yh = dualY(a, b, X, Y, p)
                    dx, dy = double_formula(a, b, x, y, p)
                    double_c += 1
                    if (xh, yh) != (dx, dy):
                        violations += 1
                    if not curveE(a, b, dx, dy, p):
                        violations += 1
            for X, Y in Eppts:
                if X % p == 0:
                    continue
                xh = dualX(X, Y, p)
                yh = dualY(a, b, X, Y, p)
                dual_c += 1
                if not curveE(a, b, xh, yh, p):
                    violations += 1
            jX = j_inv_mod(a, b, p)
            jY = j_inv_mod(ap, bp, p)
            mod_c += 1
            if phi2_mod(jX, jY, p) != 0:
                violations += 1
    rational_c = 0
    for a in range(-4, 5):
        for b in range(-3, 4):
            if b == 0 or a * a - 4 * b == 0:
                continue
            need_bp = a * a - 4 * b
            if need_bp == 0 or (-2 * a) ** 2 - 4 * need_bp == 0:
                continue
            jX = j_inv_q(a, b)
            jY = j_inv_q(-2 * a, a * a - 4 * b)
            rational_c += 1
            if phi2_q(jX, jY) != 0:
                violations += 1
    out = {
        "task": "T-11183",
        "ok": violations == 0,
        "fields_tested": len(fields),
        "configs_tested": configs,
        "nonsingularity_checks": nonsing,
        "points_E_enumerated": pts_E,
        "points_Ep_enumerated": pts_Ep,
        "phi_map_checks": phi_c,
        "dual_map_checks": dual_c,
        "doubling_composition_checks": double_c,
        "modular_identity_field_checks": mod_c,
        "modular_identity_rational_checks": rational_c,
        "violations": violations,
    }
    print("T-11183 Velu 2-isogeny and level-2 modular polynomial verifier")
    print(f"fields={len(fields)} configs={configs} phi={phi_c} "
          f"dual={dual_c} double={double_c} mod_field={mod_c} "
          f"mod_Q={rational_c} violations={violations} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
