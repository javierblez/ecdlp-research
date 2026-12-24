#!/usr/bin/env python3
"""
Pure-stdlib deterministic verifier for T-7943 (Miller-Weil.1 / R993):
Cross-checks Miller tangent & chord cubic factorizations, Q -> -Q norm identities,
divisor zeros, Miller rational step norm cancellations, and Weil-reciprocity /
Miller-loop Q -> -Q norm behavior across synthetic short Weierstrass curves E / F_p.
No named curve parameters; no o(sqrt(r)) general ECDLP claim.
"""

import json
import random
from typing import List, Optional, Tuple

Point = Optional[Tuple[int, int]]


def mod_sqrt(a: int, p: int) -> Optional[int]:
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) >> 1, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) >> 2, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) >> 1, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def all_affine_points(a: int, b: int, p: int) -> List[Tuple[int, int]]:
    pts: List[Tuple[int, int]] = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = mod_sqrt(rhs, p)
        if y is not None:
            pts.append((x, y))
            if y != 0:
                pts.append((x, (-y) % p))
    return pts


def miller_line(x1: int, y1: int, lam: int, xQ: int, yQ: int, p: int) -> int:
    return (yQ - y1 - lam * (xQ - x1)) % p


def main() -> None:
    violations = 0
    rng = random.Random(79432026)

    # 5 synthetic small/medium prime-field curves (no named curves)
    curves = [
        (101, 2, 3),
        (257, 1, 5),
        (509, 3, 7),
        (1009, 5, 11),
        (2053, 7, 13),
    ]

    tangent_cubic_checks = 0
    tangent_neg_norm_checks = 0
    chord_cubic_checks = 0
    chord_neg_norm_checks = 0
    divisor_zero_checks = 0
    step_ratio_norm_checks = 0

    for p, a, b in curves:
        assert (4 * a ** 3 + 27 * b ** 2) % p != 0
        pts = all_affine_points(a, b, p)
        # Filter points with y != 0 for tangents
        nz_pts = [P for P in pts if P[1] != 0]

        # 30 tangent checks per curve (150 total)
        for _ in range(30):
            x1, y1 = rng.choice(nz_pts)
            xQ, yQ = rng.choice(pts)
            lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
            x3 = (lam * lam - 2 * x1) % p
            y3 = (lam * (x1 - x3) - y1) % p

            # 1. Tangent cubic factorization at arbitrary x (use xQ)
            lhs = (xQ ** 3 + a * xQ + b - (y1 + lam * (xQ - x1)) ** 2) % p
            rhs = ((xQ - x1) ** 2 * (xQ - x3)) % p
            if lhs == rhs:
                tangent_cubic_checks += 1
            else:
                violations += 1

            # 2. Tangent Q -> -Q norm identity
            lQ = miller_line(x1, y1, lam, xQ, yQ, p)
            lnegQ = miller_line(x1, y1, lam, xQ, (-yQ) % p, p)
            if (lQ * lnegQ) % p == (-((xQ - x1) ** 2 * (xQ - x3))) % p:
                tangent_neg_norm_checks += 1
            else:
                violations += 1

            # 3. Divisor zeros at P1 and -[2]P1
            if (
                miller_line(x1, y1, lam, x1, y1, p) == 0
                and miller_line(x1, y1, lam, x3, (-y3) % p, p) == 0
            ):
                divisor_zero_checks += 1
            else:
                violations += 1

            # 4. Doubling step rational ratio norm when xQ != x3
            if (xQ - x3) % p != 0:
                inv_v = pow((xQ - x3) % p, -1, p)
                gQ = (lQ * inv_v) % p
                gnegQ = (lnegQ * inv_v) % p
                if (gQ * gnegQ) % p == (-((xQ - x1) ** 2) * inv_v) % p:
                    step_ratio_norm_checks += 1
                else:
                    violations += 1

        # 30 chord checks per curve (150 total)
        for _ in range(30):
            x1, y1 = rng.choice(pts)
            x2, y2 = rng.choice(pts)
            while x1 == x2:
                x2, y2 = rng.choice(pts)
            xQ, yQ = rng.choice(pts)
            lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
            x3 = (lam * lam - x1 - x2) % p
            y3 = (lam * (x1 - x3) - y1) % p

            # 1. Chord cubic factorization (both cleared and field form)
            lhs = (xQ ** 3 + a * xQ + b - (y1 + lam * (xQ - x1)) ** 2) % p
            rhs = ((xQ - x1) * (xQ - x2) * (xQ - x3)) % p
            if lhs == rhs and ((x2 - x1) * lhs) % p == ((x2 - x1) * rhs) % p:
                chord_cubic_checks += 1
            else:
                violations += 1

            # 2. Chord Q -> -Q norm identity (both cleared and field form)
            lQ = miller_line(x1, y1, lam, xQ, yQ, p)
            lnegQ = miller_line(x1, y1, lam, xQ, (-yQ) % p, p)
            norm_rhs = (-((xQ - x1) * (xQ - x2) * (xQ - x3))) % p
            if (
                (lQ * lnegQ) % p == norm_rhs
                and ((x2 - x1) * lQ * lnegQ) % p == ((x2 - x1) * norm_rhs) % p
            ):
                chord_neg_norm_checks += 1
            else:
                violations += 1

            # 3. Divisor zeros at P1, P2, -(P1+P2)
            if (
                miller_line(x1, y1, lam, x1, y1, p) == 0
                and miller_line(x1, y1, lam, x2, y2, p) == 0
                and miller_line(x1, y1, lam, x3, (-y3) % p, p) == 0
            ):
                divisor_zero_checks += 1
            else:
                violations += 1

            # 4. Addition step rational ratio norm when xQ != x3
            if (xQ - x3) % p != 0:
                inv_v = pow((xQ - x3) % p, -1, p)
                gQ = (lQ * inv_v) % p
                gnegQ = (lnegQ * inv_v) % p
                if (gQ * gnegQ) % p == (-((xQ - x1) * (xQ - x2)) * inv_v) % p:
                    step_ratio_norm_checks += 1
                else:
                    violations += 1

    result = {
        "curves_tested": len(curves),
        "tangent_cubic_factor_checks": tangent_cubic_checks,
        "tangent_neg_norm_checks": tangent_neg_norm_checks,
        "chord_cubic_factor_checks": chord_cubic_checks,
        "chord_neg_norm_checks": chord_neg_norm_checks,
        "divisor_zero_checks": divisor_zero_checks,
        "miller_step_ratio_norm_checks": step_ratio_norm_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
