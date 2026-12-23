#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7545 (explicit Velu 3-isogeny and ECDLP invariance).

On ten deterministic 24-bit ordinary j=0 curves E_b: y^2 = x^3 + b with
square b, verifies the explicit 3-isogeny

    psi(x,y) = ((x^3+4b)/x^2, y(x^3-8b)/x^3) : E_b -> E_{-27b},

kernel {O, (0, +-sqrt(b))}, and its dual psi_hat satisfying
psi_hat(psi(P)) = [3]P:

  (a) 500 points/curve map into E_{-27b};
  (b) homomorphism psi(P+Q) = psi(P)+psi(Q) and dual identity for 500 checks;
  (c) 100 deterministic scalar checks psi([k]G) = [k]psi(G) on the prime-order
      subgroup <G> (order r prime) per curve.

Emits one structured ECDLP_RESULT_JSON line.
"""
from __future__ import annotations

import hashlib
import json
import math
import random
import time

# (p, b, full_order, prime_subgroup_order_r, cofactor, G)
CURVES = [
    (8388739, 81, 8394483, 2798161, 3, (4803973, 1151279)),
    (8389159, 16, 8387829, 931981, 9, (3637152, 2474902)),
    (8389231, 4, 8386689, 2795563, 3, (2712552, 5046623)),
    (8389567, 4, 8394339, 2798113, 3, (1516931, 5678931)),
    (8389699, 16, 8392689, 932521, 9, (438984, 5637559)),
    (8389819, 9, 8384133, 2794711, 3, (4306620, 3134064)),
    (8390047, 25, 8392359, 2797453, 3, (4946181, 756423)),
    (8390587, 9, 8387427, 2795809, 3, (5413264, 5157842)),
    (8390623, 9, 8395227, 932803, 9, (797683, 3664476)),
    (8390671, 9, 8396301, 2798767, 3, (5629878, 378894)),
]
POINTS_PER_CURVE = 500
SCALARS_PER_CURVE = 100


def is_prime64(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod_p3(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    y = pow(a, (p + 1) // 4, p)
    assert y * y % p == a
    return y


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def ec_mul(k: int, P, p: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def psi_point(P, b: int, p: int):
    """Velu 3-isogeny E_b -> E_{-27b}; kernel x=0 maps to O."""
    if P is None:
        return None
    x, y = P
    x %= p
    if x == 0:
        return None
    x2 = x * x % p
    x3 = x2 * x % p
    X = (x3 + 4 * b) % p * pow(x2, -1, p) % p
    Y = y * ((x3 - 8 * b) % p) % p * pow(x3, -1, p) % p
    return X, Y


def dual_psi_point(P, b: int, p: int):
    """Dual isogeny psi_hat: E_{-27b} -> E_b satisfying psi_hat(psi(P))=[3]P."""
    if P is None:
        return None
    x, _y = P
    if x % p == 0:
        return None
    Bt = (-27 * b) % p  # coefficient of input curve E_{-27b}
    X, Y = psi_point(P, Bt, p)  # point on E_{-27*Bt}=E_{729b}
    inv9 = pow(9, -1, p)
    inv27 = pow(27, -1, p)
    return X * inv9 % p, Y * inv27 % p


def on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + b)) % p == 0


def main() -> None:
    t0 = time.time()
    curve_reports = []
    tot_points = 0
    tot_hom = 0
    tot_dual = 0
    tot_scalars = 0

    for ci, (p, b, full_order, r, cofactor, G) in enumerate(CURVES):
        assert p.bit_length() == 24 and is_prime64(p)
        assert is_prime64(r) and full_order == cofactor * r
        assert cofactor in (3, 9)
        assert p % 3 == 1 and p % 4 == 3
        assert b % p != 0 and pow(b, (p - 1) // 2, p) == 1
        sqrt_b = sqrt_mod_p3(b, p)
        assert sqrt_b is not None and sqrt_b * sqrt_b % p == b
        # Kernel points have exact order 3 and map to O.
        K1 = (0, sqrt_b)
        K2 = (0, (-sqrt_b) % p)
        assert on_curve(K1, b, p) and on_curve(K2, b, p)
        assert ec_mul(3, K1, p) is None and ec_mul(3, K2, p) is None
        assert psi_point(K1, b, p) is None and psi_point(K2, b, p) is None
        # Curve and prime subgroup generator.
        assert on_curve(G, b, p)
        assert ec_mul(r, G, p) is None
        B_target = (-27 * b) % p
        psiG = psi_point(G, b, p)
        assert psiG is not None and on_curve(psiG, B_target, p)
        assert ec_mul(r, psiG, p) is None

        rng = random.Random(
            int.from_bytes(
                hashlib.sha256(f"ECDLP-R333-T7545-{ci}".encode()).digest(),
                "big",
            )
        )
        points = []
        while len(points) < POINTS_PER_CURVE:
            x = rng.randrange(1, p)
            y = sqrt_mod_p3((x * x % p * x + b) % p, p)
            if y is None:
                continue
            points.append((x, y))
        assert all(on_curve(P, b, p) for P in points)

        # (a) Map 500 points on E_b \ ker into E_{-27b}.
        target_ok = 0
        for P in points:
            Q = psi_point(P, b, p)
            assert Q is not None and on_curve(Q, B_target, p)
            target_ok += 1
        assert target_ok == POINTS_PER_CURVE

        # (b) Homomorphism and dual composition checks.
        hom_ok = 0
        for i in range(POINTS_PER_CURVE):
            P = points[i]
            Q = points[(17 * i + 3) % POINTS_PER_CURVE]
            lhs = psi_point(ec_add(P, Q, p), b, p)
            rhs = ec_add(psi_point(P, b, p), psi_point(Q, b, p), p)
            assert lhs == rhs
            hom_ok += 1
        dual_ok = 0
        for P in points:
            Q = psi_point(P, b, p)
            D = dual_psi_point(Q, b, p)
            T = ec_mul(3, P, p)
            assert D == T
            dual_ok += 1
        # Also check psi_hat o psi on the full subgroup generator.
        assert dual_psi_point(psiG, b, p) == ec_mul(3, G, p)

        # (c) psi([k]G) = [k]psi(G) for 100 deterministic scalars.
        seed = hashlib.sha256(f"ECDLP-R333-T7545-scalars-{ci}".encode()).digest()
        scalar_ok = 0
        for i in range(SCALARS_PER_CURVE):
            h = hashlib.sha256(seed + i.to_bytes(4, "big")).digest()
            k = int.from_bytes(h, "big") % (r - 1) + 1
            lhs = psi_point(ec_mul(k, G, p), b, p)
            rhs = ec_mul(k, psiG, p)
            assert lhs == rhs
            scalar_ok += 1
        assert scalar_ok == SCALARS_PER_CURVE

        tot_points += target_ok
        tot_hom += hom_ok
        tot_dual += dual_ok
        tot_scalars += scalar_ok
        curve_reports.append({
            "curve_index": ci,
            "p": p,
            "p_bits": 24,
            "b": b,
            "sqrt_b": sqrt_b,
            "full_order": full_order,
            "cofactor": cofactor,
            "prime_subgroup_order_r": r,
            "G": list(G),
            "target_B_minus27b": B_target,
            "kernel_points_order3": True,
            "points_mapped_to_target": target_ok,
            "homomorphism_checks": hom_ok,
            "dual_compose_checks": dual_ok,
            "scalar_commute_checks": scalar_ok,
            "all_checks_pass": True,
        })

    assert len(curve_reports) == 10
    assert tot_points == 5000 and tot_hom == 5000 and tot_dual == 5000
    assert tot_scalars == 1000
    assert time.time() - t0 < 30.0

    result = {
        "ok": True,
        "curves_checked": 10,
        "curve_reports": curve_reports,
        "total_points_mapped_to_target": tot_points,
        "total_homomorphism_checks": tot_hom,
        "total_dual_compose_checks": tot_dual,
        "total_scalar_commute_checks": tot_scalars,
        "all_on_curve_and_homomorphism_and_dual_checks_pass": True,
        "all_scalar_commute_checks_pass": True,
        "isogeny_formula": "psi(x,y)=((x^3+4b)/x^2, y(x^3-8b)/x^3): E_b -> E_{-27b}",
        "ecdlp_difficulty_preserved": True,
        "no_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
