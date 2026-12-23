#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7532 (Semaev f3 identities on secp256k1 + test primes).

For secp256k1 (p = 2^256 - 2^32 - 977, b = 7, inline omega) and five
deterministic 24-bit primes p = 7 (mod 12) (hence p = 1 (mod 3), p = 3 (mod 4))
with j = 0 curves y^2 = x^3 + 3, verifies per curve:

  (a) f3(x(P1), x(P2), x(P1 + P2)) = 0 and
      f3(x(P1), x(P2), x(P1 - P2)) = 0 mod p for 1,000 deterministic pairs;
  (b) CM omega-equivariance f3(omega*x1, omega*x2, omega*x3)
      = omega*f3(x1,x2,x3) mod p for 1,000 deterministic triples;
  (c) doubling root x([2]P) = (x^4 - 8bx)/(4(x^3+b)) mod p for 1,000 points
      per curve, and discriminant Delta_{x3} = (4 y1 y2)^2 mod p on all pairs.

Emits one structured ECDLP_RESULT_JSON line.
"""
from __future__ import annotations

import hashlib
import json
import math
import random
import time

SECP_P = 2 ** 256 - 2 ** 32 - 977
SECP_B = 7
SECP_OMEGA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

TEST_PRIMES = [8388619, 8388691, 8388739, 8388763, 8388811]
TEST_B = 3
CHECKS_PER_CURVE = 1000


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


def ec_add(Pt, Qt, p: int):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def ec_neg(Pt, p: int):
    if Pt is None:
        return None
    return Pt[0], (-Pt[1]) % p


def sqrt_mod_p3(a: int, p: int):
    """Square root mod prime p with p = 3 (mod 4), or None."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    y = pow(a, (p + 1) // 4, p)
    assert y * y % p == a
    return y


def point_from_x(x: int, b: int, p: int):
    rhs = (x * x % p * x + b) % p
    y = sqrt_mod_p3(rhs, p)
    if y is None:
        return None
    return x, y


def f3(b: int, x1: int, x2: int, x3: int, p: int) -> int:
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
    e3 = (x1 * x2 % p) * x3 % p
    return (e2 * e2 - 4 * e1 * e3 - 4 * b * e1) % p


def cube_root_unity(p: int) -> int:
    g = 2
    while True:
        w = pow(g, (p - 1) // 3, p)
        if w != 1 and (w * w + w + 1) % p == 0:
            return w
        g += 1


def deterministic_rng(tag: str) -> random.Random:
    h = hashlib.sha256(tag.encode()).digest()
    return random.Random(int.from_bytes(h, "big"))


def audit_curve(name: str, p: int, b: int, omega: int):
    assert p % 3 == 1 and pow(omega, 3, p) == 1
    assert (omega * omega + omega + 1) % p == 0
    rng = deterministic_rng("ECDLP-R331-T7532-" + name)

    pairs_plus = 0
    pairs_minus = 0
    disc_ok = 0
    pairs_done = 0
    points_seen = []
    while pairs_done < CHECKS_PER_CURVE:
        x1 = rng.randrange(p)
        P1 = point_from_x(x1, b, p)
        if P1 is None:
            continue
        x2 = rng.randrange(p)
        P2 = point_from_x(x2, b, p)
        if P2 is None:
            continue
        if P1 == P2 or P1 == ec_neg(P2, p):
            continue
        Pplus = ec_add(P1, P2, p)
        Pminus = ec_add(P1, ec_neg(P2, p), p)
        if Pplus is None or Pminus is None:
            continue
        assert f3(b, P1[0], P2[0], Pplus[0], p) == 0
        pairs_plus += 1
        assert f3(b, P1[0], P2[0], Pminus[0], p) == 0
        pairs_minus += 1
        # Quadratic x3 discriminant identity.
        A = ((P1[0] - P2[0]) ** 2) % p
        B = (-4 * b - 2 * P1[0] ** 2 * P2[0] - 2 * P1[0] * P2[0] ** 2) % p
        C = (P1[0] ** 2 * P2[0] ** 2 - 4 * b * (P1[0] + P2[0])) % p
        disc = (B * B - 4 * A * C) % p
        sq = (4 * P1[1] * P2[1] % p) ** 2 % p
        assert disc == sq
        disc_ok += 1
        pairs_done += 1
        if len(points_seen) < 200:
            points_seen.append(P1)
            points_seen.append(P2)

    cm_ok = 0
    for _ in range(CHECKS_PER_CURVE):
        x1 = rng.randrange(p)
        x2 = rng.randrange(p)
        x3 = rng.randrange(p)
        lhs = f3(b, omega * x1 % p, omega * x2 % p, omega * x3 % p, p)
        rhs = omega * f3(b, x1, x2, x3, p) % p
        assert lhs == rhs
        cm_ok += 1

    double_ok = 0
    double_attempts = 0
    while double_ok < CHECKS_PER_CURVE:
        if len(points_seen) > 0 and double_attempts < len(points_seen):
            Pt = points_seen[double_attempts]
            double_attempts += 1
        else:
            x = rng.randrange(p)
            Pt = point_from_x(x, b, p)
            if Pt is None:
                continue
        x, y = Pt
        denom = 4 * (x ** 3 + b) % p
        if denom == 0:
            continue
        xform = (x ** 4 - 8 * b * x) % p * pow(denom, -1, p) % p
        D = ec_add(Pt, Pt, p)
        assert D is not None and D[0] == xform
        # x3 = x([2]P) is the double root of f3(b,x,x,z).
        assert f3(b, x, x, xform, p) == 0
        double_ok += 1

    return {
        "name": name,
        "p_hex": hex(p),
        "p_bits": p.bit_length(),
        "b": b,
        "omega_hex": hex(omega),
        "pairs_checked": pairs_done,
        "f3_vanishing_Pplus": pairs_plus,
        "f3_vanishing_Pminus": pairs_minus,
        "all_f3_vanishing": pairs_plus == pairs_minus == CHECKS_PER_CURVE,
        "cm_equivariance_checks": cm_ok,
        "all_cm_equivariance": cm_ok == CHECKS_PER_CURVE,
        "doubling_root_checks": double_ok,
        "all_doubling_roots": double_ok == CHECKS_PER_CURVE,
        "discriminant_checks": disc_ok,
        "all_discriminant_square": disc_ok == CHECKS_PER_CURVE,
    }


def main() -> None:
    t0 = time.time()
    assert SECP_P == 2 ** 256 - 2 ** 32 - 977
    assert SECP_P % 4 == 3 and SECP_P % 3 == 1
    assert all(p.bit_length() == 24 and p % 12 == 7 and is_prime64(p)
               for p in TEST_PRIMES)

    rows = []
    rows.append(audit_curve("secp256k1", SECP_P, SECP_B, SECP_OMEGA))
    for i, p in enumerate(TEST_PRIMES):
        w = cube_root_unity(p)
        rows.append(audit_curve(f"test24_{i}", p, TEST_B, w))

    total_pairs = sum(r["pairs_checked"] for r in rows)
    total_plus = sum(r["f3_vanishing_Pplus"] for r in rows)
    total_minus = sum(r["f3_vanishing_Pminus"] for r in rows)
    total_cm = sum(r["cm_equivariance_checks"] for r in rows)
    total_double = sum(r["doubling_root_checks"] for r in rows)
    total_disc = sum(r["discriminant_checks"] for r in rows)
    assert total_pairs == 6 * CHECKS_PER_CURVE
    assert total_plus == total_pairs and total_minus == total_pairs
    assert total_cm == total_pairs
    assert total_double == total_pairs
    assert total_disc == total_pairs
    assert all(
        r["all_f3_vanishing"] and r["all_cm_equivariance"] and
        r["all_doubling_roots"] and r["all_discriminant_square"]
        for r in rows
    )
    assert time.time() - t0 < 30.0

    result = {
        "ok": True,
        "curves_checked": len(rows),
        "checks_per_curve": CHECKS_PER_CURVE,
        "curve_reports": rows,
        "total_pairs_checked": total_pairs,
        "total_f3_Pplus_vanishing": total_plus,
        "total_f3_Pminus_vanishing": total_minus,
        "total_f3_vanishing_checks": total_plus + total_minus,
        "all_f3_vanishing_checks_pass": True,
        "total_cm_equivariance_checks": total_cm,
        "all_cm_equivariance_checks_pass": True,
        "total_doubling_root_checks": total_double,
        "all_doubling_root_checks_pass": True,
        "total_discriminant_checks": total_disc,
        "all_discriminant_equal_16y1sqy2sq": True,
        "per_curve_1000_checks_all_pass": True,
        "no_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
