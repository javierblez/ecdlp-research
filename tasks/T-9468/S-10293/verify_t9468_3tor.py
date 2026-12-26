#!/usr/bin/env python3
"""
T-9468 (ECDLP.R972J0.H2): x = 0 3-Torsion Doubling/Negation [2](0, y) = (0, -y) Verifier.

Pure-stdlib, deterministic (SEED=9468):
1. Across 5 primes p = 1 (mod 3) and 4 square curve parameters b in {1, 4, 9, 16} (20 curves,
   40 exact x=0 3-torsion points (0, +-sqrt(b))):
   - Verifies (0, y) on E_b, tangent slope lam = 0, [2](0, y) = (0, -y), unreduced [3](0, y) = O.
   - Verifies phi(0, y) = (0, y) (exact fixed point, G_6-orbit size 2).
   - Verifies Jacobian doubling (0, y, 1) -> (0, -8*y^4, 2*y) projects to (0, -y).
   - Verifies psi_3(0) = 0 and 3 | #E_b(F_p) via exact Legendre order count.
2. On secp256k1 (b = 7) and 5 prime-order j = 0 curves (p = 1 mod 3, prime r > 3):
   - Verifies b is a quadratic non-residue mod p (so no rational x = 0 3-torsion exists),
     consistent with prime order r > 3.

Emits flat, timing-free ECDLP_RESULT_JSON.
"""

import json
import math
import sys
import time

SEED = 9468
PRIMES = [103, 271, 523, 1009, 2029]
SQUARE_BS = [1, 4, 9, 16]

SECP_P = (1 << 256) - ((1 << 32) + 977)
SECP_B = 7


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
        lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, p: int):
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def find_cube_root(p: int) -> int:
    for g in range(2, p):
        w = pow(g, (p - 1) // 3, p)
        if w != 1 and (w * w + w + 1) % p == 0:
            return w
    raise RuntimeError("no cube root")


def curve_order(b: int, p: int) -> int:
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def main():
    t0 = time.perf_counter()
    violations = 0
    square_curves_checked = 0
    x0_points_checked = 0
    jac_checks = 0
    div3_order_checks = 0

    for p in PRIMES:
        assert p % 3 == 1
        w = find_cube_root(p)
        for b in SQUARE_BS:
            s = math.isqrt(b)
            assert s * s == b
            N = curve_order(b, p)
            if N % 3 != 0:
                violations += 1
            else:
                div3_order_checks += 1
            for y in (s % p, (-s) % p):
                P = (0, y)
                negP = (0, (-y) % p)
                # Curve membership, H2 doubling, unreduced [3]P = O, phi fixed point
                if (y * y - b) % p != 0:
                    violations += 1
                if ec_add(P, P, p) != negP:
                    violations += 1
                if ec_mul_unreduced(3, P, p) is not None:
                    violations += 1
                if ((w * P[0]) % p, P[1]) != P:
                    violations += 1
                # Jacobian doubling (0, y, 1) -> (0, -8*y^4, 2*y)
                X3 = 0
                Y3 = (-8 * pow(y, 4, p)) % p
                Z3 = (2 * y) % p
                if (Y3 * Y3 - (X3 ** 3 + b * pow(Z3, 6, p))) % p != 0:
                    violations += 1
                invZ = pow(Z3, -1, p)
                if ((X3 * invZ * invZ) % p, (Y3 * pow(invZ, 3, p)) % p) != negP:
                    violations += 1
                jac_checks += 1
                x0_points_checked += 1
            square_curves_checked += 1

    # Verify non-square b obstruction on secp256k1 (b = 7) and 5 small prime-order j = 0 curves
    secp_b_nonsquare = pow(SECP_B, (SECP_P - 1) // 2, SECP_P) == SECP_P - 1
    if not secp_b_nonsquare:
        violations += 1
    prime_order_nonsq_checks = 0
    for p in PRIMES:
        for b in range(2, 40):
            N = curve_order(b, p)
            # Check primality of N (small N <= 2200)
            if N > 3 and all(N % d != 0 for d in range(2, math.isqrt(N) + 1)):
                if pow(b, (p - 1) // 2, p) != p - 1:
                    violations += 1
                prime_order_nonsq_checks += 1
                break

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)
    print(f"T-9468 verifier: square_curves={square_curves_checked}, x0_pts={x0_points_checked}, jac={jac_checks}, 3|N={div3_order_checks}, prime_nonsq={prime_order_nonsq_checks}, secp_b_nonsq={secp_b_nonsquare}, violations={violations}")

    result = {
        "task": "T-9468",
        "seed": SEED,
        "square_curves_checked": square_curves_checked,
        "x0_points_checked": x0_points_checked,
        "jac_checks": jac_checks,
        "div3_order_checks": div3_order_checks,
        "prime_order_nonsq_checks": prime_order_nonsq_checks,
        "secp256k1_b_nonsquare": secp_b_nonsquare,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
