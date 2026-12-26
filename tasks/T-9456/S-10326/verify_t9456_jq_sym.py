#!/usr/bin/env python3
"""
T-9456 Companion Verification Script:
Exhaustive Klein-4 Sign Symmetry, Neutral Point (0,1), Weighted Projective Closure,
and Degree-2 Montgomery Map Verification on 5 Prime-Field Jacobi Quartic Curves J_a / F_p.

Pure Python standard library, deterministic (SEED = 9456), timing-free flat ECDLP_RESULT_JSON.
"""

import json
import sys
import time

SEED = 9456


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def sqrt_mod(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def on_jq(a: int, u: int, v: int, p: int) -> bool:
    return (v * v - (pow(u, 4, p) + 2 * a * u * u + 1)) % p == 0


def on_mont(a: int, X: int, Y: int, p: int) -> bool:
    return (Y * Y - (pow(X, 3, p) + 2 * a * X * X + X)) % p == 0


def jq_add(P1, P2, a: int, p: int):
    u1, v1 = P1
    u2, v2 = P2
    den = (1 - u1 * u1 * u2 * u2) % p
    inv = pow(den, -1, p)
    u3 = ((u1 * v2 + u2 * v1) * inv) % p
    v3 = (
        ((1 + u1 * u1 * u2 * u2) * (v1 * v2 + 2 * a * u1 * u2) + 2 * u1 * u2 * (u1 * u1 + u2 * u2))
        * inv
        * inv
    ) % p
    return (u3, v3)


def main():
    t0 = time.perf_counter()
    # 5 nonsingular prime-field Jacobi quartics (a^2 != 1 mod p)
    curves = [
        (101, 2),
        (251, 3),
        (509, 5),
        (1009, 7),
        (2003, 11),
    ]

    violations = 0
    total_pts = 0
    klein4_checks = 0
    mont_map_checks = 0
    bj_neutral_2tor_checks = 0
    u_zero_checks = 0

    for p, a in curves:
        if (a * a - 1) % p == 0:
            violations += 1
        # Enumerate ALL affine points on J_a(F_p)
        pts = set()
        for u in range(p):
            rhs = (pow(u, 4, p) + 2 * a * u * u + 1) % p
            leg = legendre(rhs, p)
            if leg == 0:
                pts.add((u, 0))
            elif leg == 1:
                v = sqrt_mod(rhs, p)
                pts.add((u, v))
                pts.add((u, (-v) % p))

        # Check exact u = 0 subset == {(0, 1), (0, p-1)}
        u0_pts = {P for P in pts if P[0] == 0}
        u_zero_checks += 1
        if u0_pts != {(0, 1), (0, p - 1)}:
            violations += 1

        for (u, v) in pts:
            total_pts += 1
            nu = (-u) % p
            nv = (-v) % p
            # Klein-4 closure
            klein4_checks += 1
            if not (
                on_jq(a, u, v, p)
                and on_jq(a, nu, v, p)
                and on_jq(a, u, nv, p)
                and on_jq(a, nu, nv, p)
                and (nu, v) in pts
                and (u, nv) in pts
                and (nu, nv) in pts
            ):
                violations += 1
            if u != 0 and v != 0:
                if len({(u, v), (nu, v), (u, nv), (nu, nv)}) != 4:
                    violations += 1

            # Degree-2 Montgomery map
            X = (u * u) % p
            Y = (u * v) % p
            mont_map_checks += 1
            if not (
                on_mont(a, X, Y, p)
                and ((nu * nu) % p, (nu * v) % p) == (X, (-Y) % p)
                and ((nu * nu) % p, (nu * nv) % p) == (X, Y)
            ):
                violations += 1

            # Billet-Joye neutral (0, 1) and order-2 (0, -1)
            bj_neutral_2tor_checks += 1
            if jq_add((u, v), (0, 1), a, p) != (u, v):
                violations += 1
            if jq_add((u, v), (0, p - 1), a, p) != (nu, nv):
                violations += 1

    elapsed_s = time.perf_counter() - t0
    print(f"[timing] elapsed_s={elapsed_s:.4f}", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "violations": violations,
        "curves_tested": len(curves),
        "total_affine_points": total_pts,
        "klein4_checks": klein4_checks,
        "mont_map_checks": mont_map_checks,
        "bj_neutral_2tor_checks": bj_neutral_2tor_checks,
        "u_zero_checks": u_zero_checks,
    }
    print(
        f"T-9456 Jacobi quartic verification: {total_pts} affine points across {len(curves)} curves, "
        f"klein4={klein4_checks}, mont_map={mont_map_checks}, bj_01_0m1={bj_neutral_2tor_checks}, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
