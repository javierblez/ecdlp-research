#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7702: x^3-certificate bijection on j=0 curves.

Verifies across 6 prime-order j=0 curves E_b: y^2 = x^3 + b over F_p (p = 1 mod 6, r > 3 prime):
  1. b is a non-square and -b is a non-cube in F_p (so x != 0 and y != 0 for all affine points).
  2. Certificate map u = x^3 is invariant across every mu6-orbit (6 points) and injective on orbits.
  3. Exact bijection with U = {u in F_p : u != 0, u+b != 0, u^((p-1)/3)=1, (u+b)^((p-1)/2)=1}.
  4. Exact cardinality |U| = (r - 1) // 6, |U| + 1 = (r + 5) // 6, and every fiber over u in U
     has size exactly 6.

Scope: folded-rho state-space bijection (sqrt(6) constant factor); no o(sqrt(r)) ECDLP claim.
"""

import json


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == d:
            return True
        if n % d == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def find_cube_root(p: int) -> int:
    for g in range(2, p):
        c = pow(g, (p - 1) // 3, p)
        if c != 1 and (c * c + c + 1) % p == 0:
            return c
    raise RuntimeError(f"No cube root mod {p}")


def find_curves():
    curves = []
    for p in range(31, 400):
        if not (is_prime(p) and p % 6 == 1):
            continue
        for b in range(1, 20):
            pts = []
            for x in range(p):
                rhs = (pow(x, 3, p) + b) % p
                if rhs == 0:
                    pts.append((x, 0))
                elif pow(rhs, (p - 1) // 2, p) == 1:
                    for y in range(1, (p + 1) // 2):
                        if (y * y) % p == rhs:
                            pts.append((x, y))
                            pts.append((x, p - y))
                            break
            r = len(pts) + 1
            if r > 3 and is_prime(r):
                curves.append((p, b, r, pts))
                break
        if len(curves) == 6:
            break
    return curves


def main() -> None:
    curves = find_curves()
    total_affine_pts = 0
    total_cert_size = 0
    total_size6_fibers = 0
    violations = 0

    for p, b, r, pts in curves:
        beta = find_cube_root(p)
        # Check b non-square and -b non-cube
        if pow(b, (p - 1) // 2, p) == 1:
            violations += 1
        if pow((-b) % p, (p - 1) // 3, p) == 1:
            violations += 1

        # Build U via Euler cubic + quadratic criteria
        U_euler = {
            u
            for u in range(1, p)
            if (u + b) % p != 0
            and pow(u, (p - 1) // 3, p) == 1
            and pow((u + b) % p, (p - 1) // 2, p) == 1
        }
        # Build U via direct definition
        cubes = {pow(x, 3, p) for x in range(p)}
        nz_squares = {pow(y, 2, p) for y in range(1, p)}
        U_def = {u for u in range(p) if u in cubes and (u + b) % p in nz_squares}
        if U_euler != U_def or 0 in U_def:
            violations += 1

        # Group affine points by certificate u = x^3
        fibers = {}
        for x, y in pts:
            if x == 0 or y == 0:
                violations += 1
            u = pow(x, 3, p)
            fibers.setdefault(u, set()).add((x, y))

        if set(fibers.keys()) != U_def:
            violations += 1
        if len(U_def) != (r - 1) // 6 or len(U_def) + 1 != (r + 5) // 6:
            violations += 1

        for u, fib in fibers.items():
            if len(fib) != 6:
                violations += 1
            else:
                total_size6_fibers += 1
            # Verify fiber equals exact mu6-orbit of any representative
            x0, y0 = next(iter(fib))
            orb = {((pow(beta, k, p) * x0) % p, (s * y0) % p) for k in range(3) for s in (1, -1)}
            if orb != fib:
                violations += 1

        total_affine_pts += len(pts)
        total_cert_size += len(U_def)

    result = {
        "curves_tested": len(curves),
        "ok": violations == 0,
        "total_affine_pts": total_affine_pts,
        "total_cert_size": total_cert_size,
        "total_size6_fibers": total_size6_fibers,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
