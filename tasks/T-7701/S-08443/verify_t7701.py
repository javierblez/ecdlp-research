#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7701: mu6 automorphism orbit census on j=0 curves.

Verifies on synthetic prime-order j=0 curves E: y^2 = x^3 + b over F_p (p = 1 mod 3, r > 3 prime):
  1. Existence of nontrivial cube root beta in F_p^* and GLV eigenvalue lam in ZMod r
     with lam^2 + lam + 1 = 0 (mod r) and phi(P) = (beta*x, y) = [lam]P.
  2. Unit non-degeneracy: lam not in {0, 1, -1}, lam^2 not in {1, -1}, and
     lam-1, lam+1, lam^2-1, lam^2+1, -2 all invertible mod r.
  3. Exact fixed-point counts for all 6 elements of mu6 = {+1, -1, +phi, -phi, +phi^2, -phi^2}:
     |Fix(+1)| = r, |Fix(g)| = 1 for all 5 non-identity g, Burnside sum = r + 5.
  4. Exact orbit partition of E(F_p): total orbits = (r + 5) // 6 = (r - 1) // 6 + 1,
     origin orbit size = 1, and every non-origin orbit size = 6.

Scope: folded-rho collision-space census (sqrt(6) constant factor); no o(sqrt(r)) ECDLP claim.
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
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, p: int):
    res = None
    addend = P
    while k > 0:
        if k & 1:
            res = ec_add(res, addend, p)
        addend = ec_add(addend, addend, p)
        k >>= 1
    return res


def find_cube_root(mod: int) -> int:
    for g in range(2, mod):
        c = pow(g, (mod - 1) // 3, mod)
        if c != 1 and (c * c + c + 1) % mod == 0:
            return c
    raise RuntimeError(f"No cube root mod {mod}")


def find_j0_prime_order_curves():
    """Find 6 small prime-order j=0 curves y^2 = x^3 + b with p = 1 mod 3, r > 3 prime."""
    curves = []
    for p in range(31, 400):
        if not (is_prime(p) and p % 6 == 1):
            continue
        found = False
        for b in range(1, 20):
            pts = [None]
            for x in range(p):
                rhs = (pow(x, 3, p) + b) % p
                if rhs == 0:
                    pts.append((x, 0))
                elif pow(rhs, (p - 1) // 2, p) == 1:
                    # find sqrt
                    for y in range(1, (p + 1) // 2):
                        if (y * y) % p == rhs:
                            pts.append((x, y))
                            pts.append((x, p - y))
                            break
            r = len(pts)
            if r > 3 and is_prime(r):
                curves.append((p, b, r, pts))
                found = True
                break
        if found and len(curves) == 6:
            break
    return curves


def main() -> None:
    curves = find_j0_prime_order_curves()
    total_points = 0
    total_orbits = 0
    total_size6_orbits = 0
    violations = 0

    for p, b, r, pts in curves:
        if r % 6 != 1:
            violations += 1
        beta = find_cube_root(p)
        G = pts[1]
        phiG = ((beta * G[0]) % p, G[1])
        # Find exact eigenvalue lam with phi(G) = [lam]G
        lam = None
        cur = None
        for k in range(r):
            if cur == phiG:
                lam = k
                break
            cur = ec_add(cur, G, p)
        if lam is None or (lam * lam + lam + 1) % r != 0:
            violations += 1
            continue

        # Check Part (i) and Part (ii)
        lam2 = (lam * lam) % r
        if lam in (0, 1, r - 1) or lam2 in (1, r - 1):
            violations += 1
        for diff in ((lam - 1) % r, (lam + 1) % r, (lam2 - 1) % r, (lam2 + 1) % r, (r - 2) % r):
            if diff == 0 or (diff * pow(diff, -1, r)) % r != 1:
                violations += 1

        # Action of all 6 automorphisms on E(F_p)
        def act(g_idx: int, P):
            if P is None:
                return None
            x, y = P
            sign = -1 if (g_idx % 2 == 1) else 1
            pow_b = pow(beta, g_idx // 2, p)
            return ((pow_b * x) % p, (sign * y) % p)

        # g_idx in 0..5: 0=(+1), 1=(-1), 2=(+phi), 3=(-phi), 4=(+phi^2), 5=(-phi^2)
        fix_sum = 0
        for g_idx in range(6):
            fixed = [P for P in pts if act(g_idx, P) == P]
            fix_sum += len(fixed)
            if g_idx == 0:
                if len(fixed) != r:
                    violations += 1
            else:
                if fixed != [None]:
                    violations += 1
        if fix_sum != r + 5:
            violations += 1

        # Exact orbit partition
        seen = set()
        orbits = []
        for P in pts:
            if P in seen:
                continue
            orb = {act(g_idx, P) for g_idx in range(6)}
            seen |= orb
            orbits.append(orb)

        expected_orbits = (r + 5) // 6
        if len(orbits) != expected_orbits or expected_orbits != (r - 1) // 6 + 1:
            violations += 1
        for orb in orbits:
            if None in orb:
                if orb != {None}:
                    violations += 1
            else:
                if len(orb) != 6:
                    violations += 1
                else:
                    total_size6_orbits += 1

        total_points += r
        total_orbits += len(orbits)

    result = {
        "curves_tested": len(curves),
        "ok": violations == 0,
        "total_orbits": total_orbits,
        "total_points": total_points,
        "total_size6_orbits": total_size6_orbits,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
