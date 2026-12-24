#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8157 (ECDLP.R387J0.H2):
CM phi-invariance of psi_5(x) = Q_5(b, x^3) and 3-fold orbit structure of E_b[5].

Verifies:
1. Exact polynomial factorization of Q_5(b, u) = 5*u^4 + 380*b*u^3 - 240*b^2*u^2 - 1600*b^3*u - 256*b^4
   over F_p via deterministic Cantor-Zassenhaus (DDF + EDF) for 5 primes p = 1 (mod 3):
   - Full rational 5-torsion curves: (p=271, b=1), (p=331, b=1), (p=1021, b=5)
   - Cryptographic / large curves: (p=1000003, b=7) and secp256k1 (p=2^256-2^32-977, b=7)
2. For each prime p = 1 (mod 3) with primitive cube root beta (beta^2 + beta + 1 = 0 mod p):
   - 50/50 deterministic x-values satisfy H2: Q_5(b, (beta*x)^3) = Q_5(b, x^3) = Q_5(b, (beta^2*x)^3) mod p.
   - Exact equivalence psi_4 * psi_2^3 - psi_3^3 = Q_5(b, x^3) mod p on 50/50 curve points.
   - Exact non-vanishing at 2-torsion: Q_5(b, -b) = 729 * b^4 mod p != 0.
3. On all three full-rational-5-torsion curves (p in {271, 331, 1021}):
   - Q_5(b, u) splits into 4 distinct linear factors over F_p.
   - Each root u_j lifts to exactly 3 distinct cube roots {x, beta*x, beta^2*x} in F_p,
     yielding all 12 distinct x-coordinates of E_b[5] \\ {O}, partitioned into 4 CM orbits of size 3.
   - All 24 nontrivial affine points (x, +-y) lie on E_b(F_p), satisfy genuinely unreduced [5]P = O
     and [4]P = -P (and [1]P != O), and are preserved by phi(x, y) = (beta*x, y) with phi^3(P) = P
     and phi(P) != P.
"""

import hashlib
import json

SECP_P = (1 << 256) - (1 << 32) - 977


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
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


def find_cube_root_unity(p):
    assert p % 3 == 1
    exp = (p - 1) // 3
    for g in range(2, 1000):
        beta = pow(g, exp, p)
        if beta != 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    raise RuntimeError("No primitive cube root found")


def Q5_eval(b, u, p):
    u2 = (u * u) % p
    u3 = (u2 * u) % p
    u4 = (u2 * u2) % p
    b2 = (b * b) % p
    b3 = (b2 * b) % p
    b4 = (b2 * b2) % p
    return (5 * u4 + 380 * b * u3 - 240 * b2 * u2 - 1600 * b3 * u - 256 * b4) % p


# --- Polynomial arithmetic over F_p (low-to-high list of coefficients) ---

def poly_trim(a, p):
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_deg(a):
    return len(a) - 1


def poly_monic(a, p):
    a = poly_trim(a, p)
    if not a:
        return []
    inv = pow(a[-1], p - 2, p)
    return [(c * inv) % p for c in a]


def poly_add(a, b, p):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(res, p)


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(res, p)


def poly_mul(a, b, p):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res, p)


def poly_divmod(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    assert b
    db = poly_deg(b)
    inv_lb = pow(b[-1], p - 2, p)
    q = [0] * max(0, len(a) - len(b) + 1)
    r = list(a)
    while len(r) >= len(b):
        coef = (r[-1] * inv_lb) % p
        shift = len(r) - len(b)
        q[shift] = coef
        for i in range(len(b)):
            r[shift + i] = (r[shift + i] - coef * b[i]) % p
        r = poly_trim(r, p)
    return poly_trim(q, p), r


def poly_mod(a, b, p):
    return poly_divmod(a, b, p)[1]


def poly_gcd(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        a, b = b, poly_mod(a, b, p)
    return poly_monic(a, p)


def poly_powmod(base, exp, mod, p):
    res = [1]
    cur = poly_mod(base, mod, p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, cur, p), mod, p)
        cur = poly_mod(poly_mul(cur, cur, p), mod, p)
        e >>= 1
    return res


def poly_eval(a, x, p):
    val = 0
    for c in reversed(a):
        val = (val * x + c) % p
    return val


def poly_factor_squarefree(f, p):
    """Deterministic Cantor-Zassenhaus factorization of a monic squarefree polynomial over F_p."""
    f = poly_monic(f, p)
    factors = []
    # Distinct-degree factorization
    d = 1
    cur = f
    h = [0, 1]  # x
    while poly_deg(cur) >= 2 * d:
        h = poly_powmod(h, p, cur, p)  # x^(p^d) mod cur
        g = poly_gcd(poly_sub(h, [0, 1], p), cur, p)
        if poly_deg(g) > 0:
            # Equal-degree factorization of g into degree-d irreducibles
            stack = [g]
            seed = 0
            while stack:
                poly = stack.pop()
                if poly_deg(poly) == d:
                    factors.append(poly_monic(poly, p))
                    continue
                while True:
                    seed += 1
                    # Deterministic random polynomial of degree < deg(poly)
                    deg_a = max(1, poly_deg(poly) - 1)
                    a = []
                    for k in range(deg_a + 1):
                        dig = hashlib.sha256(f"CZ-{p}-{d}-{seed}-{k}".encode()).digest()
                        a.append(int.from_bytes(dig, "big") % p)
                    a = poly_trim(a, p)
                    if poly_deg(a) <= 0:
                        continue
                    g1 = poly_gcd(a, poly, p)
                    if 0 < poly_deg(g1) < poly_deg(poly):
                        q1, _ = poly_divmod(poly, g1, p)
                        stack.append(poly_monic(g1, p))
                        stack.append(poly_monic(q1, p))
                        break
                    # Compute a^((p^d - 1)/2) - 1 mod poly
                    exp = (pow(p, d) - 1) // 2
                    t = poly_sub(poly_powmod(a, exp, poly, p), [1], p)
                    g2 = poly_gcd(t, poly, p)
                    if 0 < poly_deg(g2) < poly_deg(poly):
                        q2, _ = poly_divmod(poly, g2, p)
                        stack.append(poly_monic(g2, p))
                        stack.append(poly_monic(q2, p))
                        break
            cur, _ = poly_divmod(cur, g, p)
            cur = poly_monic(cur, p)
            h = poly_mod(h, cur, p)
        d += 1
    if poly_deg(cur) > 0:
        factors.append(poly_monic(cur, p))
    factors.sort(key=lambda poly: (poly_deg(poly), poly))
    return factors


# --- Elliptic curve E_b : y^2 = x^3 + b over F_p ---

def ec_on_curve(pt, b, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg(pt, p):
    if pt is None:
        return None
    x, y = pt
    return (x, (-y) % p)


def ec_add(p1, p2, p):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_smul_unreduced(k, pt, p):
    """Unreduced binary scalar multiplication."""
    assert k >= 0
    acc = None
    cur = pt
    n = k
    while n > 0:
        if n & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        n >>= 1
    return acc


def cube_roots_mod_p(u, p):
    """Find all cube roots of u in F_p by factoring X^3 - u."""
    f = [(-u) % p, 0, 0, 1]
    facs = poly_factor_squarefree(f, p)
    roots = sorted([(-fac[0]) % p for fac in facs if poly_deg(fac) == 1])
    for r in roots:
        assert pow(r, 3, p) == u % p
    return roots


def sqrt_mod_p(a, p):
    """Square root mod p via Cantor-Zassenhaus factorization of X^2 - a."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    facs = poly_factor_squarefree([(-a) % p, 0, 1], p)
    for fac in facs:
        if poly_deg(fac) == 1:
            r = (-fac[0]) % p
            assert (r * r) % p == a
            return r
    return None


def main():
    full_5torsion_curves = [
        ("p271_b1", 271, 1),
        ("p331_b1", 331, 1),
        ("p1021_b5", 1021, 5),
    ]
    extra_curves = [
        ("p1000003_b7", 1000003, 7),
        ("secp256k1", SECP_P, 7),
    ]

    all_curves = full_5torsion_curves + extra_curves
    primes_certified = 0
    factorizations_verified = 0
    h2_random_checks = 0
    psi5_eq_q5_checks = 0
    two_torsion_disjoint_ok = 0

    factor_degree_profiles = {}

    for label, p, b in all_curves:
        assert is_prime(p)
        assert p % 3 == 1
        primes_certified += 1

        beta = find_cube_root_unity(p)
        assert (beta * beta + beta + 1) % p == 0
        assert (pow(beta, 3, p) - 1) % p == 0

        # Build Q_5(b, u) polynomial in u and factor via Cantor-Zassenhaus
        b2 = (b * b) % p
        b3 = (b2 * b) % p
        b4 = (b2 * b2) % p
        q5_poly = [
            (-256 * b4) % p,
            (-1600 * b3) % p,
            (-240 * b2) % p,
            (380 * b) % p,
            5 % p,
        ]
        q5_monic = poly_monic(q5_poly, p)
        facs = poly_factor_squarefree(q5_monic, p)

        # Verify exact product reconstructs monic Q_5(b, u)
        prod = [1]
        for fac in facs:
            prod = poly_mul(prod, fac, p)
        assert prod == q5_monic
        factorizations_verified += 1
        factor_degree_profiles[label] = [poly_deg(fac) for fac in facs]

        # Check Q_5(b, -b) = 729 * b^4 != 0 (disjointness from 2-torsion)
        q5_neg_b = Q5_eval(b, (-b) % p, p)
        assert q5_neg_b == (729 * b4) % p and q5_neg_b != 0
        two_torsion_disjoint_ok += 1

        # Test 50 deterministic x-values for H2 phi-invariance & psi_5 = Q_5(b, x^3)
        for k in range(50):
            dig = hashlib.sha256(f"T-8157-{label}-{k}".encode()).digest()
            x = int.from_bytes(dig, "big") % p
            u = pow(x, 3, p)
            bx = (beta * x) % p
            b2x = (beta * bx) % p
            v0 = Q5_eval(b, u, p)
            v1 = Q5_eval(b, pow(bx, 3, p), p)
            v2 = Q5_eval(b, pow(b2x, 3, p), p)
            assert v0 == v1 == v2
            h2_random_checks += 1

            # Verify psi_4 * psi_2^3 - psi_3^3 = Q_5(b, x^3) mod p directly via y^2 = x^3 + b
            y2 = (u + b) % p
            y4 = (y2 * y2) % p
            psi4_psi2_3 = (32 * y4 * (u * u + 20 * b * u - 8 * b2)) % p
            psi3_3 = (27 * u * pow((u + 4 * b) % p, 3, p)) % p
            assert (psi4_psi2_3 - psi3_3) % p == v0
            psi5_eq_q5_checks += 1

    # Full 5-torsion orbit verification on the 3 full-rational-E_b[5] curves
    full_curves_verified = 0
    total_u_roots = 0
    total_x_orbits = 0
    total_x_roots = 0
    total_5torsion_points = 0
    total_phi_orbit_checks = 0

    for label, p, b in full_5torsion_curves:
        beta = find_cube_root_unity(p)
        b2 = (b * b) % p
        b3 = (b2 * b) % p
        b4 = (b2 * b2) % p
        q5_monic = poly_monic(
            [(-256 * b4) % p, (-1600 * b3) % p, (-240 * b2) % p, (380 * b) % p, 5 % p], p
        )
        facs = poly_factor_squarefree(q5_monic, p)
        assert [poly_deg(fac) for fac in facs] == [1, 1, 1, 1]
        u_roots = sorted([(-fac[0]) % p for fac in facs])
        assert len(set(u_roots)) == 4
        total_u_roots += 4

        all_x_roots = set()
        for u in u_roots:
            assert Q5_eval(b, u, p) == 0
            xs = cube_roots_mod_p(u, p)
            assert len(xs) == 3
            x0 = xs[0]
            orbit = {(x0) % p, (beta * x0) % p, (beta * beta * x0) % p}
            assert len(orbit) == 3
            assert orbit == set(xs)
            total_x_orbits += 1

            # Verify every x in orbit gives two y-coordinates (+-y) of exact order 5
            for x in xs:
                assert x != 0
                assert Q5_eval(b, pow(x, 3, p), p) == 0
                y = sqrt_mod_p((u + b) % p, p)
                assert y is not None and y != 0
                for ys in (y, (-y) % p):
                    pt = (x, ys)
                    assert ec_on_curve(pt, b, p)
                    # Unreduced [5]P = O and [4]P = -P and [1]P != O
                    assert ec_smul_unreduced(5, pt, p) is None
                    assert ec_smul_unreduced(4, pt, p) == ec_neg(pt, p)
                    # phi(P) = (beta*x, y) is distinct from P, lies on curve, has exact order 5,
                    # and phi^3(P) = P
                    phi_pt = ((beta * x) % p, ys)
                    phi2_pt = ((beta * beta * x) % p, ys)
                    phi3_pt = ((beta * beta * beta * x) % p, ys)
                    assert phi_pt != pt and phi2_pt != pt and phi2_pt != phi_pt
                    assert phi3_pt == pt
                    assert ec_on_curve(phi_pt, b, p)
                    assert ec_smul_unreduced(5, phi_pt, p) is None
                    total_5torsion_points += 1
                    total_phi_orbit_checks += 1
                all_x_roots.add(x)

        assert len(all_x_roots) == 12
        total_x_roots += 12
        full_curves_verified += 1

    result = {
        "task_id": "T-8157",
        "theorem": "ECDLP.R387J0.H2",
        "curves_tested": len(all_curves),
        "primes_certified": primes_certified,
        "q5_factorizations_verified": factorizations_verified,
        "factor_deg_p271_b1": ",".join(map(str, factor_degree_profiles["p271_b1"])),
        "factor_deg_p331_b1": ",".join(map(str, factor_degree_profiles["p331_b1"])),
        "factor_deg_p1021_b5": ",".join(map(str, factor_degree_profiles["p1021_b5"])),
        "factor_deg_p1000003_b7": ",".join(map(str, factor_degree_profiles["p1000003_b7"])),
        "factor_deg_secp256k1": ",".join(map(str, factor_degree_profiles["secp256k1"])),
        "h2_random_checks_ok": h2_random_checks,
        "psi5_eq_q5_checks_ok": psi5_eq_q5_checks,
        "two_torsion_disjoint_ok": two_torsion_disjoint_ok,
        "full_5torsion_curves_verified": full_curves_verified,
        "total_u_roots_verified": total_u_roots,
        "total_cm_orbits_size3_verified": total_x_orbits,
        "total_x_roots_verified": total_x_roots,
        "total_5torsion_points_unreduced_5P_O": total_5torsion_points,
        "total_phi_orbit_checks_ok": total_phi_orbit_checks,
        "violations": 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
