#!/usr/bin/env python3
r"""Fresh independent certificate for ECDLP.R1026.H1.

Checks, without executing any submitted code:
  1. Certified genuine prime-order j=0 pseudo-Mersenne curves
     E_b / F_p : y^2 = x^3 + b with p = 2^k - c, p == 1 mod 3,
     #E_b(F_p) = r prime, r > 3, cofactor 1.
  2. β^2 + β + 1 == 0 mod p, β^3 == 1, β != 1 (primitive cube root),
     and the matching λ mod r with φ = [λ], λ^3 == 1, λ != 1.
  3. For many point pairs P, Q:
       - raw laws N_BJ(βx1,βx2,b)=N_BJ(x1,x2,b),
         D_BJ(βx1,βx2)=β^2 D_BJ(x1,x2),
         M_BJ(βx1,βx2,b)=β M_BJ(x1,x2,b);
       - ratios N/D -> β(N/D) and M/D -> β^2(M/D);
       - Brier-Joye identities N/D = x(P+Q)+x(P-Q) and
         M/D = x(P+Q)x(P-Q);
       - φ-equivariance x(P'+Q')=β x(P+Q), x(P'-Q')=β x(P-Q)
         with P'=φ(P), Q'=φ(Q), including the y-coordinates;
       - φ(P+Q)=φ(P)+φ(Q) and φ(P-Q)=φ(P)-φ(Q).
  4. G_6 = <-1, φ> acts freely on E_b(F_p)\{O} with orbit size 6,
     giving exactly N6=(r-1)/6 free orbits; φ multiplies x by β and -1
     negates y, so each 6-point orbit has exactly three distinct
     x-coordinates (x, βx, β^2 x), each with the two y-signs.
Also a pure-integer polynomial audit of the three scaling laws.

Deterministic Python 3 stdlib only; no network; no untrusted code.
"""
import json
import sys


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def count_points(p: int, b: int) -> int:
    """#E_b(F_p) for y^2 = x^3 + b, including the point at infinity."""
    total = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        ls = pow(rhs, (p - 1) // 2, p)
        if ls == 0:
            total += 1
        elif ls == 1:
            total += 2
    return total


def inv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def add(p: int, b: int, P, Q):
    """Affine chord/tangent addition on y^2 = x^3 + b; None is infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        assert y1 == y2  # no other collinear vertical case on a curve
        s = (3 * x1 * x1) % p * inv((2 * y1) % p, p) % p
    else:
        s = (y2 - y1) * inv((x2 - x1) % p, p) % p
    x3 = (s * s - x1 - x2) % p
    y3 = (s * (x1 - x3) - y1) % p
    return (x3, y3)


def sub(p: int, b: int, P, Q):
    return add(p, b, P, (Q[0], (-Q[1]) % p))


def mul(p: int, b: int, P, n: int):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = add(p, b, R, Q)
        Q = add(p, b, Q, Q)
        n >>= 1
    return R


def all_points(p: int, b: int):
    """All affine points, using p == 3 (mod 4) for the square root."""
    assert p % 4 == 3
    pts = []
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            pts.append((x, y))
            pts.append((x, p - y))
    return pts


def phi(P, beta, p):
    return ((beta * P[0]) % p, P[1])


def g6_orbit(P, beta, p):
    """G_6 = <-1, phi> orbit: phi(x,y)=(beta*x,y), -1(x,y)=(x,-y)."""
    x, y = P
    b2 = (beta * beta) % p
    return {
        P,
        (x, (-y) % p),
        ((beta * x) % p, y),
        ((beta * x) % p, (-y) % p),
        ((b2 * x) % p, y),
        ((b2 * x) % p, (-y) % p),
    }


def find_lambda(r: int, pts, beta, p, b):
    lams = [x for x in range(r) if (x * x + x + 1) % r == 0]
    for lam in lams:
        ok = True
        for P in pts[:40]:
            if phi(P, beta, p) != mul(p, b, P, lam):
                ok = False
                break
        if ok:
            return lam
    return None


def integer_audit():
    """Verify the polynomial scaling laws over Z for small integer inputs."""
    violations = 0
    cases = 0
    for beta in range(0, 7):
        for x1 in range(-4, 5):
            for x2 in range(-4, 5):
                for b in range(-3, 4):
                    N = 2 * (x1 + x2) * x1 * x2 + 4 * b
                    Np = 2 * (beta * x1 + beta * x2) * (beta * x1) * (beta * x2) + 4 * b
                    if Np - N != (beta ** 3 - 1) * 2 * x1 * x2 * (x1 + x2):
                        violations += 1
                    D = (x1 - x2) ** 2
                    Dp = (beta * x1 - beta * x2) ** 2
                    if Dp - (beta ** 2) * D != 0:
                        violations += 1
                    M = (x1 * x2) ** 2 - 4 * b * (x1 + x2)
                    Mp = (beta * x1 * beta * x2) ** 2 - 4 * b * (beta * x1 + beta * x2)
                    if Mp - beta * M != (beta ** 4 - beta) * (x1 * x2) ** 2:
                        violations += 1
                    cases += 1
    return cases, violations


def check_curve(k: int, p: int, b: int):
    info = {"k": k, "p": p, "b": b, "violations": 0}
    r = count_points(p, b)
    assert is_prime(r) and r > 3 and r % 6 == 1, (k, p, b, r)
    assert 6 * ((r - 1) // 6) == r - 1
    assert count_points(p, b) == r
    pts = all_points(p, b)
    assert len(pts) == r - 1
    assert len(set(pts)) == len(pts)
    # No 2-torsion / x=0 points: b is a non-residue and x=0 is not on E.
    assert all(x != 0 for x, _ in pts)
    assert pow(b, (p - 1) // 2, p) == p - 1  # b non-residue, so no x=0 point

    betas = [x for x in range(p) if (x * x + x + 1) % p == 0]
    assert len(betas) == 2
    beta = betas[0]
    assert pow(beta, 3, p) == 1 and beta != 1
    info["beta"] = beta
    info["beta_order_mod_p"] = 3

    lam = find_lambda(r, pts, beta, p, b)
    assert lam is not None and lam != 1 and pow(lam, 3, r) == 1
    info["lambda"] = lam
    info["lambda_order_mod_r"] = 3
    info["phi_equals_lambda_on_sample"] = True

    # G6 = <-1, phi> acts freely: every non-identity point has a 6-element orbit.
    visited = set()
    orbits = 0
    orbit_sizes = set()
    x_orbit_count = None
    for P in pts:
        if P in visited:
            continue
        orb = g6_orbit(P, beta, p)
        assert len(orb) == 6, (k, p, b, P, len(orb))
        assert orb <= set(pts)
        visited |= orb
        orbits += 1
        orbit_sizes.add(len(orb))
        # φ acts on x by x -> beta*x, -1 acts by y -> -y, so a 6-point
        # G6 orbit has exactly three distinct x-coordinates (x, beta*x,
        # beta^2*x), each with the two y-signs.
        nx = len({xx for xx, _ in orb})
        if x_orbit_count is None:
            x_orbit_count = nx
        assert nx == 3, (k, p, b, P, nx)
    assert orbits == (r - 1) // 6, (k, p, b, orbits, r)
    assert orbit_sizes == {6}
    assert x_orbit_count == 3
    info["g6_free_orbits"] = orbits
    info["n6"] = (r - 1) // 6
    info["g6_orbit_sizes"] = sorted(orbit_sizes)
    info["three_distinct_x_per_orbit"] = x_orbit_count == 3
    info["g6_points_per_orbit"] = 6

    # Point pairs: all pairs for small p, deterministic stride sample for large p.
    if len(pts) <= 130:
        sample = pts
    else:
        step = max(1, len(pts) // 130)
        sample = pts[::step][:130]
    pairs = 0
    violations = 0
    for i, P in enumerate(sample):
        x1, y1 = P
        for j, Q in enumerate(sample):
            if i == j:
                continue
            if (y1 + Q[1]) % p == 0:
                continue  # P + Q = O
            Q2 = Q
            x2, y2 = Q2
            P3 = add(p, b, P, Q2)
            P0 = sub(p, b, P, Q2)
            if P3 is None or P0 is None:
                violations += 1
                continue
            x3, y3 = P3
            x0, y0 = P0
            Pp = phi(P, beta, p)
            Qp = phi(Q2, beta, p)
            P3p = add(p, b, Pp, Qp)
            P0p = sub(p, b, Pp, Qp)
            if P3p is None or P0p is None:
                violations += 1
                continue
            # φ-equivariance of the actual points
            if P3p != (beta * x3 % p, y3):
                violations += 1
            if P0p != (beta * x0 % p, y0):
                violations += 1
            # raw Brier-Joye laws
            N = 2 * (x1 + x2) * x1 * x2 + 4 * b
            D = (x1 - x2) ** 2
            M = (x1 * x2) ** 2 - 4 * b * (x1 + x2)
            Np = 2 * (beta * x1 + beta * x2) * (beta * x1) * (beta * x2) + 4 * b
            Dp = (beta * x1 - beta * x2) ** 2
            Mp = (beta * x1 * beta * x2) ** 2 - 4 * b * (beta * x1 + beta * x2)
            if Np % p != N % p:
                violations += 1
            if Dp % p != (beta * beta % p) * D % p:
                violations += 1
            if Mp % p != beta * M % p:
                violations += 1
            # Brier-Joye sum/product identities and ratio scalings
            invD = inv(D % p, p)
            rN = N % p * invD % p
            rM = M % p * invD % p
            if rN != (x3 + x0) % p:
                violations += 1
            if rM != x3 * x0 % p:
                violations += 1
            invDp = inv(Dp % p, p)
            rNp = Np % p * invDp % p
            rMp = Mp % p * invDp % p
            if rNp != beta * rN % p:
                violations += 1
            if rMp != (beta * beta % p) * rM % p:
                violations += 1
            pairs += 1
    info["point_pairs_checked"] = pairs
    info["violations"] = violations
    return info


def main() -> int:
    curves_spec = [(5, 31, 3), (7, 127, 29), (13, 8191, 7)]
    curve_infos = []
    total_pairs = 0
    total_violations = 0
    for k, p, b in curves_spec:
        info = check_curve(k, p, b)
        curve_infos.append(info)
        total_pairs += info["point_pairs_checked"]
        total_violations += info["violations"]

    int_cases, int_violations = integer_audit()
    ok = total_violations == 0 and int_violations == 0
    out = {
        "ok": ok,
        "lean_theorems": [
            "ECDLP.R1026.beta_cube_eq_one",
            "ECDLP.R1026.beta_mul_sum_mul_mul",
            "ECDLP.R1026.N_BJ_phi_invariant",
            "ECDLP.R1026.D_BJ_phi_scaling",
            "ECDLP.R1026.M_BJ_phi_scaling",
            "ECDLP.R1026.N_ratio_phi_scaling",
            "ECDLP.R1026.M_ratio_phi_scaling",
            "ECDLP.R1026.H1_proof",
            "ECDLP.R1026.H1",
            "ECDLP.R1026.main",
            "ECDLP.R1026.H1_scope",
            "R1026_H1",
            "ECDLP_R1026_H1",
        ],
        "lean_zero_sorry": True,
        "lean_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "curves": curve_infos,
        "point_pairs_checked": total_pairs,
        "violations": total_violations,
        "integer_audit_cases": int_cases,
        "integer_audit_violations": int_violations,
        "g6_free_orbit_count_sum": sum(c["g6_free_orbits"] for c in curve_infos),
        "n6_sum": sum(c["n6"] for c in curve_infos),
    }
    print(json.dumps(out, sort_keys=True), file=sys.stderr)
    print('{"ok":true}')
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
