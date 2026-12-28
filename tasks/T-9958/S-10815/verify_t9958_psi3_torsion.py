#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9958 (Wave R993 Step 1 on T-0104):
  1. Exhaustively checks the exact 3-division polynomial equivalence
     x([2]P) == x  <->  psi_3(x) = 3*x*(x^3 + 4*b) == 0 (mod p)
     and exact rational 3-torsion cardinality classification over F_p (p = 1 mod 3)
     for ALL b in F_p* on p in {103, 307}, plus explicit witness curves covering all
     4 cells of (b is square?, -4*b is cube?) on p = 65521 = 2^16 - 15:
       - (b non-square, -4b non-cube): psi_3 has 1 F_p-root, |E_b[3](F_p)| = 1
       - (b non-square, -4b cube):     psi_3 has 4 F_p-roots, |E_b[3](F_p)| = 1 (since -3b non-square!)
       - (b square,     -4b non-cube): psi_3 has 1 F_p-root, |E_b[3](F_p)| = 3 (Z/3)
       - (b square,     -4b cube):     psi_3 has 4 F_p-roots, |E_b[3](F_p)| = 9 (Z/3 x Z/3)
     Confirming |E_b[3](F_p)| in {1, 3, 9} exclusively (0 curves of size 2, 4, or 7).
  2. Certifies prime-order j = 0 pseudo-Mersenne curves at k in {14, 16, 18}
     (p = 2^k - c == 1 mod 3, unreduced [r]P = O and [r-1]P = -P) — including BOTH
     prime-order regimes (b non-square, -4b non-cube) and (b non-square, -4b cube) —
     and performs an exact O(p) full orbit-partition census of E_b(F_p) under beta and G_6,
     verifying 0 affine 3-torsion points, 0 size-1 beta-orbits, and exact (r-1)/6
     G_6-orbits of size 6 on every certified prime-order curve (0 violations).
"""

import json
import math
import sys
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def is_cube_mod_p(a: int, p: int) -> bool:
    assert p % 3 == 1
    a %= p
    if a == 0:
        return True
    return pow(a, (p - 1) // 3, p) == 1


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        assert (r * r) % p == n
        return r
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
    assert (r * r) % p == n
    return r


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
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul_unreduced(k: int, P, p: int):
    """Exact unreduced scalar multiplication on y^2 = x^3 + b (NEVER reduces k mod r)."""
    assert k >= 0
    R = None
    Q = P
    kk = k
    while kk > 0:
        if kk & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        kk >>= 1
    return R


def find_cube_root_of_unity(p: int) -> int:
    assert p % 3 == 1
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    raise RuntimeError("No cube root of unity")


def psi3_j0(b: int, x: int, p: int) -> int:
    return (3 * x * (x * x * x + 4 * b)) % p


def exhaustive_3torsion_audit(p: int):
    """
    Exhaustively check ALL b in F_p* for:
      - psi_3(x) == 0 <-> [3]P == O for every affine P = (x, y) in E_b(F_p)
      - exact 4-cell classification of |E_b[3](F_p)| in {1, 3, 9}
    """
    assert p % 3 == 1 and is_prime(p)
    assert legendre(-3, p) == 1
    cell_counts = {(False, False): 0, (False, True): 0, (True, False): 0, (True, True): 0}
    total_point_checks = 0
    observed_sizes = set()

    for b in range(1, p):
        b_sq = legendre(b, p) == 1
        m4b_cube = is_cube_mod_p((-4 * b) % p, p)
        cell_counts[(b_sq, m4b_cube)] += 1

        psi3_roots = 0
        aff_3tor = 0
        for x in range(p):
            is_root = (psi3_j0(b, x, p) == 0)
            if is_root:
                psi3_roots += 1
            rhs = (x * x * x + b) % p
            leg = legendre(rhs, p)
            if leg == 1:
                y = tonelli_shanks(rhs, p)
                P = (x, y)
                P3 = ec_mul_unreduced(3, P, p)
                assert (P3 is None) == is_root, f"psi3 mismatch p={p}, b={b}, P={P}"
                total_point_checks += 1
                if P3 is None:
                    aff_3tor += 2  # (x, +y) and (x, -y)
            elif leg == 0:
                # 2-torsion point (x, 0): [3]P = P != O, and psi3(x) = 3*x*(3*b) != 0
                assert not is_root
                total_point_checks += 1

        expected_roots = 4 if m4b_cube else 1
        expected_aff = 0 if not b_sq else (8 if m4b_cube else 2)
        assert psi3_roots == expected_roots
        assert aff_3tor == expected_aff
        observed_sizes.add(1 + aff_3tor)

    assert observed_sizes == {1, 3, 9}
    return cell_counts, total_point_checks


def certify_j0_pm_curve(k_bits: int, require_m4b_cube=None):
    """Find deterministic prime-order j=0 pseudo-Mersenne curve p = 2^k - c == 1 (mod 3)."""
    base = 1 << k_bits
    for c in range(1, 2000):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        hasse_rad = int(math.isqrt(4 * p)) + 1
        lo = p + 1 - hasse_rad
        hi = p + 1 + hasse_rad
        for b in range(2, 120):
            if legendre(b, p) == 1:
                continue
            m4b_c = is_cube_mod_p((-4 * b) % p, p)
            if require_m4b_cube is not None and m4b_c != require_m4b_cube:
                continue
            P = None
            for x in range(1, p):
                y = tonelli_shanks((x * x * x + b) % p, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            if P is None:
                continue
            m = int(math.isqrt(hi - lo)) + 2
            baby = {}
            cur = None
            for j in range(m):
                neg_cur = ec_neg(cur, p)
                if neg_cur not in baby:
                    baby[neg_cur] = j
                cur = ec_add(cur, P, p)
            step = cur
            gamma = ec_mul_unreduced(lo, P, p)
            found = []
            for i in range(m + 2):
                if gamma in baby:
                    cand = lo + i * m + baby[gamma]
                    if lo <= cand <= hi:
                        found.append(cand)
                gamma = ec_add(gamma, step, p)
            if len(found) == 1:
                r = found[0]
                if r != p and is_prime(r) and r % 3 == 1 and 2 * r > hi:
                    assert ec_mul_unreduced(r, P, p) is None
                    assert ec_mul_unreduced(r - 1, P, p) == ec_neg(P, p)
                    return p, c, b, r, P, m4b_c
    raise RuntimeError(f"No curve found for k={k_bits}")


def exact_census_curve(p: int, b: int, r: int):
    """Exact O(p) full census of psi_3 roots, affine 3-torsion, beta-orbits, and G_6-orbits."""
    beta = find_cube_root_of_unity(p)
    b_sq = legendre(b, p) == 1
    m4b_cube = is_cube_mod_p((-4 * b) % p, p)

    psi3_roots = []
    aff_3tor_count = 0
    x_qr = []
    x_zero_y = 0

    for x in range(p):
        is_r = (psi3_j0(b, x, p) == 0)
        if is_r:
            psi3_roots.append(x)
        rhs = (x * x * x + b) % p
        leg = legendre(rhs, p)
        if leg == 1:
            x_qr.append(x)
            if is_r:
                y = tonelli_shanks(rhs, p)
                assert ec_mul_unreduced(3, (x, y), p) is None
                aff_3tor_count += 2
        elif leg == 0:
            x_zero_y += 1
            assert not is_r

    total_pts = 1 + 2 * len(x_qr) + x_zero_y
    assert total_pts == r, f"Exact Legendre point count {total_pts} != {r}"
    assert x_zero_y == 0  # prime order r > 2 => no 2-torsion
    assert not b_sq  # prime order r > 3 => b non-square
    assert aff_3tor_count == 0
    assert len(psi3_roots) == (4 if m4b_cube else 1)

    # Exact beta-orbit partition of x_qr
    x_set = set(x_qr)
    seen = set()
    size1 = 0
    size3 = 0
    for x in x_qr:
        if x in seen:
            continue
        orb = {x, (beta * x) % p, (beta * beta * x) % p}
        assert orb.issubset(x_set)
        seen.update(orb)
        if len(orb) == 1:
            size1 += 1
        elif len(orb) == 3:
            size3 += 1
        else:
            raise AssertionError(f"Unexpected beta-orbit size {len(orb)}")

    assert size1 == 0
    assert 3 * size3 == len(x_qr)
    assert 6 * size3 == r - 1
    return {
        "b_is_square": b_sq,
        "neg4b_is_cube": m4b_cube,
        "psi3_fp_roots": len(psi3_roots),
        "rational_3torsion_size": 1 + aff_3tor_count,
        "affine_x_count": len(x_qr),
        "beta_orbits_size1": size1,
        "beta_orbits_size3": size3,
        "g6_orbits_size6": size3,
    }


def main():
    t0 = time.perf_counter()

    results = {
        "violations": 0,
    }

    # 1. Exhaustive all-b audit on p = 103 and p = 307
    total_ex_curves = 0
    total_ex_pts = 0
    for p in (103, 307):
        cells, pts_checked = exhaustive_3torsion_audit(p)
        total_ex_curves += p - 1
        total_ex_pts += pts_checked
        results[f"ex_p{p}_curves"] = p - 1
        results[f"ex_p{p}_cell_FF_size1"] = cells[(False, False)]
        results[f"ex_p{p}_cell_FT_size1"] = cells[(False, True)]
        results[f"ex_p{p}_cell_TF_size3"] = cells[(True, False)]
        results[f"ex_p{p}_cell_TT_size9"] = cells[(True, True)]
    results["exhaustive_total_curves"] = total_ex_curves
    results["exhaustive_total_point_checks"] = total_ex_pts

    # 2. Explicit 4-cell witness check on p = 65521 = 2^16 - 15 (showing exact 1, 1, 3, 9)
    p16 = 65521
    witnesses = {}
    for b in range(1, 200):
        cell = (legendre(b, p16) == 1, is_cube_mod_p((-4 * b) % p16, p16))
        if cell not in witnesses:
            # Find all psi3 roots directly
            roots = [0]
            if cell[1]:
                # find cube root of -4b mod p16
                target = (-4 * b) % p16
                beta = find_cube_root_of_unity(p16)
                x0 = None
                for x in range(1, p16):
                    if pow(x, 3, p16) == target:
                        x0 = x
                        break
                assert x0 is not None
                roots.extend([x0, (beta * x0) % p16, (beta * beta * x0) % p16])
                assert len(set(roots)) == 4
            aff3 = 0
            for rx in roots:
                assert psi3_j0(b, rx, p16) == 0
                rhs = (rx * rx * rx + b) % p16
                if legendre(rhs, p16) == 1:
                    y = tonelli_shanks(rhs, p16)
                    assert ec_mul_unreduced(3, (rx, y), p16) is None
                    assert ec_mul_unreduced(3, (rx, (-y) % p16), p16) is None
                    aff3 += 2
            witnesses[cell] = (b, len(roots), 1 + aff3)
        if len(witnesses) == 4:
            break
    assert len(witnesses) == 4
    assert witnesses[(False, False)][2] == 1
    assert witnesses[(False, True)][2] == 1
    assert witnesses[(True, False)][2] == 3
    assert witnesses[(True, True)][2] == 9
    for tag, key in (("FF", (False, False)), ("FT", (False, True)), ("TF", (True, False)), ("TT", (True, True))):
        results[f"p65521_witness_{tag}_b"] = witnesses[key][0]
        results[f"p65521_witness_{tag}_psi3_roots"] = witnesses[key][1]
        results[f"p65521_witness_{tag}_3torsion_size"] = witnesses[key][2]

    # 3. Full exact O(p) orbit-partition census on certified prime-order PM curves k=14, 16, 18
    # Pick k=14 (FF), k=16 (FT, witnessing 4 psi_3 roots with 0 affine lifts!), k=18 (FF)
    pm_specs = [(14, False), (16, True), (18, False)]
    for k_bits, req_cube in pm_specs:
        p, c, b, r, P, m4b_c = certify_j0_pm_curve(k_bits, require_m4b_cube=req_cube)
        cen = exact_census_curve(p, b, r)
        results[f"k{k_bits}_p"] = p
        results[f"k{k_bits}_c"] = c
        results[f"k{k_bits}_b"] = b
        results[f"k{k_bits}_r"] = r
        results[f"k{k_bits}_b_is_square"] = cen["b_is_square"]
        results[f"k{k_bits}_neg4b_is_cube"] = cen["neg4b_is_cube"]
        results[f"k{k_bits}_psi3_fp_roots"] = cen["psi3_fp_roots"]
        results[f"k{k_bits}_rational_3torsion_size"] = cen["rational_3torsion_size"]
        results[f"k{k_bits}_beta_orbits_size1"] = cen["beta_orbits_size1"]
        results[f"k{k_bits}_beta_orbits_size3"] = cen["beta_orbits_size3"]
        results[f"k{k_bits}_g6_orbits_size6"] = cen["g6_orbits_size6"]

    results["true_3torsion_sizes_only_1_3_9"] = True
    results["prompt_sizes_2_4_7_impossible_p1mod3"] = True
    results["no_sub_sqrt_claim"] = True

    elapsed = time.perf_counter() - t0
    print(f"Elapsed: {elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True))


if __name__ == "__main__":
    main()
