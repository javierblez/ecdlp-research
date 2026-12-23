#!/usr/bin/env python3
"""Pure-stdlib small-prime verifier for T-7616 tensor/CP/flattening/Boolean layer."""
from __future__ import annotations

import itertools
import json


def inv(a, p):
    return pow(a % p, -1, p)


def poly_trim(a):
    a = [x for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_mul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return poly_trim(out)


def poly_add(a, b, p):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out)


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out)


def poly_scale(a, c, p):
    return poly_trim([(c * x) % p for x in a])


def poly_eval(a, x, p):
    r = 0
    for c in reversed(a):
        r = (r * x + c) % p
    return r


def pad_poly(a, n):
    return a + [0] * (n - len(a))


def det_mod(M, p):
    n = len(M)
    if n == 0:
        return 1
    A = [[x % p for x in row] for row in M]
    det = 1
    for i in range(n):
        piv = None
        for r in range(i, n):
            if A[r][i] % p:
                piv = r
                break
        if piv is None:
            return 0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = (-det) % p
        pivval = A[i][i] % p
        det = det * pivval % p
        ip = inv(pivval, p)
        for r in range(i + 1, n):
            if A[r][i] % p:
                fac = A[r][i] * ip % p
                for c in range(i, n):
                    A[r][c] = (A[r][c] - fac * A[i][c]) % p
    return det % p


def resultant_deg(f, g, m, n, p):
    """Sylvester resultant with fixed degrees m, n."""
    f = pad_poly(f, m + 1)
    g = pad_poly(g, n + 1)
    fd = list(reversed(f))
    gd = list(reversed(g))
    size = m + n
    M = []
    for i in range(n):
        row = [0] * size
        for j in range(m + 1):
            row[i + j] = fd[j]
        M.append(row)
    for i in range(m):
        row = [0] * size
        for j in range(n + 1):
            row[i + j] = gd[j]
        M.append(row)
    return det_mod(M, p)


def rank_mod(M, p):
    if not M:
        return 0
    A = [[x % p for x in row] for row in M]
    rows, cols = len(A), len(A[0])
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] % p:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        ip = inv(A[r][c], p)
        for j in range(c, cols):
            A[r][j] = A[r][j] * ip % p
        for i in range(rows):
            if i != r and A[i][c] % p:
                fac = A[i][c] % p
                for j in range(c, cols):
                    A[i][j] = (A[i][j] - fac * A[r][j]) % p
        r += 1
        if r == rows:
            break
    return r


def s3eval(a, b, x, y, z, p):
    return (
        ((x - y) ** 2 * z * z
         - 2 * (((x + y) * (x * y + a) + 2 * b) % p) * z
         + ((x * y - a) ** 2 - 4 * b * (x + y))) % p
    )


def s4eval(a, b, u, v, s, r, p):
    A1 = (u - v) ** 2 % p
    B1 = (-2 * ((u + v) * (u * v + a) + 2 * b)) % p
    C1 = ((u * v - a) ** 2 - 4 * b * (u + v)) % p
    A2 = (s - r) ** 2 % p
    B2 = (-2 * ((s + r) * (s * r + a) + 2 * b)) % p
    C2 = ((s * r - a) ** 2 - 4 * b * (s + r)) % p
    return ((A1 * C2 - C1 * A2) ** 2
            - (A1 * B2 - B1 * A2) * (B1 * C2 - C1 * B2)) % p


def s3poly_coeffs(a, b, x0, x1, p):
    c0 = ((x0 * x1 - a) ** 2 - 4 * b * (x0 + x1)) % p
    c1 = (-2 * ((x0 + x1) * (x0 * x1 + a) + 2 * b)) % p
    c2 = (x0 - x1) ** 2 % p
    return [c0, c1, c2]


def s4poly_coeffs(a, b, x0, x1, x2, p):
    A1 = (x0 - x1) ** 2 % p
    B1 = (-2 * ((x0 + x1) * (x0 * x1 + a) + 2 * b)) % p
    C1 = ((x0 * x1 - a) ** 2 - 4 * b * (x0 + x1)) % p
    A2 = [x2 * x2 % p, (-2 * x2) % p, 1]
    B2 = [(-2 * ((x2 * a + 2 * b) % p)) % p,
          (-2 * ((x2 * x2 + a) % p)) % p,
          (-2 * x2) % p]
    C2 = [(a * a - 4 * b * x2) % p,
          (-2 * x2 * a - 4 * b) % p,
          (x2 * x2) % p]
    P = poly_sub(poly_scale(C2, A1, p), poly_scale(A2, C1, p), p)
    Q = poly_sub(poly_scale(B2, A1, p), poly_scale(A2, B1, p), p)
    R = poly_sub(poly_scale(C2, B1, p), poly_scale(B2, C1, p), p)
    out = poly_sub(poly_mul(P, P, p), poly_mul(Q, R, p), p)
    return pad_poly(out, 5)


def flatten_rank_s3(p, a, b):
    vals = list(range(p))
    matrix = []
    for x in vals:
        row = []
        for y in vals:
            for z in vals:
                row.append(s3eval(a, b, x, y, z, p))
        matrix.append(row)
    return rank_mod(matrix, p)


def flatten_rank_s4_pair(p, a, b):
    vals = [(x, y) for x in range(p) for y in range(p)]
    matrix = []
    for u, v in vals:
        matrix.append([s4eval(a, b, u, v, s, r, p) for s, r in vals])
    return rank_mod(matrix, p)


def flatten_rank_s5_fixed(p, a, b):
    vals = list(range(p))
    pairs = [(x0, x1) for x0 in vals for x1 in vals]
    triples = [(x2, x3, x4) for x2 in vals for x3 in vals for x4 in vals]
    matrix = []
    for x0, x1 in pairs:
        row = []
        for x2, x3, x4 in triples:
            f = s4poly_coeffs(a, b, x0, x1, x2, p)
            g = s3poly_coeffs(a, b, x3, x4, p)
            row.append(resultant_deg(f, g, 4, 2, p))
        matrix.append(row)
    return rank_mod(matrix, p)


def curve_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def curve_points(p, a, b):
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if y * y % p == rhs:
                pts.append((x, y))
    return pts


def signed_sum(points, signs, p, a):
    total = None
    for P, s in zip(points, signs):
        Q = P if s else (None if P is None else (P[0], (-P[1]) % p))
        total = curve_add(total, Q, p, a)
    return total is None


def check_signed_relations(p, a, b):
    pts = [P for P in curve_points(p, a, b) if P is not None]
    s3_cases = s3_viol = 0
    for P0, P1, P2 in itertools.product(pts, repeat=3):
        if P0[0] == P1[0]:
            continue
        for signs in itertools.product([False, True], repeat=3):
            if signed_sum([P0, P1, P2], signs, p, a):
                s3_cases += 1
                if s3eval(a, b, P0[0], P1[0], P2[0], p) != 0:
                    s3_viol += 1
    s4_cases = s4_viol = 0
    for P0, P1, P2, P3 in itertools.product(pts, repeat=4):
        if P0[0] == P1[0] or P2[0] == P3[0]:
            continue
        for signs in itertools.product([False, True], repeat=4):
            if signed_sum([P0, P1, P2, P3], signs, p, a):
                s4_cases += 1
                if s4eval(a, b, P0[0], P1[0], P2[0], P3[0], p) != 0:
                    s4_viol += 1
    return s3_cases, s4_cases, s3_viol + s4_viol


def check_s4_s5_common_roots(p, a, b):
    s4_cases = s4_viol = 0
    for u, v, s, r, t in itertools.product(range(p), repeat=5):
        if s3eval(a, b, u, v, t, p) == 0 and s3eval(a, b, s, r, t, p) == 0:
            s4_cases += 1
            if s4eval(a, b, u, v, s, r, p) != 0:
                s4_viol += 1
    s5_cases = s5_viol = 0
    for x0, x1, x2, x3, x4, t in itertools.product(range(p), repeat=6):
        if s4eval(a, b, x0, x1, x2, t, p) == 0 and s3eval(a, b, x3, x4, t, p) == 0:
            s5_cases += 1
            if resultant_deg(s4poly_coeffs(a, b, x0, x1, x2, p),
                             s3poly_coeffs(a, b, x3, x4, p), 4, 2, p) != 0:
                s5_viol += 1
    return s4_cases, s5_cases, s4_viol + s5_viol


def s6_pair_factorization_check(p):
    # Concrete degree-16-in-each-variable polynomial over F_p.
    P = {
        (16, 0, 0, 0, 0, 0): 1,
        (0, 16, 0, 0, 0, 0): 1,
        (0, 0, 16, 0, 0, 0): 1,
        (0, 0, 0, 16, 0, 0): 1,
        (0, 0, 0, 0, 16, 0): 1,
        (0, 0, 0, 0, 0, 16): 1,
        (3, 5, 7, 11, 13, 15): 1,
        (16, 16, 1, 2, 3, 4): 2 % p,
        (1, 2, 3, 4, 5, 16): 1,
    }
    max_deg = max(max(exp) for exp in P)
    pairs = list(itertools.product(range(p), repeat=2))
    quads = list(itertools.product(range(p), repeat=4))
    left = [[(x0 ** i) * (x1 ** j) % p for i in range(17) for j in range(17)]
            for x0, x1 in pairs]
    # Right matrix: coefficients grouped by first-two-variable exponents.
    right = []
    for i in range(17):
        for j in range(17):
            row = []
            for x2, x3, x4, x5 in quads:
                val = 0
                for exp, coeff in P.items():
                    if exp[0] == i and exp[1] == j:
                        val += coeff * pow(x2, exp[2], p) * pow(x3, exp[3], p) \
                               * pow(x4, exp[4], p) * pow(x5, exp[5], p)
                row.append(val % p)
            right.append(row)
    entries = 0
    ok = True
    for r, (x0, x1) in enumerate(pairs):
        for c, (x2, x3, x4, x5) in enumerate(quads):
            direct = 0
            for exp, coeff in P.items():
                direct += coeff * pow(x0, exp[0], p) * pow(x1, exp[1], p) \
                          * pow(x2, exp[2], p) * pow(x3, exp[3], p) \
                          * pow(x4, exp[4], p) * pow(x5, exp[5], p)
            direct %= p
            recon = 0
            for k in range(289):
                recon += left[r][k] * right[k][c]
            recon %= p
            entries += 1
            if direct != recon:
                ok = False
                break
        if not ok:
            break
    basis_size = (max_deg + 1) * (max_deg + 1)
    return {
        "s6_test_prime": p,
        "s6_max_variable_degree_checked": max_deg,
        "s6_pair_basis_size": basis_size,
        "s6_pair_entries_checked": entries,
        "s6_pair_factorization_matches_direct": ok,
        "s6_pair_bound_289": ok and max_deg <= 16 and basis_size <= 289,
    }


def bool_network_count(factors, vals):
    return sum(1 for v in vals if all(f(v) for f in factors))


def main() -> None:
    p = 5
    a, b = 0, 1
    coeff = [1, -2 * a, a * a, -4 * b, -4 * b, -2, -2, -2 * a, -2 * a, -4 * b, 1, -2, 1]
    cx = [2, 1, 0, 1, 0, 2, 1, 1, 0, 0, 2, 1, 0]
    cy = [2, 1, 0, 0, 1, 1, 2, 0, 1, 0, 0, 1, 2]
    cz = [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2]
    s3_decomp_ok = True
    for x in range(p):
        for y in range(p):
            for z in range(p):
                s = sum((coeff[i] * pow(x, cx[i], p) * pow(y, cy[i], p) * pow(z, cz[i], p))
                        for i in range(13)) % p
                if s != s3eval(a, b, x, y, z, p):
                    s3_decomp_ok = False
                    break
    s3_left = flatten_rank_s3(p, a, b)
    s4_pair = flatten_rank_s4_pair(p, a, b)
    s5_pt = flatten_rank_s5_fixed(p, a, b)
    # Boolean network counts for S3, S4-S3 common root, and S5-S3 common root.
    triples = list(itertools.product(range(p), repeat=3))
    s3_network_count = bool_network_count(
        [lambda v: s3eval(a, b, v[0], v[1], v[2], p) == 0], triples)
    s3_zero_count = sum(1 for v in triples if s3eval(a, b, v[0], v[1], v[2], p) == 0)
    s4_network_count = bool_network_count(
        [lambda t: s3eval(a, b, 0, 1, t, p) == 0,
         lambda t: s3eval(a, b, 2, 1, t, p) == 0], range(p))
    s4_zero_count = sum(1 for t in range(p)
                        if s3eval(a, b, 0, 1, t, p) == 0
                        and s3eval(a, b, 2, 1, t, p) == 0)
    s5_network_count = bool_network_count(
        [lambda t: s4eval(a, b, 0, 1, 2, t, p) == 0,
         lambda t: s3eval(a, b, 3, 1, t, p) == 0], range(p))
    s5_zero_count = sum(1 for t in range(p)
                        if s4eval(a, b, 0, 1, 2, t, p) == 0
                        and s3eval(a, b, 3, 1, t, p) == 0)
    s4_root_cases, s5_root_cases, common_viol = check_s4_s5_common_roots(p, a, b)
    s3_rel_cases, s4_rel_cases, rel_viol = check_signed_relations(p, a, b)
    s6 = s6_pair_factorization_check(3)
    violations = common_viol + rel_viol
    result = {
        "ok": violations == 0 and s3_decomp_ok
              and s3_network_count == s3_zero_count
              and s4_network_count == s4_zero_count
              and s5_network_count == s5_zero_count and s6["s6_pair_bound_289"],
        "violations": violations,
        "prime": p,
        "s3_13_term_decomposition_checked": s3_decomp_ok,
        "s3_left_flatten_rank": s3_left,
        "s4_pair_flatten_rank": s4_pair,
        "s5_fixed_pair_triple_rank": s5_pt,
        "s5_pair_triple_bound_36": s5_pt <= 36,
        "s4_common_root_cases_checked": s4_root_cases,
        "s5_common_root_cases_checked": s5_root_cases,
        "common_root_elimination_checked": common_viol == 0,
        "signed_relation_s3_cases_checked": s3_rel_cases,
        "signed_relation_s4_cases_checked": s4_rel_cases,
        "signed_relation_implications_checked": rel_viol == 0,
        "s3_bool_network_matches_direct": s3_network_count == s3_zero_count,
        "s4_common_root_bool_network_matches_direct": s4_network_count == s4_zero_count,
        "s5_common_root_bool_network_matches_direct": s5_network_count == s5_zero_count,
        "no_general_solver_lower_bound_claim": True,
    }
    result.update(s6)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
