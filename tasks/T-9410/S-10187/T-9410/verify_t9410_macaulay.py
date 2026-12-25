#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9410 (D-10):
Compares exact F_p-ranks and nullities of degree-d (d in {4, 5}, plus bonus
d in {6, 7} and degree-3 difference-system checks) Macaulay matrices of bivariate
Semaev S_3 polynomial systems {S_3(x_1, x_2, c_i) = 0}_{i=1}^m (m in {2, 3, 4})
on j = 0 curves y^2 = x^3 + b vs generic curves y^2 = x^3 + ax + b over
p in {101, 251, 509}.
"""

import json
import random
import sys
import time


SEED = 9410
PRIMES = [101, 251, 509]
M_VALUES = [2, 3, 4]
D_VALUES = [4, 5]
CURVES_PER_FAMILY = 5


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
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


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def s3_eval(x1: int, x2: int, x3: int, a: int, b: int, p: int) -> int:
    t1 = ((x1 - x2) ** 2) * (x3 ** 2)
    t2 = -2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3
    t3 = ((x1 * x2 - a) ** 2) - 4 * b * (x1 + x2)
    return (t1 + t2 + t3) % p


def s3_bivariate_poly(c: int, a: int, b: int, p: int):
    """Exact dict {(e1, e2): coeff mod p} for S_3(x_1, x_2, c):
    (x1 - x2)^2 c^2 - 2((x1 + x2)(x1*x2 + a) + 2b) c + (x1*x2 - a)^2 - 4b(x1 + x2)."""
    c %= p
    c2 = (c * c) % p
    terms = {
        (2, 2): 1 % p,
        (2, 1): (-2 * c) % p,
        (1, 2): (-2 * c) % p,
        (2, 0): c2 % p,
        (0, 2): c2 % p,
        (1, 1): (-2 * c2 - 2 * a) % p,
        (1, 0): (-2 * a * c - 4 * b) % p,
        (0, 1): (-2 * a * c - 4 * b) % p,
        (0, 0): (a * a - 4 * b * c) % p,
    }
    return {k: v for k, v in terms.items() if v != 0}


def poly_eval_biv(poly, x1: int, x2: int, p: int) -> int:
    acc = 0
    for (e1, e2), coeff in poly.items():
        acc = (acc + coeff * pow(x1, e1, p) * pow(x2, e2, p)) % p
    return acc


def monomials_up_to(d: int):
    mons = []
    for tot in range(d, -1, -1):
        for e1 in range(tot, -1, -1):
            mons.append((e1, tot - e1))
    return mons


def build_macaulay_matrix(polys, d: int, p: int):
    """Build exact F_p Macaulay matrix at total degree d:
    rows = x_1^i x_2^j * f_k for every polynomial f_k with i + j + deg(f_k) <= d."""
    cols = monomials_up_to(d)
    col_idx = {m: idx for idx, m in enumerate(cols)}
    ncols = len(cols)
    rows = []
    for poly in polys:
        deg_f = max(e1 + e2 for (e1, e2) in poly.keys())
        max_shift = d - deg_f
        for tot in range(max_shift + 1):
            for i in range(tot + 1):
                j = tot - i
                row = [0] * ncols
                for (e1, e2), coeff in poly.items():
                    row[col_idx[(e1 + i, e2 + j)]] = coeff
                rows.append(row)
    return rows, ncols


def fp_rank(matrix, p: int) -> int:
    """Exact rank over F_p via Gaussian elimination modulo p."""
    if not matrix:
        return 0
    mat = [list(row) for row in matrix]
    nrows = len(mat)
    ncols = len(mat[0])
    rank = 0
    for col in range(ncols):
        pivot = None
        for r in range(rank, nrows):
            if mat[r][col] % p != 0:
                pivot = r
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        inv_piv = pow(mat[rank][col], -1, p)
        piv_row = mat[rank]
        for c in range(col, ncols):
            piv_row[c] = (piv_row[c] * inv_piv) % p
        for r in range(rank + 1, nrows):
            factor = mat[r][col]
            if factor != 0:
                rr = mat[r]
                for c in range(col, ncols):
                    rr[c] = (rr[c] - factor * piv_row[c]) % p
        rank += 1
        if rank == nrows:
            break
    return rank


def j_invariant(a: int, b: int, p: int) -> int:
    num = (1728 * 4 * pow(a, 3, p)) % p
    den = (4 * pow(a, 3, p) + 27 * b * b) % p
    return (num * pow(den, -1, p)) % p


def verify_s3_on_curve(a: int, b: int, p: int) -> bool:
    """Certify S_3(x1, x2, x3) == 0 on an actual non-trivial collinear triple P1 + P2 + P3 = O."""
    pts = []
    for x in range(p):
        y = mod_sqrt((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            pts.append((x, y))
            if len(pts) >= 4:
                break
    if len(pts) < 2:
        return False
    P1, P2 = pts[0], pts[1]
    P12 = ec_add(P1, P2, a, p)
    if P12 is None:
        return False
    P3 = (P12[0], (-P12[1]) % p)
    assert ec_add(P12, P3, a, p) is None
    # Verify both s3_eval and s3_bivariate_poly match identically and vanish on (x1, x2, x3)
    poly = s3_bivariate_poly(P3[0], a, b, p)
    return (
        s3_eval(P1[0], P2[0], P3[0], a, b, p) == 0
        and poly_eval_biv(poly, P1[0], P2[0], p) == 0
    )


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    for p in PRIMES:
        if not is_prime(p):
            violations += 1

    # Primary results across (p, m, d) for j=0 vs generic
    primary_matrices_tested = 0
    s3_soundness_checks = 0
    rank_discrepancies = 0
    summary_flat = {}

    # Also test bonus higher degrees d in {6, 7} and degree-3 difference systems
    bonus_d67_matrices = 0
    bonus_d67_discrepancies = 0
    diff_sys_matrices = 0
    diff_sys_discrepancies = 0

    for p in PRIMES:
        # Select 5 distinct j = 0 curves (a = 0, b != 0)
        j0_bs = rng.sample(range(1, p), CURVES_PER_FAMILY)
        j0_curves = [(0, b) for b in j0_bs]

        # Select 5 distinct generic curves (a != 0, nonsingular, j not in {0, 1728})
        gen_curves = []
        seen_gen = set()
        while len(gen_curves) < CURVES_PER_FAMILY:
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (a, b) in seen_gen:
                continue
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            jv = j_invariant(a, b, p)
            if jv in (0, 1728 % p):
                continue
            seen_gen.add((a, b))
            gen_curves.append((a, b))

        for a, b in j0_curves + gen_curves:
            if not verify_s3_on_curve(a, b, p):
                violations += 1
            s3_soundness_checks += 1

        for m in M_VALUES:
            for d in D_VALUES:
                j0_ranks = []
                gen_ranks = []
                j0_nullities = []
                gen_nullities = []
                ncols_expected = (d + 2) * (d + 1) // 2
                # Theoretical rank: (# monomial shifts of deg <= d - 4) * min(m, 3)
                # since S_3(x1, x2, c) = c^2 P2 + c P1 + P0 spans a 3D space in c.
                shifts = (d - 4 + 2) * (d - 4 + 1) // 2
                theo_rank = shifts * min(m, 3)

                for fam_name, curves_list, rank_acc, null_acc in [
                    ("j0", j0_curves, j0_ranks, j0_nullities),
                    ("gen", gen_curves, gen_ranks, gen_nullities),
                ]:
                    for a, b in curves_list:
                        cs = rng.sample(range(p), m)
                        polys = [s3_bivariate_poly(c, a, b, p) for c in cs]
                        # Verify bivariate polynomial matches s3_eval on random point
                        tx1, tx2 = rng.randrange(p), rng.randrange(p)
                        if poly_eval_biv(polys[0], tx1, tx2, p) != s3_eval(tx1, tx2, cs[0], a, b, p):
                            violations += 1
                        mat, ncols = build_macaulay_matrix(polys, d, p)
                        if ncols != ncols_expected:
                            violations += 1
                        rk = fp_rank(mat, p)
                        rank_acc.append(rk)
                        null_acc.append(ncols - rk)
                        primary_matrices_tested += 1
                        if rk != theo_rank:
                            violations += 1

                if set(j0_ranks) != set(gen_ranks) or len(set(j0_ranks)) != 1:
                    rank_discrepancies += 1

                key = f"p{p}_m{m}_d{d}"
                summary_flat[f"{key}_j0_rank"] = j0_ranks[0]
                summary_flat[f"{key}_gen_rank"] = gen_ranks[0]
                summary_flat[f"{key}_nullity"] = j0_nullities[0]
                summary_flat[f"{key}_match"] = (j0_ranks == gen_ranks)

        # Bonus check: higher Macaulay degrees d in {6, 7} for m = 3 on all 5+5 curves
        for d_hi in (6, 7):
            j0_hi = []
            gen_hi = []
            for curves_list, acc in [(j0_curves, j0_hi), (gen_curves, gen_hi)]:
                for a, b in curves_list:
                    cs = rng.sample(range(p), 3)
                    polys = [s3_bivariate_poly(c, a, b, p) for c in cs]
                    mat, _ = build_macaulay_matrix(polys, d_hi, p)
                    acc.append(fp_rank(mat, p))
                    bonus_d67_matrices += 1
            if set(j0_hi) != set(gen_hi) or len(set(j0_hi)) != 1:
                bonus_d67_discrepancies += 1
            summary_flat[f"p{p}_m3_d{d_hi}_j0_rank"] = j0_hi[0]
            summary_flat[f"p{p}_m3_d{d_hi}_gen_rank"] = gen_hi[0]

        # Bonus check: degree-3 difference system {S_3(x1,x2,c_i) - S_3(x1,x2,c_1)} for m=3 at d=5
        j0_diff = []
        gen_diff = []
        for curves_list, acc in [(j0_curves, j0_diff), (gen_curves, gen_diff)]:
            for a, b in curves_list:
                cs = rng.sample(range(p), 3)
                p0 = s3_bivariate_poly(cs[0], a, b, p)
                diffs = []
                for c in cs[1:]:
                    pc = s3_bivariate_poly(c, a, b, p)
                    df = {}
                    for k in set(p0.keys()) | set(pc.keys()):
                        v = (pc.get(k, 0) - p0.get(k, 0)) % p
                        if v != 0:
                            df[k] = v
                    diffs.append(df)
                mat, _ = build_macaulay_matrix(diffs, 5, p)
                acc.append(fp_rank(mat, p))
                diff_sys_matrices += 1
        if set(j0_diff) != set(gen_diff) or len(set(j0_diff)) != 1:
            diff_sys_discrepancies += 1
        summary_flat[f"p{p}_diff_d5_j0_rank"] = j0_diff[0]
        summary_flat[f"p{p}_diff_d5_gen_rank"] = gen_diff[0]

    verdict = "supports" if (rank_discrepancies == 0 and violations == 0) else "refutes"

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9410_macaulay.py completed in {elapsed:.3f}s\n")

    out = {
        "task": "T-9410",
        "verdict": verdict,
        "primes_tested": PRIMES,
        "m_values": M_VALUES,
        "d_values": D_VALUES,
        "curves_per_family_per_prime": CURVES_PER_FAMILY,
        "total_curves_tested": len(PRIMES) * 2 * CURVES_PER_FAMILY,
        "s3_soundness_checks": s3_soundness_checks,
        "primary_matrices_tested": primary_matrices_tested,
        "primary_rank_discrepancies": rank_discrepancies,
        "bonus_d67_matrices_tested": bonus_d67_matrices,
        "bonus_d67_discrepancies": bonus_d67_discrepancies,
        "diff_system_matrices_tested": diff_sys_matrices,
        "diff_system_discrepancies": diff_sys_discrepancies,
        "violations": violations,
    }
    out.update(summary_flat)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
