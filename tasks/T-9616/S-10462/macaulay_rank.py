"""T-9616: Exact F_p Macaulay-matrix rank test for symmetric-compressed Semaev S_3.

Tests the hypothesis that the vanishing of a = 0 on j = 0 curves causes NO
Macaulay-matrix rank drop / early degree-of-regularity collapse relative to
general short-Weierstrass curves (a != 0).

System: { F1 = S_3_tilde(e1, e2; x_R), F2 = e1^2 + c1 e1 e2 + c2 e2^2 + c3 e1 + c4 e2 + c5 }
  F1(e1,e2) = (e1^2 - 4 e2) x_R^2 - 2 (e1 e2 + a e1 + 2 b) x_R + (e2 - a)^2 - 4 b e1

Macaulay matrix M_d over F_p: rows = m * F1 and m * F2 for all monomials m of
degree <= d-2; columns = monomials of total degree <= d in (e1, e2).
Exact rank computed by Gaussian elimination over F_p.

Expected ranks for a regular sequence of two quadrics in F_p[e1,e2]:
  d=2 -> 2,  d=3 -> 6,  d=4 -> 11.

Curves:
  E0: y^2 = x^3 + 7     (j = 0, a = 0, b = 7)
  E1: y^2 = x^3 + x + 27 (general, a = 1, b = 27)

Primes p in {1009, 4001, 8009}, 50 deterministic x_R in F_p^* per curve
(fixed seed). Pure Python, runs well under 20 s.
"""

import json
import random


# ---------------------------------------------------------------------------
# Exact linear algebra over F_p
# ---------------------------------------------------------------------------

def rank_mod_p(matrix, p):
    """Exact rank of a matrix over F_p via Gaussian elimination."""
    if not matrix:
        return 0
    nrows = len(matrix)
    ncols = len(matrix[0])
    M = [[int(v) % p for v in row] for row in matrix]
    rank = 0
    for col in range(ncols):
        piv = -1
        for r in range(rank, nrows):
            if M[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        inv = pow(M[rank][col], p - 2, p)
        for c in range(col, ncols):
            M[rank][c] = (M[rank][c] * inv) % p
        for r in range(nrows):
            if r != rank and M[r][col] != 0:
                factor = M[r][col]
                for c in range(col, ncols):
                    M[r][c] = (M[r][c] - factor * M[rank][c]) % p
        rank += 1
        if rank == nrows:
            break
    return rank


# ---------------------------------------------------------------------------
# Monomials in (e1, e2)
# ---------------------------------------------------------------------------

def monoms_upto(k):
    """All monomials (i, j) = e1^i e2^j with i + j <= k, by degree then i desc."""
    res = []
    for deg in range(k + 1):
        for i in range(deg, -1, -1):
            res.append((i, deg - i))
    return res


def mul_monomial(poly, m, p):
    """Multiply polynomial (dict (i,j)->coeff) by monomial e1^m[0] e2^m[1] over F_p."""
    out = {}
    for (i, j), v in poly.items():
        key = (i + m[0], j + m[1])
        out[key] = (out.get(key, 0) + v) % p
    return {k: v for k, v in out.items() if v != 0}


# ---------------------------------------------------------------------------
# The two polynomials
# ---------------------------------------------------------------------------

def make_F1(x_R, a, b, p):
    """Semaev S_3 in symmetric variables, expanded over F_p."""
    x2 = (x_R * x_R) % p
    return {
        (2, 0): x2 % p,                        # x_R^2 e1^2
        (1, 1): (-2 * x_R) % p,                # -2 x_R e1 e2
        (0, 2): 1 % p,                         # e2^2
        (1, 0): (-(2 * a * x_R + 4 * b)) % p,  # -(2 a x_R + 4 b) e1
        (0, 1): (-(4 * x2 + 2 * a)) % p,       # -(4 x_R^2 + 2 a) e2
        (0, 0): (a * a - 4 * b * x_R) % p,     # a^2 - 4 b x_R
    }


def make_F2(p):
    """Generic quadratic with deterministic nonzero coefficients mod p."""
    # p > 5 so 1..5 are all nonzero mod p
    return {(2, 0): 1, (1, 1): 2, (0, 2): 3, (1, 0): 4, (0, 1): 5, (0, 0): 6}


def macaulay_matrix(F1, F2, d, p):
    """Build M_d: rows m*F1, m*F2 for deg(m) <= d-2; columns monomials deg <= d."""
    cols = monoms_upto(d)
    col_index = {m: k for k, m in enumerate(cols)}
    rows = []
    for m in monoms_upto(d - 2):
        rows.append(mul_monomial(F1, m, p))
        rows.append(mul_monomial(F2, m, p))
    M = []
    for rowpoly in rows:
        row = [0] * len(cols)
        for m, v in rowpoly.items():
            row[col_index[m]] = v % p
        M.append(row)
    return M


# ---------------------------------------------------------------------------
# Deterministic target generation
# ---------------------------------------------------------------------------

def deterministic_xRs(p, count=50, seed=20240616):
    """count distinct nonzero x_R in F_p, fixed seed, deterministic across curves."""
    rng = random.Random(seed)
    xs = set()
    while len(xs) < count:
        xs.add(rng.randrange(1, p))
    return sorted(xs)


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------

EXPECTED = {2: 2, 3: 6, 4: 11}
PRIMES = [1009, 4001, 8009]
CURVES = [
    ("j0_a0", 0, 7),      # E0: y^2 = x^3 + 7,  j = 0
    ("general", 1, 27),   # E1: y^2 = x^3 + x + 27
]


def run():
    results = []
    all_match = True
    details = []

    for p in PRIMES:
        xRs = deterministic_xRs(p)
        for label, a, b in CURVES:
            F2 = make_F2(p)
            for x_R in xRs:
                F1 = make_F1(x_R, a, b, p)
                entry = {
                    "p": p,
                    "curve": label,
                    "a": a,
                    "b": b,
                    "x_R": x_R,
                    "ranks": {},
                    "expected": dict(EXPECTED),
                    "match": True,
                }
                for d in (2, 3, 4):
                    M = macaulay_matrix(F1, F2, d, p)
                    r = rank_mod_p(M, p)
                    entry["ranks"][str(d)] = r
                    if r != EXPECTED[d]:
                        entry["match"] = False
                        all_match = False
                results.append(entry)
                details.append(entry)

    verdict = "supports" if all_match else "refutes"
    summary = {
        "hypothesis": "a=0 on j=0 curves causes no Macaulay-rank drop vs general curves",
        "primes": PRIMES,
        "curves": [c[0] for c in CURVES],
        "n_targets_per_curve": 50,
        "degrees": [2, 3, 4],
        "expected_ranks": EXPECTED,
        "total_combinations": len(results),
        "all_match_generic": all_match,
        "verdict": verdict,
        "details": details,
    }
    print(json.dumps(summary))
    return summary


if __name__ == "__main__":
    run()
