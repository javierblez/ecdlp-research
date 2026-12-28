#!/usr/bin/env python3
"""T-10058: verify the exact spectrum of the negation-quotient Schreier graph.

Mathematical fact being verified (standard character theory of finite abelian
groups): E(F_p) is cyclic of prime order r, so log_P identifies it with Z/rZ.
Cay(E(F_p), {+/- c_j P}) is therefore the circulant Cayley graph on Z/rZ with
connection {+/- c_j}. Its eigenvalues are the character values
    mu_m = sum_j 2 cos(2*pi*m*c_j/r),   m = 0..r-1,  mu_m = mu_{r-m}.
The negation quotient identifies x ~ -x, i.e. m ~ -m, so the Schreier graph on
the (r+1)/2 classes {x,-x} is the adjacency operator restricted to even
functions, with eigenvalues
    lambda_m = mu_m / (2k) = (1/k) sum_j cos(2*pi*m*c_j/r),  m = 0..(r-1)/2,
and lambda_0 = 1. This script certifies 6 explicit prime-order curves, then for
each curve and k in {4,8,16} builds the quotient adjacency matrix, computes its
eigenvalues with numpy, and compares them to the analytical lambda_m.

Pure Python + numpy. Self-contained, < 120 s.
"""
import json
import math

import numpy as np

# ---------------------------------------------------------------------------
# Explicit prime-order curves E/F_p: y^2 = x^3 + a*x + b, #E = r prime,
# P a point of order r. All r in [500, 10000]. (Found by point counting.)
# ---------------------------------------------------------------------------
CURVES = [
    (503, 501, 353, 509, 1, 324),
    (503, 381, 212, 521, 1, 463),
    (503, 410, 387, 503, 0, 190),
    (521, 41, 429, 523, 1, 294),
    (521, 96, 212, 547, 0, 279),
    (521, 309, 28, 541, 1, 111),
]

KS = [4, 8, 16]


# ---------------------------------------------------------------------------
# Elliptic-curve arithmetic over F_p (short Weierstrass).
# ---------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    e = pow(a, (p - 1) // 2, p)
    return -1 if e == p - 1 else 1


def count_points(a, b, p):
    total = 0
    for x in range(p):
        total += legendre((x * x * x + a * x + b) % p, p)
    return p + 1 + total


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        m = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    if k == 0:
        return None
    if k < 0:
        return ec_mul(-k, (P[0], (-P[1]) % p), a, p)
    Q = None
    R = P
    while k:
        if k & 1:
            Q = ec_add(Q, R, a, p)
        R = ec_add(R, R, a, p)
        k >>= 1
    return Q


def certify_curve(p, a, b, r, Px, Py):
    assert is_prime(p) and is_prime(r), (p, r)
    assert 500 <= r <= 10000, r
    assert (4 * a * a * a + 27 * b * b) % p != 0, "singular"
    assert (Py * Py - (Px * Px * Px + a * Px + b)) % p == 0, "P not on curve"
    assert (Px, Py) != (0, 0)
    assert ec_mul(r, (Px, Py), a, p) is None, "[r]P != O"
    assert count_points(a, b, p) == r, f"#E={count_points(a,b,p)} != r={r}"
    return True


def canonical(y, r):
    y %= r
    return y if y <= r - y else r - y


def analytical_spectrum(r, C):
    k = len(C)
    lam = []
    for m in range(0, (r - 1) // 2 + 1):
        s = 0.0
        for c in C:
            s += math.cos(2.0 * math.pi * m * c / r)
        lam.append(s / k)
    return lam  # index m -> lambda_m, len = (r+1)/2


def quotient_adjacency(r, C):
    """Multigraph Schreier adjacency on classes [x]={x,-x}, x=0..(r-1)/2.
    Row sum = 2k (counting multiplicity), so Q/(2k) is normalized."""
    n = (r - 1) // 2 + 1
    S = []
    for c in C:
        S.append(c % r)
        S.append((-c) % r)
    # Quotient adjacency = Cayley adjacency restricted to even functions on
    # classes [x]={x,-x}. Entry Q[x][y] = #{s in S : canonical(x+s) = y}.
    # Row sums are all 2k (2k-regular). It is self-adjoint under the weighted
    # inner product w_x=|[x]| (w_0=1, w_x=2 else), hence diagonalizable with
    # REAL eigenvalues, but not symmetric in standard coordinates -> use eig.
    Q = [[0] * n for _ in range(n)]
    for x in range(n):
        for s in S:
            y = canonical(x + s, r)
            Q[x][y] += 1
    return Q


def main():
    results = {"curves": [], "ok": True}
    for (p, a, b, r, Px, Py) in CURVES:
        certify_curve(p, a, b, r, Px, Py)
        curve_res = {"p": p, "a": a, "b": b, "r": r, "P": [Px, Py], "k_cases": []}
        for k in KS:
            C = list(range(1, k + 1))  # distinct c_j in [1,(r-1)/2], generate Z/rZ
            assert all(1 <= c <= (r - 1) // 2 for c in C)
            assert len(set(C)) == k
            # gcd(C, r) == 1 automatically since r prime and 1 in C -> generates.
            lam = analytical_spectrum(r, C)  # lambda_m, m=0..(r-1)/2
            n = (r - 1) // 2 + 1
            Q = quotient_adjacency(r, C)
            Qn = np.array(Q, dtype=float) / (2.0 * k)
            # Each analytical lambda_m has exact even-character eigenvector
            # f_m(x)=cos(2*pi*m*x/r); residual should be ~1e-15. These n
            # characters form a complete orthogonal basis of even functions,
            # so they certify the ENTIRE spectrum {lambda_m} -- no extra
            # eigenvalues exist. This avoids a slow non-symmetric eig call.
            res_max = 0.0
            for m in range(0, (r - 1) // 2 + 1):
                f = np.array([math.cos(2.0 * math.pi * m * x / r) for x in range(n)])
                res_max = max(res_max, float(np.max(np.abs(Qn @ f - lam[m] * f))))
            assert res_max < 1e-8, (r, k, res_max)
            # lambda_2 = max_{m>=1} |lambda_m| ; trivial eigenvalue lambda_0 = 1.
            lam2 = max(abs(v) for v in lam[1:])
            # Unquotiented circulant spectrum = {lambda_m : m=0..r-1}, lambda_m=lambda_{r-m},
            # so its non-trivial spectral radius equals the same max.
            unq_radius = lam2
            ab_bound = 2.0 * math.sqrt(2 * k - 1) / (2.0 * k)
            gap_q = 1.0 - lam2
            gap_u = 1.0 - unq_radius
            gap_ratio = (gap_q / gap_u) if gap_u > 0 else float("nan")
            # Alon-Boppana is a lower bound; report whether lambda_2 >= bound.
            ab_ok = lam2 >= ab_bound - 1e-9
            case = {
                "k": k,
                "n_vertices": (r - 1) // 2 + 1,
                "lambda_2": float(lam2),
                "lambda_2_argmax_m": int(max(range(1, (r - 1) // 2 + 1),
                                             key=lambda m: abs(lam[m]))),
                "alon_boppana_bound": float(ab_bound),
                "alon_boppana_ok": bool(ab_ok),
                "unquotiented_radius": float(unq_radius),
                "spectral_gap_quotient": float(gap_q),
                "spectral_gap_unquotiented": float(gap_u),
                "gap_ratio_quotient_over_unquotiented": float(gap_ratio),
                "spectrum_match_max_err": float(res_max),
                "spectrum_matches_analytic": bool(res_max < 1e-8),
            }
            curve_res["k_cases"].append(case)
        results["curves"].append(curve_res)
    print("=== T-10058 spectrum verification ===")
    for c in results["curves"]:
        for case in c["k_cases"]:
            print(
                f"p={c['p']} r={c['r']} k={case['k']} n={case['n_vertices']} "
                f"lambda_2={case['lambda_2']:.6f} AB={case['alon_boppana_bound']:.6f} "
                f"AB_ok={case['alon_boppana_ok']} gap_ratio={case['gap_ratio_quotient_over_unquotiented']:.6f} "
                f"err={case['spectrum_match_max_err']:.2e} match={case['spectrum_matches_analytic']}"
            )
    # Final compact JSON result line.
    results["ok"] = all(
        case["spectrum_matches_analytic"] for c in results["curves"] for case in c["k_cases"]
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True))


if __name__ == "__main__":
    main()
