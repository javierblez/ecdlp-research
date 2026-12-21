#!/usr/bin/env python3
"""
Pure-Python stdlib verifier for T-2686 (D-10):
Finite-field Frobenius field-equation reduction (mod X^p - X),
unique reduced-degree multivariate Lagrange interpolation on F_p^2 and F_p^3
for p in {5, 7, 11}, and exact Semaev S_3 reduced evaluations on certified
small prime-field elliptic curves E/F_p.

No o(sqrt(r)) or wall-clock claims are made.
"""
import hashlib
import itertools
import json
import time


def poly_mod_frob(coeffs, p):
    """
    Reduce univariate polynomial coeffs (low-to-high) modulo X^p - X over F_p.
    Uses X^k == X^(1 + (k - 1) mod (p - 1)) for all k >= 1.
    """
    res = [0] * p
    for k, c in enumerate(coeffs):
        c %= p
        if c == 0:
            continue
        if k == 0:
            res[0] = (res[0] + c) % p
        else:
            rk = 1 + ((k - 1) % (p - 1))
            res[rk] = (res[rk] + c) % p
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_eval(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def poly_mul(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            out[i + j] = (out[i + j] + ca * cb) % p
    return out


def lagrange_basis_1d(a, p):
    """Coefficients (length p) of L_a(X) = prod_{b != a} (a - b)^(-1) * (X - b) mod p."""
    poly = [1]
    denom = 1
    for b in range(p):
        if b == a:
            continue
        poly = poly_mul(poly, [(-b) % p, 1], p)
        denom = (denom * (a - b)) % p
    inv_d = pow(denom, -1, p)
    poly = [(c * inv_d) % p for c in poly]
    poly += [0] * (p - len(poly))
    return poly


def mv_interp_coeffs(table, n, p):
    """
    Compute unique reduced-degree coefficients c_{e_0,...,e_{n-1}} (0 <= e_i < p)
    of a function F_p^n -> F_p given as a p^n-length tensor using separable 1D
    Vandermonde/Lagrange transform (O(n * p^(n+1)) time).
    """
    # Precompute 1D matrix M[deg][val] = coeff of X^deg in L_val(X)
    L = [lagrange_basis_1d(a, p) for a in range(p)]
    M = [[L[a][deg] for a in range(p)] for deg in range(p)]
    # Start with flat array indexed in base p
    cur = [v % p for v in table]
    stride = 1
    for axis in range(n):
        nxt = [0] * (p ** n)
        block = stride * p
        for base in range(0, p ** n, block):
            for off in range(stride):
                vals = [cur[base + a * stride + off] for a in range(p)]
                for deg in range(p):
                    s = 0
                    row = M[deg]
                    for a in range(p):
                        s += row[a] * vals[a]
                    nxt[base + deg * stride + off] = s % p
        cur = nxt
        stride = block
    return cur


def mv_eval_tensor(coeffs, x, p):
    """Evaluate reduced-degree multivariate polynomial given as base-p tensor at tuple x."""
    n = len(x)
    # Precompute powers of each coordinate
    cur = coeffs
    stride = 1
    for axis in range(n):
        xi = x[axis]
        pows = [pow(xi, d, p) for d in range(p)]
        nxt = []
        block = stride * p
        for base in range(0, len(cur), block):
            for off in range(stride):
                s = 0
                for d in range(p):
                    s += pows[d] * cur[base + d * stride + off]
                nxt.append(s % p)
        cur = nxt
    assert len(cur) == 1
    return cur[0]


def verify_univariate(p):
    # Test 5 deterministic high-degree polynomials (deg up to 3p + 4)
    ok = True
    for idx in range(5):
        h = hashlib.sha256(f"t2686:uni:{p}:{idx}".encode("ascii")).digest()
        deg = 2 * p + 4 + (idx % 5)
        f = [h[k % len(h)] % p for k in range(deg + 1)]
        red = poly_mod_frob(f, p)
        if len(red) > p:
            ok = False
        for a in range(p):
            if pow(a, p, p) != a or poly_eval(f, a, p) != poly_eval(red, a, p):
                ok = False
        # Verify Lagrange interpolant equals reduced representative identically
        vals = [poly_eval(f, a, p) for a in range(p)]
        lag = mv_interp_coeffs(vals, 1, p)
        while len(lag) > 1 and lag[-1] == 0:
            lag.pop()
        if lag != red:
            ok = False
    return ok


def verify_multivariate(p, n):
    """Verify unique reduced-degree Lagrange interpolation on F_p^n."""
    dim = p ** n
    # Build a deterministic non-trivial function phi: F_p^n -> F_p
    h = hashlib.sha256(f"t2686:mv:{p}:{n}".encode("ascii")).digest()
    phi = [((h[i % len(h)] + 3 * i * i + 7 * i + 1) % p) for i in range(dim)]
    coeffs = mv_interp_coeffs(phi, n, p)
    # Check exact recovery on every point of F_p^n
    # Decode base-p index with axis 0 least-significant (matching stride=1)
    def idx_to_pt(idx):
        pt = []
        for _ in range(n):
            pt.append(idx % p)
            idx //= p
        return tuple(pt)

    all_match = True
    for idx in range(dim):
        pt = idx_to_pt(idx)
        if mv_eval_tensor(coeffs, pt, p) != phi[idx]:
            all_match = False
            break
    # Check vanishing uniqueness: zero function yields identically zero coefficients,
    # and perturbing one single reduced coefficient breaks vanishing!
    zero_coeffs = mv_interp_coeffs([0] * dim, n, p)
    zero_ok = all(c == 0 for c in zero_coeffs)
    perturbed = list(zero_coeffs)
    perturbed[min(dim - 1, p + 1)] = 1
    nonvanish_ok = any(mv_eval_tensor(perturbed, idx_to_pt(i), p) != 0 for i in range(dim))
    return all_match and zero_ok and nonvanish_ok


def semaev_s3(x1, x2, x3, a, b, p):
    """Third Semaev summation polynomial S_3(x1, x2, x3) over F_p for y^2 = x^3 + a*x + b."""
    t1 = ((x1 - x2) ** 2 * x3 * x3) % p
    t2 = (-2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3) % p
    t3 = ((x1 * x2 - a) ** 2 - 4 * b * (x1 + x2)) % p
    return (t1 + t2 + t3) % p


def ec_add(p1, p2, a, p):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def verify_semaev_s3_curve(p, a, b):
    disc = (4 * a ** 3 + 27 * b ** 2) % p
    assert disc != 0
    # Collect all affine points on E(F_p)
    pts_by_x = {}
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pt = (x, y)
                pts.append(pt)
                pts_by_x.setdefault(x, []).append(pt)
    # Build ground-truth collinearity set of (x1, x2, x3)
    collinear = set()
    for P1 in pts:
        for P2 in pts:
            s = ec_add(P1, P2, a, p)
            if s is not None:
                P3 = (s[0], (-s[1]) % p)  # P1 + P2 + P3 = O
                collinear.add((P1[0], P2[0], P3[0]))
    # Check S_3 evaluation table and exact reduced-degree interpolation (degree <= 2 < p)
    table = [0] * (p ** 3)
    s3_matches = 0
    s3_mismatches = 0
    for x3 in range(p):
        for x2 in range(p):
            for x1 in range(p):
                val = semaev_s3(x1, x2, x3, a, b, p)
                table[x1 + p * x2 + p * p * x3] = val
                is_col = (x1, x2, x3) in collinear
                if is_col and val != 0:
                    s3_mismatches += 1
                if is_col and val == 0:
                    s3_matches += 1
    # Verify exact reduced coefficients match S_3 (every variable has degree <= 2 < p)
    coeffs = mv_interp_coeffs(table, 3, p)
    max_deg = 0
    for idx, c in enumerate(coeffs):
        if c != 0:
            d0 = idx % p
            d1 = (idx // p) % p
            d2 = idx // (p * p)
            max_deg = max(max_deg, d0, d1, d2)
    return {
        "p": p,
        "a": a,
        "b": b,
        "affine_points": len(pts),
        "collinear_x_triples": len(collinear),
        "s3_collinear_zeros": s3_matches,
        "s3_collinear_mismatches": s3_mismatches,
        "s3_max_var_deg": max_deg,
        "ok": s3_mismatches == 0 and s3_matches == len(collinear) and max_deg == 2 and max_deg < p,
    }


def main():
    t0 = time.monotonic()
    ps = [5, 7, 11]
    uni_ok = {str(p): verify_univariate(p) for p in ps}
    mv2_ok = {str(p): verify_multivariate(p, 2) for p in ps}
    mv3_ok = {str(p): verify_multivariate(p, 3) for p in ps}

    # Nonsingular short-Weierstrass curves over F_5, F_7, F_11
    curves = [(5, 1, 1), (7, 1, 1), (11, 1, 6)]
    s3_res = [verify_semaev_s3_curve(p, a, b) for (p, a, b) in curves]

    all_ok = (
        all(uni_ok.values())
        and all(mv2_ok.values())
        and all(mv3_ok.values())
        and all(x["ok"] for x in s3_res)
    )
    out = {
        "ok": all_ok,
        "univariate_frob_ok": uni_ok,
        "mv_fp2_interp_unique_ok": mv2_ok,
        "mv_fp3_interp_unique_ok": mv3_ok,
        "semaev_s3_checks": s3_res,
        "elapsed_s": round(time.monotonic() - t0, 3),
        "no_sub_sqrt_claim": True,
        "no_wall_clock_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
