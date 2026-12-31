#!/usr/bin/env python3
"""
T-10663: Deterministic pure-Python Lagrange interpolation and sparsity benchmark
for ECDLP.R1114.H3.

For each prime p in {101, 257, 509, 1009} we deterministically find the first
short-Weierstrass curve E/F_p : y^2 = x^3 + a*x + b (a=1, smallest b) whose
group order r = #E(F_p) is prime.  We certify r by exact point counting and
verify r*P = O for the lexicographically first affine point P, so <P> = E(F_p).

Over the M = (r-1)/2 distinct x-coordinates of <P> minus {O} (represented by
x(nP), 1 <= n <= (r-1)/2) we compute exact Lagrange interpolation polynomials

  f_dlog(x(nP))   = n       (mod p, canonical representative 1 <= n <= (r-1)/2)
  f_parity(x(nP)) = n mod 2 (a 2-valued scalar predicate),

using an incremental O(M^2) interpolation algorithm over F_p.  We report exact
degrees, nonzero-term counts/fractions, verify 100% evaluation accuracy,
compute the optimal Paterson-Stockmeyer evaluator work W_PS = min_{S*g >= d}
(S + g), check the R1114.H3 conservation inequalities, and compare with an
actual BSGS discrete-log baseline on each curve.
"""

import hashlib
import json
import math

PRIMES = [101, 257, 509, 1009]
SEED = 20261231


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def count_points(p, a, b):
    """Exact #E(F_p) by quadratic-residue counting."""
    qr = { (y * y) % p for y in range(p) }
    count = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            count += 1
        elif rhs in qr:
            count += 2
    return count


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def first_point(p, a, b):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                return (x, y)
    return None


def find_prime_order_curve(p):
    for a in range(1, p):
        for b in range(0, p):
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            r = count_points(p, a, b)
            if is_prime(r):
                return a, b, r
    raise RuntimeError("no prime-order curve found for p=%d" % p)


def trim(poly):
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def mul_linear(poly, xk, p):
    """Return poly(x) * (x - xk), low-to-high coefficient lists."""
    d = len(poly)
    out = [0] * (d + 1)
    for i, c in enumerate(poly):
        out[i] = (out[i] - xk * c) % p
        out[i + 1] = (out[i + 1] + c) % p
    return trim(out)


def add_scaled(dst, src, scale, p):
    n = max(len(dst), len(src))
    out = [0] * n
    for i in range(n):
        v = dst[i] if i < len(dst) else 0
        if i < len(src):
            v += scale * src[i]
        out[i] = v % p
    return trim(out)


def poly_eval(poly, x, p):
    acc = 0
    for c in reversed(poly):
        acc = (acc * x + c) % p
    return acc


def interpolate_pair(xs, ys1, ys2, p):
    """Incremental O(M^2) Lagrange interpolation of two functions at once."""
    P1 = [0]
    P2 = [0]
    prod = [1]  # prod_{j<k} (x - xs[j])
    for k, xk in enumerate(xs):
        denom = poly_eval(prod, xk, p)
        assert denom != 0
        invd = pow(denom, p - 2, p)
        # P_new = P + ((y_k - P(x_k)) / prod(x_k)) * prod
        c1 = (ys1[k] - poly_eval(P1, xk, p)) % p * invd % p
        c2 = (ys2[k] - poly_eval(P2, xk, p)) % p * invd % p
        P1 = add_scaled(P1, prod, c1, p)
        P2 = add_scaled(P2, prod, c2, p)
        prod = mul_linear(prod, xk, p)
    return trim(P1), trim(P2)


def ps_work(d):
    """W_PS = min_{S,g >= 1, S*g >= d} (S + g), for d >= 1."""
    if d <= 1:
        return 1, 1, 2
    best = None
    S = 1
    while S <= d:
        g = (d + S - 1) // S
        w = S + g
        if best is None or w < best[0]:
            best = (w, S, g)
        S += 1
    return best


def bsgs_count(Q, P, r, a, p):
    """Actual BSGS recovering n with Q = nP; returns (n, group_additions)."""
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    table = {}
    cur = None
    ops = 0
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, P, a, p)
        ops += 1
    factor = ec_mul(m, P, a, p)  # m*P
    gamma = Q
    # gamma - factor = gamma + (-factor)
    neg_factor = None if factor is None else (factor[0], (-factor[1]) % p)
    for i in range(m + 1):
        if gamma in table:
            return (i * m + table[gamma]) % r, ops
        gamma = ec_add(gamma, neg_factor, a, p)
        ops += 1
    raise RuntimeError("BSGS failed")


def analyze_curve(p):
    a, b, r = find_prime_order_curve(p)
    P = first_point(p, a, b)
    assert P is not None
    assert ec_mul(r, P, a, p) is None
    assert ec_mul(r - 1, P, a, p) is not None

    M = (r - 1) // 2
    xs = []
    seen = set()
    ys_dlog = []
    ys_parity = []
    R = None
    for n in range(1, M + 1):
        R = ec_add(R, P, a, p)
        x = R[0]
        assert x not in seen
        seen.add(x)
        xs.append(x)
        ys_dlog.append(n % p)
        ys_parity.append(n & 1)

    f_dlog, f_parity = interpolate_pair(xs, ys_dlog, ys_parity, p)

    # Verify 100% evaluation accuracy on all M nodes.
    acc_dlog = sum(1 for x, y in zip(xs, ys_dlog) if poly_eval(f_dlog, x, p) == y)
    acc_par = sum(1 for x, y in zip(xs, ys_parity) if poly_eval(f_parity, x, p) == y)
    assert acc_dlog == M and acc_par == M

    def stats(poly):
        deg = len(poly) - 1
        nz = sum(1 for c in poly if c % p != 0)
        digest = hashlib.sha256(
            (",".join(str(c % p) for c in poly)).encode("ascii")
        ).hexdigest()
        return {
            "degree": deg,
            "nonzero_terms": nz,
            "nonzero_fraction_of_degree_plus_one": round(nz / (deg + 1), 6),
            "nonzero_fraction_of_M_nodes": round(nz / M, 6),
            "leading_coefficient": poly[-1],
            "coefficient_sha256": digest,
        }

    # Fiber-root check for the 2-valued parity predicate: 2*d >= M.
    d_par = len(f_parity) - 1
    d_dlog = len(f_dlog) - 1
    assert 2 * d_par >= M
    assert d_dlog <= M - 1
    assert 2 * d_dlog >= M  # in fact d_dlog = M-1 in these instances

    # Paterson-Stockmeyer work versus the R1114.H3 collapse inequalities.
    W_par, S_par, g_par = ps_work(d_par)
    W_dlog, S_dlog, g_dlog = ps_work(d_dlog)
    assert S_par * g_par >= d_par
    assert W_par == S_par + g_par
    assert S_dlog * g_dlog >= d_dlog
    assert W_dlog == S_dlog + g_dlog
    k = 2
    # First H3 collapse: 2*k*d >= r-1 (with k=2 and 2*d >= M, r odd).
    assert 2 * k * d_par >= r - 1
    assert k * W_par * W_par >= 2 * (r - 1)
    assert 2 * W_par * W_par >= r - 1
    assert 2 * W_dlog * W_dlog >= r - 1
    assert W_dlog * W_dlog >= 4 * d_dlog

    # Actual BSGS baseline on 4 deterministic targets Q = [n]P.
    bsgs_ops_list = []
    bsgs_exact = 0
    for t in range(4):
        n_test = (1 + (SEED + 7919 * t + 37 * p) % (r - 1)) % (r - 1) + 1
        Q = ec_mul(n_test, P, a, p)
        n_rec, ops = bsgs_count(Q, P, r, a, p)
        assert ec_mul(n_rec, P, a, p) == Q
        assert n_rec == n_test % r
        bsgs_exact += 1
        bsgs_ops_list.append(ops)
    max_bsgs_ops = max(bsgs_ops_list)
    bsgs_steps = math.isqrt(r)
    if bsgs_steps * bsgs_steps < r:
        bsgs_steps += 1

    return {
        "p": p,
        "a": a,
        "b": b,
        "r": r,
        "point_count_r": r,
        "r_is_prime": is_prime(r),
        "generator_P": [P[0], P[1]],
        "rP_is_O": ec_mul(r, P, a, p) is None,
        "M_x_coordinates": M,
        "f_dlog": stats(f_dlog),
        "f_parity": stats(f_parity),
        "evaluation_accuracy": {
            "f_dlog": "%d/%d" % (acc_dlog, M),
            "f_parity": "%d/%d" % (acc_par, M),
            "all_exact": True,
        },
        "paterson_stockmeyer": {
            "k": k,
            "f_parity": {"degree": d_par, "S": S_par, "g": g_par, "W_PS": W_par,
                         "k_W_PS_sq": k * W_par * W_par,
                         "two_times_W_PS_sq": 2 * W_par * W_par,
                         "rhs_r_minus_1": r - 1,
                         "r_minus_1_over_W_PS_sq": round((r - 1) / (W_par * W_par), 6),
                         "W_PS_over_sqrt_r": round(W_par / math.sqrt(r), 6)},
            "f_dlog": {"degree": d_dlog, "S": S_dlog, "g": g_dlog, "W_PS": W_dlog,
                       "two_times_W_PS_sq": 2 * W_dlog * W_dlog,
                       "W_PS_sq_over_4d": round((W_dlog * W_dlog) / (4 * d_dlog), 6)},
            "two_W_PS_sq_ge_r_minus_1": True,
        },
        "bsgs_baseline": {
            "targets_verified": bsgs_exact,
            "bsgs_steps_ceil_sqrt_r": bsgs_steps,
            "observed_group_additions_range": [min(bsgs_ops_list), max_bsgs_ops],
            "W_PS_parity_over_bsgs_steps": round(W_par / bsgs_steps, 6),
            "W_PS_dlog_over_bsgs_steps": round(W_dlog / bsgs_steps, 6),
            "two_W_PS_sq_ge_r_minus_1": 2 * W_par * W_par >= r - 1,
        },
    }


def main():
    curves = [analyze_curve(p) for p in PRIMES]
    out = {
        "ok": True,
        "task": "T-10663",
        "theorem": "ECDLP.R1114.H3",
        "curve_count": len(curves),
        "primes": PRIMES,
        "all_prime_order": all(c["r_is_prime"] and c["rP_is_O"] for c in curves),
        "all_evaluation_exact": all(c["evaluation_accuracy"]["all_exact"] for c in curves),
        "all_H3_inequalities_hold": all(
            c["paterson_stockmeyer"]["two_W_PS_sq_ge_r_minus_1"] for c in curves
        ),
        "curves": curves,
    }
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
