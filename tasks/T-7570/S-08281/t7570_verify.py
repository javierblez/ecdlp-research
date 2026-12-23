#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7570 (division polynomials and Coppersmith bound collapse).

On the explicit 64-bit prime-order curve
    p = 9223372036854780139, E: y^2 = x^3 + 10,
    r = 9223372038715001281, G = (4, 9123051109461534587):

  (1) recursively computes exact univariate division polynomials
      psi_k(x), phi_k(x) for k = 2..8, verifies deg(phi_k - x_Q denom_k) = k^2
      and exact vanishing at x(P) for Q = [k]P;
  (2) implements univariate Howgrave-Graham / Coppersmith LLL to recover
      small roots x(P) < p^(1/k^2) for k=2 (d=4) and k=3 (d=9);
  (3) tabulates p^(1/k^2) for k=2..10 on 64-bit and 256-bit primes and
      verifies the bound drops below 2 at k=ceil(sqrt(log2 p)) (8 and 16).

Emits one structured ECDLP_RESULT_JSON line.
"""
from __future__ import annotations

import json
import math
import time
from fractions import Fraction

P = 9223372036854780139
CURVE_A = 0
CURVE_B = 10
R = 9223372038715001281
G = (4, 9123051109461534587)
SECP_P = 2 ** 256 - 2 ** 32 - 977


# ---------------------- polynomial arithmetic mod P ----------------------
def ptrim(a, p=P):
    a = [x % p for x in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def pzero(a):
    return len(a) == 1 and a[0] == 0


def padd(a, b, p=P):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(n):
        out[i] = ((a[i] if i < len(a) else 0) +
                  (b[i] if i < len(b) else 0)) % p
    return ptrim(out, p)


def psub(a, b, p=P):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(n):
        out[i] = ((a[i] if i < len(a) else 0) -
                  (b[i] if i < len(b) else 0)) % p
    return ptrim(out, p)


def pmul(a, b, p=P):
    if pzero(a) or pzero(b):
        return [0]
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] = (out[i + j] + ai * bj) % p
    return ptrim(out, p)


def pscale(a, c, p=P):
    return ptrim([(x * c) % p for x in a], p)


def pdiv_exact(a, b, p=P):
    a = ptrim(a, p)
    b = ptrim(b, p)
    assert not pzero(b)
    if len(a) < len(b):
        return [0], a
    inv_lead = pow(b[-1], -1, p)
    q = [0] * (len(a) - len(b) + 1)
    r = a[:]
    for deg in range(len(a) - len(b), -1, -1):
        coeff = r[deg + len(b) - 1] * inv_lead % p
        q[deg] = coeff
        if coeff:
            for j in range(len(b)):
                r[deg + j] = (r[deg + j] - coeff * b[j]) % p
    r = ptrim(r, p)
    return ptrim(q, p), r


def peval_mod(a, x, p=P):
    res = 0
    for c in reversed(a):
        res = (res * x + c) % p
    return res


def peval_int(a, x):
    res = 0
    for c in reversed(a):
        res = res * x + c
    return res


# ------------------ division polynomials in coordinate ring ------------------
FPOLY = [CURVE_B % P, CURVE_A % P, 0, 1]  # x^3 + A x + B low-to-high


def psi_is_zero(pair):
    return pzero(pair[1])


def psi_mul(A, B):
    e1, p1 = A
    e2, p2 = B
    if psi_is_zero(A) or psi_is_zero(B):
        return (0, [0])
    prod = pmul(p1, p2)
    e = e1 + e2
    while e >= 2:
        prod = pmul(prod, FPOLY)
        e -= 2
    return (e, prod)


def psi_sub(A, B):
    assert A[0] == B[0], (A[0], B[0])
    if psi_is_zero(A):
        return (B[0], pscale(B[1], -1))
    if psi_is_zero(B):
        return A
    return (A[0], psub(A[1], B[1]))


def psi_pow(A, n):
    if n == 0:
        return (0, [1])
    out = (0, [1])
    base = A
    while n:
        if n & 1:
            out = psi_mul(out, base)
        base = psi_mul(base, base)
        n >>= 1
    return out


def psi_div_2y(A):
    """Divide a coordinate-ring pair value by 2y (exact)."""
    e, poly = A
    inv2 = pow(2, -1, P)
    if e == 1:
        return (0, pscale(poly, inv2))
    else:
        q, rem = pdiv_exact(poly, FPOLY)
        assert pzero(rem)
        return (1, pscale(q, inv2))


def build_division_polynomials(max_n: int = 10):
    psi = [None] * (max_n + 1)
    psi[0] = (0, [0])
    psi[1] = (0, [1])
    psi[2] = (1, [2 % P])
    # psi_3 = 3x^4 + 6A x^2 + 12B x - A^2
    psi[3] = (0, ptrim([
        (-CURVE_A * CURVE_A) % P,
        (12 * CURVE_B) % P,
        (6 * CURVE_A) % P,
        0,
        3 % P,
    ]))
    # psi_4 = 4y (x^6 + 5A x^4 + 20B x^3 - 5A^2 x^2 - 4AB x - 8B^2 - A^3)
    bracket = [
        (-8 * CURVE_B * CURVE_B - CURVE_A ** 3) % P,
        (-4 * CURVE_A * CURVE_B) % P,
        (-5 * CURVE_A * CURVE_A) % P,
        (20 * CURVE_B) % P,
        (5 * CURVE_A) % P,
        0,
        1,
    ]
    psi[4] = (1, pscale(bracket, 4))
    for n in range(5, max_n + 1):
        if n % 2 == 1:
            m = (n - 1) // 2
            t1 = psi_mul(psi[m + 2], psi_pow(psi[m], 3))
            t2 = psi_mul(psi[m - 1], psi_pow(psi[m + 1], 3))
            psi[n] = psi_sub(t1, t2)
        else:
            m = n // 2
            r1 = psi_mul(psi[m + 2], psi_pow(psi[m - 1], 2))
            r2 = psi_mul(psi[m - 2], psi_pow(psi[m + 1], 2))
            R = psi_sub(r1, r2)
            prod = psi_mul(psi[m], R)
            psi[n] = psi_div_2y(prod)
    return psi


def psi_squared_poly(pair):
    """Standard psi_n(x,y)^2 as univariate polynomial in F_p[x]."""
    e, poly = pair
    sq = pmul(poly, poly)
    if e == 1:
        sq = pmul(sq, FPOLY)
    return sq


def phi_poly(n, psi):
    """Numerator phi_n(x) = x psi_n^2 - psi_{n-1} psi_{n+1}."""
    sq = psi_squared_poly(psi[n])
    num = pmul([0, 1], sq)
    cross_pair = psi_mul(psi[n - 1], psi[n + 1])
    assert cross_pair[0] == 0
    return psub(num, cross_pair[1])


# ------------------------------ elliptic ops ------------------------------
def ec_add(Pt, Qt, p=P, a=CURVE_A):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def ec_mul(k, Pt, p=P, a=CURVE_A):
    Rr = None
    Q = Pt
    while k:
        if k & 1:
            Rr = ec_add(Rr, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return Rr


def sqrt_mod_p3(a, p=P):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    y = pow(a, (p + 1) // 4, p)
    assert y * y % p == a
    return y


# ------------------------------ exact LLL ------------------------------
def round_frac(x: Fraction) -> int:
    n, d = x.numerator, x.denominator
    if n >= 0:
        return (2 * n + d) // (2 * d)
    return -((-2 * n + d) // (2 * d))


def gram_schmidt(B):
    n = len(B)
    m = len(B[0])
    Bstar = []
    mu = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    norms = [Fraction(0)] * n
    for i in range(n):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            num = sum(Fraction(B[i][k]) * Bstar[j][k] for k in range(m))
            mu[i][j] = num / norms[j]
            mij = mu[i][j]
            if mij:
                v = [v[k] - mij * Bstar[j][k] for k in range(m)]
        Bstar.append(v)
        norms[i] = sum(x * x for x in v)
    return Bstar, mu, norms


def lll(B, delta=Fraction(3, 4)):
    B = [row[:] for row in B]
    n = len(B)
    m = len(B[0])
    _Bstar, mu, norms = gram_schmidt(B)
    k = 1
    iters = 0
    half = Fraction(1, 2)
    while k < n:
        iters += 1
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > half:
                q = round_frac(mu[k][j])
                if q:
                    rowk = B[k]
                    rowj = B[j]
                    B[k] = [rowk[i] - q * rowj[i] for i in range(m)]
                    for i in range(j):
                        mu[k][i] -= q * mu[j][i]
                    mu[k][j] -= q
        if norms[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * norms[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu_kk1 = mu[k][k - 1]
            Bprev = norms[k - 1]
            Bk = norms[k]
            newnormprev = Bk + mu_kk1 * mu_kk1 * Bprev
            beta = mu_kk1 * Bprev / newnormprev
            row_k = mu[k][:]
            row_prev = mu[k - 1][:]
            for i in range(k + 1, n):
                old_prev = mu[i][k - 1]
                old_k = mu[i][k]
                mu[i][k - 1] = old_prev * beta + old_k * (1 - mu_kk1 * beta)
                mu[i][k] = old_prev - old_k * mu_kk1
            for j in range(k - 1):
                mu[k - 1][j] = row_k[j]
                mu[k][j] = row_prev[j]
            mu[k][k - 1] = beta
            norms[k - 1] = newnormprev
            norms[k] = Bprev * Bk / newnormprev
            k = max(k - 1, 1)
        if iters > 200000:
            raise RuntimeError("LLL iteration limit exceeded")
    return B, iters


# -------------------- univariate Howgrave-Graham Coppersmith --------------------
def int_poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] += ai * bj
    return out


def make_monic_mod_p(F):
    F = ptrim(F)
    inv = pow(F[-1], -1, P)
    return [(c * inv) % P for c in F]


def coppersmith_small_roots(F, X, m_param=2, max_dim=None):
    """Howgrave-Graham lattice (optionally truncated to max_dim ≤ 12)."""
    F = ptrim(F)
    d = len(F) - 1
    f = make_monic_mod_p(F)
    f_int = f[:]
    n = max_dim if max_dim is not None else d * m_param
    B = []
    for i in range(m_param):
        fi = [1]
        for _ in range(i):
            fi = int_poly_mul(fi, f_int)
        scale = P ** (m_param - i)
        for j in range(d):
            g = [0] * j + [scale * c for c in fi]
            if len(g) > n:
                continue
            row = [0] * n
            for deg, c in enumerate(g):
                row[deg] = c * (X ** deg)
            B.append(row)
    assert len(B) == n, (len(B), n)
    red, iters = lll(B)
    roots = []
    for vec in red:
        # Recover Q(x) = sum (vec[k]/X^k) x^k
        Q = []
        ok = True
        for k, val in enumerate(vec):
            xp = X ** k
            if val % xp != 0:
                ok = False
                break
            Q.append(val // xp)
        if not ok:
            continue
        for r in range(0, X + 1):
            if peval_int(Q, r) == 0:
                if peval_mod(F, r, P) == 0 or peval_mod(f, r, P) == 0:
                    if r not in roots:
                        roots.append(r)
    return roots, n, iters


def find_small_point(start_x):
    for x in range(start_x, P):
        y = sqrt_mod_p3((x * x % P * x + CURVE_A * x + CURVE_B) % P, P)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("no small point found")


def main() -> None:
    t0 = time.time()
    assert P.bit_length() == 64 and R.bit_length() == 64
    assert (G[1] * G[1] - (G[0] ** 3 + CURVE_A * G[0] + CURVE_B)) % P == 0
    assert ec_mul(R, G) is None

    psi = build_division_polynomials(10)

    # (1) degree/root checks for k=2..8 with P=G.
    degree_rows = []
    for k in range(2, 9):
        psi_pair = psi[k]
        Dk = psi_squared_poly(psi_pair)
        phi = phi_poly(k, psi)
        Qk = ec_mul(k, G)
        xQ = Qk[0] % P
        Fk = psub(phi, pscale(Dk, xQ))
        degF = len(Fk) - 1
        vanishes = peval_mod(Fk, G[0], P) == 0
        assert len(phi) - 1 == k * k
        assert len(Dk) - 1 == k * k - 1
        assert degF == k * k
        assert vanishes
        degree_rows.append({
            "k": k,
            "phi_degree": len(phi) - 1,
            "psi_poly_degree": len(psi_pair[1]) - 1,
            "psi_y_factor": psi_pair[0],
            "psi_squared_poly_degree": len(Dk) - 1,
            "relation_degree": degF,
            "vanishes_at_xP": vanishes,
            "expected_degree_k_squared": k * k,
        })
    assert len(degree_rows) == 7
    assert all(row["vanishes_at_xP"] and
               row["relation_degree"] == row["expected_degree_k_squared"]
               for row in degree_rows)

    # (2) Coppersmith small-root recovery for k=2 and k=3.
    X2 = math.isqrt(math.isqrt(P))
    while (X2 + 1) ** 4 <= P:
        X2 += 1
    while X2 ** 4 > P:
        X2 -= 1
    assert X2 ** 4 <= P < (X2 + 1) ** 4
    P2 = find_small_point(9)
    assert P2[0] == 9 and P2[0] < X2
    Q2 = ec_mul(2, P2)
    psi2 = psi[2]
    D2 = psi_squared_poly(psi2)
    phi2 = phi_poly(2, psi)
    F2 = psub(phi2, pscale(D2, Q2[0] % P))
    roots2, dim2, iters2 = coppersmith_small_roots(
        F2, X2, m_param=3, max_dim=12
    )
    assert P2[0] in roots2

    X3 = int(round(P ** (1.0 / 9.0)))
    while (X3 + 1) ** 9 <= P:
        X3 += 1
    while X3 ** 9 > P:
        X3 -= 1
    assert X3 ** 9 <= P < (X3 + 1) ** 9
    P3 = find_small_point(11)
    assert P3[0] == 11 and P3[0] < X3
    Q3 = ec_mul(3, P3)
    psi3 = psi[3]
    D3 = psi_squared_poly(psi3)
    phi3 = phi_poly(3, psi)
    F3 = psub(phi3, pscale(D3, Q3[0] % P))
    roots3, dim3, iters3 = coppersmith_small_roots(
        F3, X3, m_param=2, max_dim=12
    )
    assert P3[0] in roots3

    # (3) Coppersmith bound collapse table for 64-bit and 256-bit primes.
    def table_for_prime(p, bits, name):
        rows = []
        for k in range(2, 11):
            log2_bound = math.log2(p) / (k * k)
            rows.append({
                "k": k,
                "k_squared": k * k,
                "log2_p_over_k2": round(log2_bound, 6),
                "bound": round(2.0 ** log2_bound, 6),
                "bound_less_than_2": p < (1 << (k * k)),
            })
        threshold = None
        for k in range(1, 200):
            if p < (1 << (k * k)):
                threshold = k
                break
        assert threshold is not None
        assert p < (1 << (threshold * threshold))
        assert p >= (1 << ((threshold - 1) ** 2))
        return {
            "name": name,
            "p_hex": hex(p),
            "bits": bits,
            "rows_k_2_to_10": rows,
            "collapse_threshold_k": threshold,
            "threshold_k_squared": threshold * threshold,
            "bound_less_than_2_at_threshold": p < (1 << (threshold ** 2)),
            "bound_ge_2_at_threshold_minus_1": p >= (1 << ((threshold - 1) ** 2)),
        }

    tab64 = table_for_prime(P, 64, "64bit_curve_prime")
    tab256 = table_for_prime(SECP_P, 256, "secp256k1_prime")
    assert tab64["collapse_threshold_k"] == 8
    assert tab256["collapse_threshold_k"] == 16
    assert tab64["bound_less_than_2_at_threshold"]
    assert tab256["bound_less_than_2_at_threshold"]
    assert time.time() - t0 < 45.0

    result = {
        "ok": True,
        "curve_p_hex": hex(P),
        "curve_p_bits": P.bit_length(),
        "curve_a": CURVE_A,
        "curve_b": CURVE_B,
        "curve_r_hex": hex(R),
        "curve_G_hex": [hex(G[0]), hex(G[1])],
        "division_polynomial_checks": degree_rows,
        "all_degree_and_vanishing_checks_pass": True,
        "coppersmith_k2": {
            "degree_d": 4,
            "bound_X_floor_p_to_1_over_4": X2,
            "chosen_xP": P2[0],
            "recovered_roots": roots2,
            "root_recovered": P2[0] in roots2,
            "lattice_dimension": dim2,
            "howgrave_parameter_m": 3,
            "truncated_to_dim_12": True,
            "lll_iterations": iters2,
        },
        "coppersmith_k3": {
            "degree_d": 9,
            "bound_X_floor_p_to_1_over_9": X3,
            "chosen_xP": P3[0],
            "recovered_roots": roots3,
            "root_recovered": P3[0] in roots3,
            "lattice_dimension": dim3,
            "howgrave_parameter_m": 2,
            "truncated_to_dim_12": True,
            "lll_iterations": iters3,
        },
        "bound_tables": [tab64, tab256],
        "collapse_k_for_64bit_is_8": True,
        "collapse_k_for_256bit_is_16": True,
        "no_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
