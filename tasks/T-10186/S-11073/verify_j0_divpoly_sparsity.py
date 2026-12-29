#!/usr/bin/env python3
"""T-10186 deterministic pure-stdlib verifier.

For five explicit prime-order j=0 curves E_b/F_p: y^2 = x^3 + b over
pseudo-Mersenne primes p = 2^m - c == 1 (mod 3), compute the division
polynomials psi_n and phi_n for n = 1..15, verify that:
  * every nonzero monomial of tilde psi_n = psi_n^2 lies in a single
    exponent class e_n (mod 3), and record exact nonzero/(deg+1) ratios
    against 1/3;
  * the compressed degree in u = x^3 equals floor((n^2 - 1)/3);
  * x([n]P) = phi_n(x(P)) / tilde_psi_n(x(P)) mod p on explicit points.
Prints one flat scalar-key ECDLP_RESULT_JSON line.
"""
import json
import math


# ---------- polynomial arithmetic over F_p (low-to-high coefficient lists) ----------

def trim(a, p):
    a = [x % p for x in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a if a else [0]


def padd(a, b, p):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(n):
        out[i] = ((a[i] if i < len(a) else 0) +
                  (b[i] if i < len(b) else 0)) % p
    return trim(out, p)


def psub(a, b, p):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(n):
        out[i] = ((a[i] if i < len(a) else 0) -
                  (b[i] if i < len(b) else 0)) % p
    return trim(out, p)


def pscale(a, s, p):
    s %= p
    return trim([(x * s) % p for x in a], p)


def pmul(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] = (out[i + j] + ai * bj) % p
    return trim(out, p)


def ppow(a, e, p):
    out = [1]
    base = a
    while e:
        if e & 1:
            out = pmul(out, base, p)
        e >>= 1
        if e:
            base = pmul(base, base, p)
    return out


def peval(a, x, p):
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % p
    return acc


def pdiv_exact(num, den, p):
    """Exact division num/den in F_p[x]; raises AssertionError on remainder."""
    num = trim(num, p)
    den = trim(den, p)
    assert den != [0], "division by zero polynomial"
    if num == [0]:
        return [0]
    if len(num) < len(den):
        raise AssertionError("exact division failed: smaller numerator")
    q = [0] * (len(num) - len(den) + 1)
    inv_lead = pow(den[-1], p - 2, p)
    rem = list(num)
    while len(rem) >= len(den) and not (len(rem) == 1 and rem[0] == 0):
        shift = len(rem) - len(den)
        coef = rem[-1] * inv_lead % p
        q[shift] = coef
        for i in range(len(den)):
            rem[shift + i] = (rem[shift + i] - coef * den[i]) % p
        rem = trim(rem, p)
    assert rem == [0], f"exact division nonzero remainder {rem}"
    return trim(q, p)


# ---------- pair ring F_p[x,y]/(y^2 - x^3 - b): element A(x) + y B(x) ----------

def pair_add(u, v, p):
    return (padd(u[0], v[0], p), padd(u[1], v[1], p))


def pair_sub(u, v, p):
    return (psub(u[0], v[0], p), psub(u[1], v[1], p))


def pair_scale(u, s, p):
    return (pscale(u[0], s, p), pscale(u[1], s, p))


def pair_mul(u, v, x3b, p):
    A, B = u
    C, D = v
    AC = pmul(A, C, p)
    BD = pmul(B, D, p)
    real = padd(AC, pmul(x3b, BD, p), p)
    ypart = padd(pmul(A, D, p), pmul(B, C, p), p)
    return (real, ypart)


def divide_pair_by_y(u, x3b, p):
    """Given N = A + yB divisible by y, return N/y = B + y*A/(x^3+b)."""
    A, B = u
    q = pdiv_exact(A, x3b, p)
    return (B, q)


def division_polynomials(nmax, p, b):
    """Return list psi[0..nmax] as pairs for E_b: y^2 = x^3 + b (a=0)."""
    x3b = [b % p, 0, 0, 1]  # x^3 + b
    zero = ([0], [0])
    one = ([1], [0])
    psi = [None] * (nmax + 1)
    psi[0] = (psi[0] if False else zero)
    if nmax >= 1:
        psi[1] = one
    if nmax >= 2:
        psi[2] = ([0], [2 % p])
    if nmax >= 3:
        # psi_3 = 3x^4 + 12 b x (a=0)
        psi[3] = (trim([0, (12 * b) % p, 0, 0, 3 % p], p), [0])
    if nmax >= 4:
        # psi_4 = 4y(x^6 + 20 b x^3 - 8 b^2) for a=0
        B4 = trim([(-32 * b * b) % p, 0, 0, (80 * b) % p, 0, 0, 4 % p], p)
        psi[4] = ([0], B4)

    def get(k):
        if psi[k] is not None:
            return psi[k]
        if k == 0:
            return zero
        if k == 1:
            return one
        if k == 2:
            return ([0], [2 % p])
        if k == 3:
            psi[3] = (trim([0, (12 * b) % p, 0, 0, 3 % p], p), [0])
            return psi[3]
        if k == 4:
            B4 = trim([(-32 * b * b) % p, 0, 0, (80 * b) % p, 0, 0, 4 % p], p)
            psi[4] = ([0], B4)
            return psi[4]
        if k % 2 == 1:
            m = (k - 1) // 2
            pm2 = get(m + 2)
            pm = get(m)
            pmm1 = get(m - 1)
            pmp1 = get(m + 1)
            pm3 = pair_mul(pair_mul(pm, pm, x3b, p), pm, x3b, p)
            pmp13 = pair_mul(pair_mul(pmp1, pmp1, x3b, p), pmp1, x3b, p)
            psi[k] = pair_sub(pair_mul(pm2, pm3, x3b, p),
                              pair_mul(pmm1, pmp13, x3b, p), p)
        else:
            m = k // 2
            pmp2 = get(m + 2)
            pmm1 = get(m - 1)
            pmm2 = get(m - 2)
            pmp1 = get(m + 1)
            pm = get(m)
            b1 = pair_sub(
                pair_mul(pmp2, pair_mul(pmm1, pmm1, x3b, p), x3b, p),
                pair_mul(pmm2, pair_mul(pmp1, pmp1, x3b, p), x3b, p), p)
            N = pair_mul(pm, b1, x3b, p)
            ny = divide_pair_by_y(N, x3b, p)
            inv2 = (p + 1) // 2
            psi[k] = pair_scale(ny, inv2, p)
        return psi[k]

    for k in range(nmax + 1):
        get(k)
    return psi, x3b


# ---------- elliptic curve arithmetic and square root ----------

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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return -1 if v == p - 1 else 1


def point_count(p, b):
    total = 1
    for x in range(p):
        total += 1 + legendre((x * x * x + b) % p, p)
    return total


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    assert legendre(n, p) == 1
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    c = pow(z, q, p)
    r = pow(n, (q + 1) // 2, p)
    t = pow(n, q, p)
    m = s
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        bpow = pow(c, 1 << (m - i - 1), p)
        r = (r * bpow) % p
        c = (bpow * bpow) % p
        t = (t * c) % p
        m = i
    return r


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def find_points(p, b, count=3):
    pts = []
    x = 0
    while len(pts) < count and x < p:
        rhs = (x * x * x + b) % p
        if legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            if y != 0:
                pts.append((x, y))
        x += 1
    return pts


# ---------- explicit curves: (m, c, b) with p = 2^m - c ----------

CURVES = [
    (10, 3, 10),   # p = 1021, b = 10
    (10, 15, 11),  # p = 1009, b = 11
    (11, 19, 10),  # p = 2029, b = 10
    (12, 3, 2),    # p = 4093, b = 2
    (14, 3, 11),   # p = 16381, b = 11
]


def main():
    nmax = 15
    polynomial_checks = 0
    sparsity_checks = 0
    compressed_checks = 0
    point_eval_checks = 0
    sparsity_ok = True
    compressed_ok = True
    point_eval_ok = True
    curve_rows = []
    min_ratio = None
    max_ratio = None

    for (m, c, b) in CURVES:
        p = (1 << m) - c
        assert is_prime(p), (m, c, p)
        assert p > 3 and p % 3 == 1
        assert (4 * 0 + 27 * b * b) % p != 0
        r = point_count(p, b)
        assert is_prime(r), (p, b, r)
        assert r > nmax  # all non-identity points have finite nP for n <= 15
        pts = find_points(p, b, count=3)
        assert len(pts) == 3

        psi, x3b = division_polynomials(nmax + 1, p, b)
        xpair = ([0, 1], [0])
        # Precompute finite point multiples [n]P for each test point.
        multiples = []
        for P in pts:
            cur = None
            seq = [None] * (nmax + 1)
            for n in range(1, nmax + 1):
                cur = ec_add(cur, P, p)
                seq[n] = cur
                assert cur is not None
            multiples.append(seq)

        for n in range(1, nmax + 1):
            polynomial_checks += 1
            pn = psi[n]
            # tilde psi_n = psi_n^2; it must lie in F_p[x] (y-part zero).
            sq = pair_mul(pn, pn, x3b, p)
            assert sq[1] == [0], ("psi_n^2 has y component", p, b, n)
            tilde = sq[0]

            # 3-sparsity: all nonzero exponents have one residue mod 3.
            exps = [i for i, coef in enumerate(tilde) if coef != 0]
            assert exps, (p, b, n)
            e = exps[0] % 3
            sparsity_checks += 1
            for exp in exps:
                if exp % 3 != e:
                    sparsity_ok = False
            deg = exps[-1]
            nonzero = len(exps)
            ratio = nonzero / (deg + 1)
            min_ratio = ratio if min_ratio is None else min(min_ratio, ratio)
            max_ratio = ratio if max_ratio is None else max(max_ratio, ratio)

            # Compressed degree in u = x^3.
            compressed_checks += 1
            if (deg - e) % 3 != 0:
                compressed_ok = False
                u_deg = -1
            else:
                u_deg = (deg - e) // 3
            expected_u_deg = (n * n - 1) // 3
            if u_deg != expected_u_deg or deg != n * n - 1:
                compressed_ok = False

            # phi_n = x psi_n^2 - psi_{n+1} psi_{n-1}.
            phi_pair = pair_sub(
                pair_mul(xpair, sq, x3b, p),
                pair_mul(psi[n + 1], psi[n - 1], x3b, p), p)
            assert phi_pair[1] == [0], ("phi_n has y component", p, b, n)
            phi = phi_pair[0]

            for P, seq in zip(pts, multiples):
                xP = P[0]
                x_actual = seq[n][0]
                denom = peval(tilde, xP, p)
                num = peval(phi, xP, p)
                point_eval_checks += 1
                if denom == 0:
                    point_eval_ok = False
                else:
                    x_pred = num * pow(denom, p - 2, p) % p
                    if x_pred != x_actual:
                        point_eval_ok = False

            print(f"curve p={p} b={b} r={r} n={n}: deg={deg} "
                  f"residue={e} nonzero={nonzero}/{deg + 1} "
                  f"ratio={ratio:.6f} vs_1/3={ratio - 1.0 / 3.0:+.6f} "
                  f"u_deg={u_deg} expected={expected_u_deg}")

        curve_rows.append((p, b, r, len(pts)))

    ok = (sparsity_ok and compressed_ok and point_eval_ok and
          polynomial_checks == len(CURVES) * nmax and
          sparsity_checks == polynomial_checks and
          compressed_checks == polynomial_checks and
          point_eval_checks == polynomial_checks * 3)

    result = {
        "curves_checked": len(CURVES),
        "primes_checked": len(CURVES),
        "n_max": nmax,
        "polynomial_checks": polynomial_checks,
        "sparsity_checks": sparsity_checks,
        "compressed_degree_checks": compressed_checks,
        "point_eval_checks": point_eval_checks,
        "sparsity_ok": sparsity_ok,
        "compressed_degree_ok": compressed_ok,
        "point_eval_ok": point_eval_ok,
        "min_sparsity_ratio": round(min_ratio, 6),
        "max_sparsity_ratio": round(max_ratio, 6),
        "ok": ok,
    }
    print("Summary:", json.dumps(
        {"curves": curve_rows, "ok": ok}, sort_keys=True))
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))
    if not ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
