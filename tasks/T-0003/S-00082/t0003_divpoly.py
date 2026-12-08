#!/usr/bin/env python3
"""
T-0003: Division Polynomial psi_l Root-Splitting Statistics across Random Prime-Order Curves E/F_p
Self-contained Python 3 standard-library reproducible experiment.

Measures across 60 random non-anomalous prime-order curves E/F_p (30 over 16-bit primes, 30 over
18-bit primes; exact prime order r = #E(F_p) > 31, r != p) and all odd primes l in {3, 5, 7, 11,
13, 17, 19, 23, 29} (so l != p and l !| #E(F_p) hold for every tested pair):
  1. Exact reduced division polynomials f_m(x) in F_p[x] with Kronecker-accelerated multiplication
     and Newton/Barrett modular reduction (both self-tested against schoolbook arithmetic), 100%
     verified on every curve against exact degree, leading coefficient, separability, and the
     multiplication-by-m identity x([m]P) = x - psi_{m-1}(P)*psi_{m+1}(P)/psi_m(P)^2 (m = 2..29).
  2. Exact F_p-root counts (deg gcd(psi_l, x^p - x)), Frobenius discriminant D_l = t^2 - 4p mod l
     splitting regimes (Elkies / Atkin / Ramified), quadratic twist divisibility l | (p + 1 + t),
     full exact Distinct-Degree Factorization (DDF) for l in {3, 5, 7, 11, 13}, and exact F_p-root
     plus aggregate predicted-order degree lower-bound checks on psi_l (grouped by distinct predicted
     Frobenius eigenvalue projective orders d_i | (l-1)/2: exact degree-d_i DDF mass for l <= 13, and
     aggregate F_{p^{d_i}}-splitting gcd degree for l in {17, 19, 23, 29}).
  3. Exact GL_2(F_l) baselines conditioned on det(M - I) != 0 (l !| #E(F_p)):
     - Both the uniform GL_2(F_l) ensemble baseline AND the exact determinant-matched baseline
       computed from exact conjugacy classes restricted to det(M) = p_i mod l for the 60 sampled
       primes p_i, together with exact theoretical standard errors and z-scores.
     - Explicit verification of l=3 Elkies impossibility (for r > 3) and exact determinant split
       (det=1: 9/15 ramified, 6/15 Atkin; det=2: 0/12 ramified, 12/12 Atkin).
  4. Correlation analysis (Pearson r, 95% Fisher-z confidence intervals, and 2,000-trial two-sided
     permutation p-values) between psi_l splitting statistics and both small-x point density and
     2-sum (Semaev S_3) relation density.

Final stdout line is a single compact JSON object matching reproduce.expected.
"""

import json
import math
import random
import time


# ---------------------------------------------------------------------------
# Number theory & elliptic curve primitives
# ---------------------------------------------------------------------------

def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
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
    return 1 if pow(a, (p - 1) >> 1, p) == 1 else -1


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) >> 2, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) >> 1, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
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
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def random_point(a: int, b: int, p: int, rng: random.Random):
    while True:
        x = rng.randrange(p)
        y = tonelli_shanks(x * x * x + a * x + b, p)
        if y is not None and y != 0:
            if rng.getrandbits(1):
                y = p - y
            return (x, y)


def curve_order_bsgs_hasse(a: int, b: int, p: int, rng: random.Random) -> int:
    bound = int(2 * math.isqrt(p)) + 2
    lo = max(1, p + 1 - bound)
    hi = p + 1 + bound
    m = math.isqrt(hi - lo) + 2

    def find_cands(ac, bc):
        cands = None
        for _ in range(10):
            P = random_point(ac, bc, p, rng)
            table = {}
            cur = None
            for j in range(m):
                if cur not in table:
                    table[cur] = j
                cur = ec_add(cur, P, ac, p)
            step = ec_mul(m, P, ac, p)
            cur_g = ec_mul(lo, P, ac, p)
            found = []
            for i in range((hi - lo) // m + 3):
                ng = ec_neg(cur_g, p)
                if ng in table:
                    k = lo + i * m + table[ng]
                    if lo <= k <= hi:
                        found.append(k)
                cur_g = ec_add(cur_g, step, ac, p)
            if not found:
                continue
            ord_p = min(found)
            tmp = ord_p
            d = 2
            while d * d <= tmp:
                if tmp % d == 0:
                    while tmp % d == 0:
                        tmp //= d
                    while ord_p % d == 0 and ec_mul(ord_p // d, P, ac, p) is None:
                        ord_p //= d
                d += 1 if d == 2 else 2
            if tmp > 1 and ord_p % tmp == 0 and ec_mul(ord_p // tmp, P, ac, p) is None:
                ord_p //= tmp
            first = ((lo + ord_p - 1) // ord_p) * ord_p
            pts = set(range(first, hi + 1, ord_p))
            cands = pts if cands is None else (cands & pts)
            if len(cands) == 1:
                return next(iter(cands))
        return cands

    res = find_cands(a, b)
    if isinstance(res, int):
        return res
    d = 2
    while legendre(d, p) != -1:
        d += 1
    res_tw = find_cands((a * d * d) % p, (b * d * d * d) % p)
    if isinstance(res_tw, int):
        return 2 * p + 2 - res_tw
    if res is not None and res_tw is not None:
        inter = res & {2 * p + 2 - x for x in res_tw}
        if len(inter) == 1:
            return next(iter(inter))
    total = 1
    for x in range(p):
        total += 1 + legendre(x * x * x + a * x + b, p)
    return total


# ---------------------------------------------------------------------------
# Exact F_p[x] arithmetic with Kronecker mul & Newton/Barrett fast reduction
# ---------------------------------------------------------------------------

def poly_trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_add(a, b, p: int):
    la, lb = len(a), len(b)
    if la < lb:
        a, b = b, a
        la, lb = lb, la
    res = list(a)
    for i in range(lb):
        res[i] = (res[i] + b[i]) % p
    return poly_trim(res)


def poly_sub(a, b, p: int):
    la, lb = len(a), len(b)
    n = max(la, lb)
    res = [0] * n
    for i in range(n):
        va = a[i] if i < la else 0
        vb = b[i] if i < lb else 0
        res[i] = (va - vb) % p
    return poly_trim(res)


def poly_mul_schoolbook(a, b, p: int):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    return poly_trim([c % p for c in res])


def poly_mul(a, b, p: int):
    """Exact polynomial multiplication over F_p[x] using Kronecker substitution for deg >= 16."""
    if not a or not b:
        return []
    la, lb = len(a), len(b)
    if min(la, lb) < 16:
        return poly_mul_schoolbook(a, b, p)
    max_coeff = min(la, lb) * (p - 1) * (p - 1)
    W = max_coeff.bit_length() + 1
    mask = (1 << W) - 1
    ia = 0
    for c in reversed(a):
        ia = (ia << W) | c
    ib = 0
    for c in reversed(b):
        ib = (ib << W) | c
    ic = ia * ib
    out_len = la + lb - 1
    res = [0] * out_len
    for k in range(out_len):
        res[k] = (ic & mask) % p
        ic >>= W
    return poly_trim(res)


def poly_mod_schoolbook(a, b, p: int):
    if not b:
        raise ZeroDivisionError("Polynomial division by zero")
    r = list(a)
    db = len(b) - 1
    if len(r) - 1 < db:
        return poly_trim([c % p for c in r])
    inv_lb = pow(b[-1], -1, p)
    for i in range(len(r) - 1, db - 1, -1):
        ci = r[i] % p
        if ci:
            factor = (ci * inv_lb) % p
            shift = i - db
            for j in range(db):
                r[shift + j] -= factor * b[j]
            r[i] = 0
    return poly_trim([c % p for c in r[:db]])


def poly_divmod(a, b, p: int):
    if not b:
        raise ZeroDivisionError("Polynomial division by zero")
    r = list(a)
    db = len(b) - 1
    if len(r) - 1 < db:
        return [], poly_trim([c % p for c in r])
    q = [0] * (len(r) - db)
    inv_lb = pow(b[-1], -1, p)
    for i in range(len(r) - 1, db - 1, -1):
        ci = r[i] % p
        if ci:
            factor = (ci * inv_lb) % p
            shift = i - db
            q[shift] = factor
            for j in range(db):
                r[shift + j] -= factor * b[j]
            r[i] = 0
    return poly_trim(q), poly_trim([c % p for c in r[:db]])


def poly_rev(a, k: int):
    """Return x^k * a(1/x) as list of length k+1 (zero-padded if len(a) <= k)."""
    out = [0] * (k + 1)
    lim = min(len(a), k + 1)
    for i in range(lim):
        out[k - i] = a[i]
    return poly_trim(out)


class BarrettPolyMod:
    """Exact Newton/Barrett polynomial reduction modulo a fixed poly M(x) over F_p[x]."""

    def __init__(self, mod, p: int):
        self.p = p
        self.D = len(mod) - 1
        inv_lc = pow(mod[-1], -1, p)
        self.M = [(c * inv_lc) % p for c in mod]
        self.use_barrett = (self.D >= 32)
        if self.use_barrett:
            # Compute H = rev_D(M)^{-1} mod x^D via Newton iteration
            revM = list(reversed(self.M))  # revM[0] == 1
            H = [1]
            prec = 1
            while prec < self.D:
                nxt_prec = min(2 * prec, self.D)
                t = poly_mul(revM[:nxt_prec], H, p)[:nxt_prec]
                # 2 - t mod x^{nxt_prec}
                two_minus_t = [(-c) % p for c in t]
                if not two_minus_t:
                    two_minus_t = [2 % p]
                else:
                    two_minus_t[0] = (two_minus_t[0] + 2) % p
                H = poly_mul(H, two_minus_t, p)[:nxt_prec]
                prec = nxt_prec
            self.H = H

    def reduce(self, A):
        p = self.p
        D = self.D
        n = len(A) - 1
        if n < D:
            return poly_trim(list(A))
        if not self.use_barrett or n >= 2 * D:
            return poly_mod_schoolbook(A, self.M, p)
        k = n - D + 1
        # rev_n(A) mod x^k is simply A[n], A[n-1], ..., A[D]
        revA_k = [A[n - i] for i in range(k)]
        q_rev = poly_mul(revA_k, self.H[:k], p)[:k]
        # Pad q_rev to length k then reverse to get q of degree <= k-1
        if len(q_rev) < k:
            q_rev.extend([0] * (k - len(q_rev)))
        q = poly_trim(list(reversed(q_rev)))
        qM = poly_mul(q, self.M, p)
        return poly_sub(A, qM, p)


def poly_gcd(a, b, p: int):
    a = list(a)
    b = list(b)
    while b:
        a, b = b, poly_mod_schoolbook(a, b, p)
    if a:
        inv_l = pow(a[-1], -1, p)
        a = [(c * inv_l) % p for c in a]
    return a


def poly_deriv(a, p: int):
    if len(a) <= 1:
        return []
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))])


def poly_eval(a, x: int, p: int) -> int:
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % p
    return acc


def poly_powmod_barrett(base, exp: int, bm: BarrettPolyMod):
    p = bm.p
    res = [1]
    b = bm.reduce(base)
    while exp > 0:
        if exp & 1:
            res = bm.reduce(poly_mul(res, b, p))
        b = bm.reduce(poly_mul(b, b, p))
        exp >>= 1
    return res


def poly_compose_mod(g, h, bm: BarrettPolyMod):
    p = bm.p
    if not g:
        return []
    dg = len(g) - 1
    if dg == 0:
        return [g[0]]
    m = max(1, math.isqrt(dg + 1))
    hpows = [[1], bm.reduce(h)]
    for _ in range(2, m + 1):
        hpows.append(bm.reduce(poly_mul(hpows[-1], hpows[1], p)))
    hm = hpows[m]
    n_blocks = (dg // m) + 1
    acc = []
    for blk in range(n_blocks - 1, -1, -1):
        start = blk * m
        end = min(len(g), start + m)
        chunk = []
        for j in range(start, end):
            cj = g[j]
            if cj:
                term = [(c * cj) % p for c in hpows[j - start]]
                chunk = poly_add(chunk, term, p)
        if acc:
            acc = bm.reduce(poly_mul(acc, hm, p))
        acc = poly_add(acc, chunk, p)
    return acc


# ---------------------------------------------------------------------------
# Exact reduced division polynomials f_m(x) and verification
# ---------------------------------------------------------------------------

def reduced_division_polys(a: int, b: int, p: int, max_m: int = 30):
    F = [(4 * b) % p, (4 * a) % p, 0, 4 % p]
    F2 = poly_mul(F, F, p)

    f = [None] * (max_m + 1)
    f[0] = []
    f[1] = [1]
    f[2] = [1]
    f[3] = [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p]
    f[4] = [
        (2 * (-8 * b * b - a * a * a)) % p,
        (2 * (-4 * a * b)) % p,
        (2 * (-5 * a * a)) % p,
        (2 * 20 * b) % p,
        (2 * 5 * a) % p,
        0,
        2 % p,
    ]
    for k in (3, 4):
        poly_trim(f[k])

    for k in range(5, max_m + 1):
        if k & 1:
            m = k // 2
            fm2 = poly_mul(f[m], f[m], p)
            fm3 = poly_mul(fm2, f[m], p)
            fp1_2 = poly_mul(f[m + 1], f[m + 1], p)
            fp1_3 = poly_mul(fp1_2, f[m + 1], p)
            t1 = poly_mul(f[m + 2], fm3, p)
            t2 = poly_mul(f[m - 1], fp1_3, p)
            if (m & 1) == 0:
                t1 = poly_mul(F2, t1, p)
            else:
                t2 = poly_mul(F2, t2, p)
            f[k] = poly_sub(t1, t2, p)
        else:
            m = k // 2
            t1 = poly_mul(f[m + 2], poly_mul(f[m - 1], f[m - 1], p), p)
            t2 = poly_mul(f[m - 2], poly_mul(f[m + 1], f[m + 1], p), p)
            f[k] = poly_mul(f[m], poly_sub(t1, t2, p), p)
    return f


def verify_division_polys(f, a: int, b: int, p: int, P, max_verify: int = 29) -> bool:
    inv2 = pow(2, -1, p)
    for m in range(1, max_verify + 2):
        if m & 1:
            exp_deg = (m * m - 1) // 2
            exp_lc = m % p
        else:
            exp_deg = (m * m - 4) // 2
            exp_lc = (m * inv2) % p
        if len(f[m]) - 1 != exp_deg or f[m][-1] != exp_lc:
            return False

    x, y = P
    two_y = (2 * y) % p
    psi_val = [0] * (max_verify + 2)
    for m in range(1, max_verify + 2):
        v = poly_eval(f[m], x, p)
        psi_val[m] = v if (m & 1) else (v * two_y) % p

    cur = P
    for m in range(2, max_verify + 1):
        cur = ec_add(cur, P, a, p)
        if cur is None:
            continue
        if psi_val[m] == 0:
            return False
        num = (psi_val[m - 1] * psi_val[m + 1]) % p
        den = (psi_val[m] * psi_val[m]) % p
        x_pred = (x - num * pow(den, -1, p)) % p
        if x_pred != cur[0]:
            return False
    return True


def distinct_degree_factorization(poly, p: int, candidate_degrees):
    """Exact Distinct-Degree Factorization over divisor-closed candidate_degrees."""
    f = list(poly)
    if len(f) <= 1:
        return []
    bm = BarrettPolyMod(f, p)
    xp = poly_powmod_barrett([0, 1], p, bm)

    def frob_power(k: int, xp_mod, bm_cur: BarrettPolyMod):
        res = [0, 1]
        base = xp_mod
        while k > 0:
            if k & 1:
                res = poly_compose_mod(res, base, bm_cur)
            k >>= 1
            if k > 0:
                base = poly_compose_mod(base, base, bm_cur)
        return res

    factors = []
    for d in sorted(candidate_degrees):
        df = len(f) - 1
        if df <= 0:
            break
        if 2 * d > df:
            factors.append((df, 1))
            f = [1]
            break
        h = xp if d == 1 else frob_power(d, xp, bm)
        g = poly_gcd(poly_sub(h, [0, 1], p), f, p)
        dg = len(g) - 1
        if dg > 0:
            assert dg % d == 0
            factors.append((d, dg // d))
            f, _ = poly_divmod(f, g, p)
            if len(f) > 1:
                bm = BarrettPolyMod(f, p)
                xp = bm.reduce(xp)
    if len(f) > 1:
        factors.append((len(f) - 1, 1))
    return factors


def candidate_degrees_for_l(l: int):
    s = set()
    for M in ((l * l - 1) // 2, l * (l - 1) // 2):
        d = 1
        while d * d <= M:
            if M % d == 0:
                s.add(d)
                s.add(M // d)
            d += 1
    return sorted(s)


# ---------------------------------------------------------------------------
# Exact GL_2(F_l) baselines: uniform ensemble AND fixed-determinant det(M)=d
# ---------------------------------------------------------------------------

def gl2_det_conditioned_stats(l: int, det_d: int):
    """
    Exact conjugacy-class counts in {M in GL_2(F_l) : det(M) = det_d and det(M - I) != 0}.
    Returns exact probabilities of Elkies/Atkin/Ramified/Twist-divisible plus exact mean and
    variance of #F_p-roots of psi_l(x) under this fixed-determinant slice.
    """
    det_d %= l
    assert det_d != 0

    # Verify total SL_2(F_l)-coset size == l*(l^2 - 1) before excluding eigenvalue +1
    tot_all = 0
    n_ram = 0
    n_elk = 0
    n_atk = 0
    n_twist_scalar = 0
    n_twist_single = 0

    # 1. Scalar a*I and Jordan [[a,1],[0,a]] with a^2 = det_d
    for a in range(1, l):
        if (a * a) % l == det_d:
            tot_all += 1 + (l * l - 1)
            if a != 1:
                n_ram += 1 + (l * l - 1)
                if a == l - 1:  # a == -1 mod l
                    n_twist_scalar += 1
                    n_twist_single += (l * l - 1)

    # 2. Split semisimple diag(a, b) with a < b, a*b = det_d
    for a in range(1, l):
        b = (det_d * pow(a, -1, l)) % l
        if a < b:
            sz = l * (l + 1)
            tot_all += sz
            if a != 1 and b != 1:
                n_elk += sz
                if a == l - 1 or b == l - 1:
                    n_twist_single += sz

    # 3. Inert (Atkin): irreducible T^2 - t*T + det_d over F_l
    for t in range(l):
        if legendre(t * t - 4 * det_d, l) == -1:
            sz = l * (l - 1)
            tot_all += sz
            n_atk += sz

    assert tot_all == l * (l * l - 1)
    N = n_ram + n_elk + n_atk
    r_sc = (l * l - 1) / 2.0
    r_sg = (l - 1) / 2.0
    mean_r = (n_twist_scalar * r_sc + n_twist_single * r_sg) / N
    mean_r2 = (n_twist_scalar * (r_sc ** 2) + n_twist_single * (r_sg ** 2)) / N
    var_r = mean_r2 - mean_r * mean_r

    return {
        "N": N,
        "p_elkies": n_elk / N,
        "p_atkin": n_atk / N,
        "p_ramified": n_ram / N,
        "p_twist_div": (n_twist_scalar + n_twist_single) / N,
        "mean_roots": mean_r,
        "var_roots": var_r,
    }


def gl2_uniform_ensemble_stats(l: int):
    """Uniform GL_2(F_l) ensemble conditioned on det(M - I) != 0 (exact sum over all det_d in F_l^*)."""
    N_total = (l * l - 1) * (l * l - l) - l * (l * l - 2)
    n_ram = l * l * (l - 2)
    n_elk = ((l - 2) * (l - 3) // 2) * l * (l + 1)
    n_atk = (l * l * (l - 1) * (l - 1)) // 2
    assert n_ram + n_elk + n_atk == N_total
    n_tw_sc = 1
    n_tw_sg = (l * l - 1) + (l - 3) * l * (l + 1)
    r_sc = (l * l - 1) / 2.0
    r_sg = (l - 1) / 2.0
    mean_r = (n_tw_sc * r_sc + n_tw_sg * r_sg) / N_total
    return {
        "p_elkies": round(n_elk / N_total, 4),
        "p_atkin": round(n_atk / N_total, 4),
        "p_ramified": round(n_ram / N_total, 4),
        "p_twist_div": round((n_tw_sc + n_tw_sg) / N_total, 4),
        "mean_roots": round(mean_r, 4),
    }


# ---------------------------------------------------------------------------
# Correlation, Fisher-z 95% CI, & permutation test helpers
# ---------------------------------------------------------------------------

def pearson_r(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    return 0.0 if (dx == 0 or dy == 0) else num / (dx * dy)


def fisher_ci95(r_val: float, n: int):
    if abs(r_val) >= 0.999999 or n <= 3:
        return [round(r_val, 4), round(r_val, 4)]
    z = 0.5 * math.log((1.0 + r_val) / (1.0 - r_val))
    se = 1.0 / math.sqrt(n - 3)
    lo = math.tanh(z - 1.96 * se)
    hi = math.tanh(z + 1.96 * se)
    return [round(lo, 4), round(hi, 4)]


def permutation_pvalue(xs, ys, n_perm: int, rng: random.Random):
    obs = abs(pearson_r(xs, ys))
    ys_copy = list(ys)
    ge = 0
    for _ in range(n_perm):
        rng.shuffle(ys_copy)
        if abs(pearson_r(xs, ys_copy)) >= obs - 1e-12:
            ge += 1
    return (ge + 1) / (n_perm + 1)


# ---------------------------------------------------------------------------
# Curve sampling & relation density
# ---------------------------------------------------------------------------

def generate_prime(bits: int, rng: random.Random) -> int:
    while True:
        cand = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        if cand > 31 and is_probable_prime(cand):
            return cand


def sample_prime_order_curve(bits: int, rng: random.Random):
    p = generate_prime(bits, rng)
    while True:
        a = rng.randrange(p)
        b = rng.randrange(p)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        r = curve_order_bsgs_hasse(a, b, p, rng)
        if r != p and r > 31 and is_probable_prime(r):
            P = random_point(a, b, p, rng)
            if ec_mul(r, P, a, p) is None:
                return {"p": p, "a": a, "b": b, "r": r, "t": p + 1 - r, "P": P}


def measure_relation_density(curve, rng: random.Random):
    p, a, b, r, P = curve["p"], curve["a"], curve["b"], curve["r"], curve["P"]
    B_x = max(100, int(1.2 * math.isqrt(p)))
    K_target = max(25, int(0.55 * math.sqrt(r / 2.0)))

    qr_hits = 0
    fb_pts = []
    for x in range(max(B_x, 4 * K_target)):
        if x >= p:
            break
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if x < B_x and y is not None:
            qr_hits += 1
        if len(fb_pts) < K_target and y is not None and y != 0:
            if y > (p - 1) // 2:
                y = p - y
            fb_pts.append((x, y))
        if x >= B_x and len(fb_pts) >= K_target:
            break

    small_x_density = qr_hits / B_x
    K = len(fb_pts)
    sums_x = set()
    for i in range(K):
        Pi = fb_pts[i]
        dbl = ec_add(Pi, Pi, a, p)
        if dbl is not None:
            sums_x.add(dbl[0])
        for j in range(i + 1, K):
            Pj = fb_pts[j]
            s1 = ec_add(Pi, Pj, a, p)
            if s1 is not None:
                sums_x.add(s1[0])
            s2 = ec_add(Pi, ec_neg(Pj, p), a, p)
            if s2 is not None:
                sums_x.add(s2[0])

    n_trials = 400
    rel_hits = 0
    for _ in range(n_trials):
        k = rng.randrange(1, r)
        R = ec_mul(k, P, a, p)
        if R[0] in sums_x:
            rel_hits += 1
    emp_rel = rel_hits / n_trials
    pred_rel = 1.0 - math.exp(-(2.0 * K * K) / (r - 1))
    return small_x_density, emp_rel / pred_rel


def main():
    t0 = time.perf_counter()
    rng = random.Random(20260003)

    # Self-test Kronecker poly_mul AND BarrettPolyMod against schoolbook
    tp = 65537
    pa = [rng.randrange(tp) for _ in range(60)]
    pb = [rng.randrange(tp) for _ in range(60)]
    pm = [rng.randrange(tp) for _ in range(45)] + [rng.randrange(1, tp)]
    prod_k = poly_mul(pa, pb, tp)
    assert prod_k == poly_mul_schoolbook(pa, pb, tp)
    bm_test = BarrettPolyMod(pm, tp)
    assert bm_test.reduce(prod_k) == poly_mod_schoolbook(prod_k, pm, tp)

    # Also verify exact l=3 determinant split: det=1 -> 9/15 ram, 6/15 Atkin; det=2 -> 0/12 ram, 12/12 Atkin
    l3_d1 = gl2_det_conditioned_stats(3, 1)
    l3_d2 = gl2_det_conditioned_stats(3, 2)
    assert l3_d1["N"] == 15 and abs(l3_d1["p_ramified"] - 9 / 15) < 1e-12 and abs(l3_d1["p_atkin"] - 6 / 15) < 1e-12
    assert l3_d2["N"] == 12 and l3_d2["p_ramified"] == 0.0 and l3_d2["p_atkin"] == 1.0

    primes_l = [3, 5, 7, 11, 13, 17, 19, 23, 29]
    ddf_primes = [3, 5, 7, 11, 13]
    cand_degs = {l: candidate_degrees_for_l(l) for l in ddf_primes}

    curves = []
    for bits, count in ((16, 30), (18, 30)):
        for _ in range(count):
            curves.append(sample_prime_order_curve(bits, rng))
    n_curves = len(curves)

    # Precompute determinant-matched baselines for all 60 sampled primes p_i
    det_cache = {(l, d): gl2_det_conditioned_stats(l, d) for l in primes_l for d in range(1, l)}

    stats = {
        l: {
            "fp_roots_list": [],
            "elkies": 0,
            "atkin": 0,
            "ramified": 0,
            "twist_div": 0,
            "roots_iff_twist_matches": 0,
            "separable_ok": 0,
            "ddf_patterns": {},
            "predicted_order_checks": 0,
            "predicted_order_passed": 0,
        }
        for l in primes_l
    }

    all_mul_verified = True
    curve_total_roots = []
    curve_elkies_counts = []
    curve_small_x_dens = []
    curve_rel_ratios = []

    for c in curves:
        p, a, b, r, t, P = c["p"], c["a"], c["b"], c["r"], c["t"], c["P"]
        f_polys = reduced_division_polys(a, b, p, max_m=30)
        if not verify_division_polys(f_polys, a, b, p, P, max_verify=29):
            all_mul_verified = False

        tot_roots = 0
        elk_cnt = 0

        for l in primes_l:
            psi = f_polys[l]
            st = stats[l]

            if len(poly_gcd(psi, poly_deriv(psi, p), p)) == 1:
                st["separable_ok"] += 1

            D_l = (t * t - 4 * p) % l
            leg = legendre(D_l, l)
            if leg == 1:
                st["elkies"] += 1
                elk_cnt += 1
            elif leg == -1:
                st["atkin"] += 1
            else:
                st["ramified"] += 1

            twist_div = ((p + 1 + t) % l == 0)
            if twist_div:
                st["twist_div"] += 1

            # Compute exact projective orders of each Frobenius eigenline when leg >= 0
            eigen_ords = []
            if leg >= 0:
                s_dl = 0 if D_l == 0 else tonelli_shanks(D_l, l)
                inv2_l = (l + 1) // 2
                lams = [((t + s_dl) * inv2_l) % l] if D_l == 0 else [
                    ((t + s_dl) * inv2_l) % l, ((t - s_dl) * inv2_l) % l
                ]
                for lv in lams:
                    cur_pow = lv % l
                    ord_p = 1
                    while cur_pow != 1 and cur_pow != l - 1:
                        cur_pow = (cur_pow * lv) % l
                        ord_p += 1
                    eigen_ords.append(ord_p)

            if l in ddf_primes:
                ddf = distinct_degree_factorization(psi, p, candidate_degrees=cand_degs[l])
                fp_roots = ddf[0][1] if (ddf and ddf[0][0] == 1) else 0
                pat_key = ",".join(f"{deg}^{cnt}" for deg, cnt in ddf)
                st["ddf_patterns"][pat_key] = st["ddf_patterns"].get(pat_key, 0) + 1
                # Aggregate degree-d_i DDF mass lower-bound check grouped by distinct predicted order d_i
                deg_totals = {}
                for deg, cnt in ddf:
                    deg_totals[deg] = deg_totals.get(deg, 0) + deg * cnt
                for d_i in set(eigen_ords):
                    st["predicted_order_checks"] += 1
                    needed = ((l - 1) // 2) * eigen_ords.count(d_i)
                    if deg_totals.get(d_i, 0) >= needed:
                        st["predicted_order_passed"] += 1
            else:
                bm = BarrettPolyMod(psi, p)
                xp = poly_powmod_barrett([0, 1], p, bm)
                g1 = poly_gcd(poly_sub(xp, [0, 1], p), psi, p)
                fp_roots = len(g1) - 1
                # Aggregate F_{p^{d_i}}-splitting gcd lower-bound check grouped by distinct predicted order d_i
                if eigen_ords:
                    unique_d = sorted(set(eigen_ords))
                    max_d = unique_d[-1]
                    h_k = xp
                    h_by_k = {1: xp}
                    for k_step in range(2, max_d + 1):
                        h_k = poly_powmod_barrett(h_k, p, bm)
                        if k_step in unique_d:
                            h_by_k[k_step] = h_k
                    for d_i in unique_d:
                        st["predicted_order_checks"] += 1
                        gk = g1 if d_i == 1 else poly_gcd(poly_sub(h_by_k[d_i], [0, 1], p), psi, p)
                        needed = ((l - 1) // 2) * eigen_ords.count(d_i)
                        if len(gk) - 1 >= needed:
                            st["predicted_order_passed"] += 1

            st["fp_roots_list"].append(fp_roots)
            tot_roots += fp_roots

            if (fp_roots > 0) == twist_div:
                st["roots_iff_twist_matches"] += 1

        curve_total_roots.append(tot_roots)
        curve_elkies_counts.append(elk_cnt)
        sx_dens, rel_ratio = measure_relation_density(c, rng)
        curve_small_x_dens.append(sx_dens)
        curve_rel_ratios.append(rel_ratio)

    per_l_summary = []
    all_separable = True
    all_twist_iff_exact = True
    l3_elkies_zero = (stats[3]["elkies"] == 0)
    all_predicted_order_bounds_verified = True

    for l in primes_l:
        st = stats[l]
        uni = gl2_uniform_ensemble_stats(l)
        # Determinant-matched baseline averaged over the 60 actual sampled primes p_i mod l
        det_slices = [det_cache[(l, c["p"] % l)] for c in curves]
        dm_elk = sum(s["p_elkies"] for s in det_slices) / n_curves
        dm_atk = sum(s["p_atkin"] for s in det_slices) / n_curves
        dm_ram = sum(s["p_ramified"] for s in det_slices) / n_curves
        dm_tw = sum(s["p_twist_div"] for s in det_slices) / n_curves
        dm_mean_r = sum(s["mean_roots"] for s in det_slices) / n_curves
        dm_se_r = math.sqrt(sum(s["var_roots"] for s in det_slices)) / n_curves

        emp_mean_r = sum(st["fp_roots_list"]) / n_curves
        z_roots = (emp_mean_r - dm_mean_r) / dm_se_r if dm_se_r > 0 else 0.0

        if st["separable_ok"] != n_curves:
            all_separable = False
        if st["roots_iff_twist_matches"] != n_curves:
            all_twist_iff_exact = False
        if st["predicted_order_passed"] != st["predicted_order_checks"]:
            all_predicted_order_bounds_verified = False

        top_pats = sorted(st["ddf_patterns"].items(), key=lambda kv: -kv[1])[:4]
        per_l_summary.append({
            "l": l,
            "deg_psi_l": (l * l - 1) // 2,
            "ddf_computed": (l in ddf_primes),
            "emp_mean_roots": round(emp_mean_r, 4),
            "det_matched_mean_roots": round(dm_mean_r, 4),
            "det_matched_se_roots": round(dm_se_r, 4),
            "z_score_roots": round(z_roots, 3),
            "uniform_gl2_mean_roots": uni["mean_roots"],
            "emp_p_elkies": round(st["elkies"] / n_curves, 4),
            "det_matched_p_elkies": round(dm_elk, 4),
            "uniform_gl2_p_elkies": uni["p_elkies"],
            "emp_p_atkin": round(st["atkin"] / n_curves, 4),
            "det_matched_p_atkin": round(dm_atk, 4),
            "uniform_gl2_p_atkin": uni["p_atkin"],
            "emp_p_ramified": round(st["ramified"] / n_curves, 4),
            "det_matched_p_ramified": round(dm_ram, 4),
            "uniform_gl2_p_ramified": uni["p_ramified"],
            "emp_p_twist_div": round(st["twist_div"] / n_curves, 4),
            "det_matched_p_twist_div": round(dm_tw, 4),
            "roots_iff_twist_exact": (st["roots_iff_twist_matches"] == n_curves),
            "predicted_order_checks": st["predicted_order_checks"],
            "predicted_order_passed": st["predicted_order_passed"],
            "top_ddf_patterns": dict(top_pats),
        })

    perm_rng = random.Random(99999)
    corrs = {}
    for name, xs, ys in (
        ("roots_vs_small_x_density", curve_total_roots, curve_small_x_dens),
        ("roots_vs_s3_relation_ratio", curve_total_roots, curve_rel_ratios),
        ("elkies_vs_small_x_density", curve_elkies_counts, curve_small_x_dens),
        ("elkies_vs_s3_relation_ratio", curve_elkies_counts, curve_rel_ratios),
    ):
        rv = pearson_r(xs, ys)
        corrs[name] = {
            "pearson_r": round(rv, 4),
            "ci95_fisher": fisher_ci95(rv, n_curves),
            "perm_p_value": round(permutation_pvalue(xs, ys, 2000, perm_rng), 4),
        }

    # Count how many sampled primes have p = 1 mod 3 vs p = 2 mod 3
    n_p_1_mod_3 = sum(1 for c in curves if c["p"] % 3 == 1)
    n_p_2_mod_3 = sum(1 for c in curves if c["p"] % 3 == 2)

    overall_emp_roots = sum(row["emp_mean_roots"] for row in per_l_summary) / len(per_l_summary)
    overall_dm_roots = sum(row["det_matched_mean_roots"] for row in per_l_summary) / len(per_l_summary)
    mean_rel_ratio = sum(curve_rel_ratios) / n_curves
    elapsed = round(time.perf_counter() - t0, 3)

    full_report = {
        "ok": True,
        "elapsed_s": elapsed,
        "curves_tested": n_curves,
        "primes_l": primes_l,
        "full_ddf_primes": ddf_primes,
        "sampled_p_mod_3": {"p_eq_1_mod_3": n_p_1_mod_3, "p_eq_2_mod_3": n_p_2_mod_3},
        "all_mul_identity_verified": all_mul_verified,
        "all_separable": all_separable,
        "all_roots_iff_twist_exact": all_twist_iff_exact,
        "l3_elkies_impossible_verified": l3_elkies_zero,
        "all_predicted_order_bounds_verified": all_predicted_order_bounds_verified,
        "overall_emp_mean_roots": round(overall_emp_roots, 4),
        "overall_det_matched_mean_roots": round(overall_dm_roots, 4),
        "mean_s3_rel_ratio": round(mean_rel_ratio, 4),
        "correlations": corrs,
        "per_l": per_l_summary,
    }
    print(json.dumps(full_report, indent=2))

    final_line = {
        "ok": True,
        "curves_tested": n_curves,
        "max_l": max(primes_l),
        "full_ddf_max_l": max(ddf_primes),
        "all_mul_identity_verified": all_mul_verified,
        "all_separable": all_separable,
        "all_roots_iff_twist_exact": all_twist_iff_exact,
        "l3_elkies_impossible_verified": l3_elkies_zero,
        "all_predicted_order_bounds_verified": all_predicted_order_bounds_verified,
        "overall_emp_mean_roots": round(overall_emp_roots, 4),
        "overall_det_matched_mean_roots": round(overall_dm_roots, 4),
        "mean_s3_rel_ratio": round(mean_rel_ratio, 4),
    }
    print(json.dumps(final_line, separators=(",", ":")))


if __name__ == "__main__":
    main()
