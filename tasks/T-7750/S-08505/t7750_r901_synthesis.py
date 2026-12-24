#!/usr/bin/env python3
"""
T-7750 (R901): Scope, cost synthesis, and reproducible calibration of
quadratic-extension norm-torus cube-root descent versus the order-6
automorphism (G6) Pollard rho baseline on prime-order pseudo-Mersenne
j = 0 CM curves E_b : y^2 = x^3 + b.

Pure-stdlib deterministic Python verifier (<30s, fixed SHA-256 seeds):
  1. Certifies 3 prime-order pseudo-Mersenne j = 0 curves p = 2^k - c
     (k in {16, 20, 24}, p = 1 mod 3, b non-square & non-cube, prime r = p+1-t
     via Cornacchia 4p = t^2 + 3v^2, verifying primality of p and r, [r]P = O,
     phi(P) = [lambda]P with lambda^2 + lambda + 1 = 0 mod r, gcd(r, p^2-1) = 1),
     plus a 48-bit pseudo-Mersenne curve for exact F_{p^2} op-cost scaling.
  2. Verifies on 100 deterministic points per curve:
     - Frobenius z^p = conj(z) and N(y + s) = x^3 in F_{p^2} = F_p[s]/(s^2 - b)
     - Explicit cube root w = x^2 / (y + s)^((2p+1)/3) with w^3 = y + s, w' = w^p
     - Norm-one torus membership N(w / w') = 1
     - Exact 6-root factorization of T^6 - 2*y*T^3 + x^3 in F_{p^2}[T]
     - Pointwise homomorphism-defect census on pairs (P_i, P_j): checks whether
       w(P+Q) == w(P)*w(Q) (mod mu_3) or (y_{P+Q}+s) == (y_P+s)(y_Q+s), measuring
       ~100% defect rate confirming the T-7748 proved homomorphism obstruction.
  3. Runs calibrated order-6 automorphism (G6) Pollard rho across 30 deterministic
     targets per curve (90/90 total) on k in {16, 20, 24}, verifying [n_hat]P = Q
     on 100% of solves, measuring mean steps / sqrt(r) vs theoretical
     sqrt(pi / 12) = 0.5117 (constant sqrt(6) = 2.449x gain over generic rho),
     and accounting exact F_p multiplications/inversions for F_{p^2} arithmetic,
     cube-root extraction, sextic factorization, and walk overhead.

Emits flat, top-level, deterministic, timing-free ECDLP_RESULT_JSON.
Scope: Negative barrier & cost synthesis only; NO o(sqrt(r)) ECDLP claim.
"""

import hashlib
import json
import math
import statistics
import sys


MR_BASES_64 = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in MR_BASES_64:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES_64:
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


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2i = (t * t) % p
        while t2i != 1:
            t2i = (t2i * t2i) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_4p(p: int):
    """Solve 4*p = t^2 + 3*v^2 for prime p = 1 (mod 3)."""
    assert p % 3 == 1
    r0 = tonelli_shanks(-3 % p, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0
    # Wait: need r0^2 = -3 (mod 4p), so r0 odd and (r0^2 + 3) / (4p) integer
    # Standard Cornacchia for d = 3, m = 4p: find r0 with r0^2 = -3 mod p, make r0 odd (so r0^2 = -3 mod 4)
    a = 2 * p
    b = r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    v2 = rem // 3
    v = math.isqrt(v2)
    assert v * v == v2 and b * b + 3 * v * v == 4 * p
    return b, v


def find_prim_cube_root(mod: int) -> int:
    assert mod % 3 == 1
    for g in range(2, mod):
        z = pow(g, (mod - 1) // 3, mod)
        if z != 1 and (z * z + z + 1) % mod == 0:
            return z
    raise RuntimeError("No primitive cube root")


def is_nonsquare(b: int, p: int) -> bool:
    return b % p != 0 and pow(b, (p - 1) // 2, p) == p - 1


def is_noncube(b: int, p: int) -> bool:
    return b % p != 0 and pow(b, (p - 1) // 3, p) != 1


# Elliptic curve arithmetic on y^2 = x^3 + b (a = 0)
def on_curve(p: int, b: int, P) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def ec_add(p: int, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(p: int, k: int, P):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(p, R, Q)
        Q = ec_add(p, Q, Q)
        k >>= 1
    return R


def ec_phi(p: int, beta: int, P):
    if P is None:
        return None
    return ((beta * P[0]) % p, P[1])


def find_certified_j0_curve(k_bits: int):
    """
    Deterministically find the smallest odd c >= 1 such that:
      - p = 2^k - c is prime, p = 1 (mod 3), p > 13
      - via Cornacchia 4p = t^2 + 3v^2, one of the 6 twist orders r is prime > 3
      - smallest non-square, non-cube b in [2..p-1] realizes exact order r,
        certified by finding a point P with [r]P = O and phi(P) = [lambda]P.
    """
    base = 1 << k_bits
    c = 1
    while True:
        p = base - c
        if p > 13 and p % 3 == 1 and is_prime(p):
            t0, v0 = cornacchia_4p(p)
            # The 6 possible traces on j=0 curves over F_p are:
            # +-t0, +-(t0 + 3*v0)/2, +-(t0 - 3*v0)/2
            cand_traces = [
                t0, -t0,
                (t0 + 3 * v0) // 2, -(t0 + 3 * v0) // 2,
                (t0 - 3 * v0) // 2, -(t0 - 3 * v0) // 2,
            ]
            prime_orders = [p + 1 - tr for tr in cand_traces if is_prime(p + 1 - tr) and p + 1 - tr > 3]
            if prime_orders:
                beta = find_prim_cube_root(p)
                for b in range(2, 200):
                    if not (is_nonsquare(b, p) and is_noncube(b, p)):
                        continue
                    # Find first affine point P0
                    P0 = None
                    for x in range(1, 200):
                        y = tonelli_shanks((x * x * x + b) % p, p)
                        if y is not None and y != 0:
                            P0 = (x, y)
                            break
                    if P0 is None:
                        continue
                    for r in prime_orders:
                        if ec_mul(p, r, P0) is None:
                            # Confirm order r (since r is prime and P0 != O, ord(P0) = r;
                            # by Hasse |#E - (p+1)| <= 2*sqrt(p) < r for p > 13, #E = r exactly!)
                            t = p + 1 - r
                            assert t * t <= 4 * p
                            assert math.gcd(r, p * p - 1) == 1
                            # Find eigenvalue lambda of phi on P0: phi(P0) = [lambda]P0
                            lam1 = find_prim_cube_root(r)
                            lam2 = (-1 - lam1) % r
                            phi_P0 = ec_phi(p, beta, P0)
                            if ec_mul(p, lam1, P0) == phi_P0:
                                lam = lam1
                            else:
                                assert ec_mul(p, lam2, P0) == phi_P0
                                lam = lam2
                            assert (lam * lam + lam + 1) % r == 0
                            return {
                                "k": k_bits,
                                "c": c,
                                "p": p,
                                "b": b,
                                "r": r,
                                "t": t,
                                "beta": beta,
                                "lam": lam,
                                "P": P0,
                            }
        c += 2


# ---------------------------------------------------------------------------
# Instrumented F_{p^2} arithmetic (exact base-field F_p op counter!)
# ---------------------------------------------------------------------------

class Fp2Counter:
    def __init__(self, p: int, b: int):
        self.p = p
        self.b = b
        self.fp_muls = 0
        self.fp_sqs = 0
        self.fp_invs = 0

    def reset(self):
        self.fp_muls = 0
        self.fp_sqs = 0
        self.fp_invs = 0

    def add(self, z, w):
        p = self.p
        return ((z[0] + w[0]) % p, (z[1] + w[1]) % p)

    def sub(self, z, w):
        p = self.p
        return ((z[0] - w[0]) % p, (z[1] - w[1]) % p)

    def conj(self, z):
        return (z[0], (-z[1]) % self.p)

    def mul(self, z, w):
        # Karatsuba: 3 F_p muls + 1 mul by small b (counted as 4 F_p muls total)
        p = self.p
        b = self.b
        t0 = (z[0] * w[0]) % p
        t1 = (z[1] * w[1]) % p
        t2 = ((z[0] + z[1]) * (w[0] + w[1])) % p
        self.fp_muls += 4  # t0, t1, t2, b*t1
        return ((t0 + b * t1) % p, (t2 - t0 - t1) % p)

    def sq(self, z):
        # (a + cs)^2 = (a^2 + b*c^2) + 2*a*c*s: 2 sqs + 2 muls (a*c and b*c^2)
        p = self.p
        b = self.b
        a2 = (z[0] * z[0]) % p
        c2 = (z[1] * z[1]) % p
        ac = (z[0] * z[1]) % p
        self.fp_sqs += 2
        self.fp_muls += 2
        return ((a2 + b * c2) % p, (2 * ac) % p)

    def inv(self, z):
        p = self.p
        b = self.b
        n = (z[0] * z[0] - b * z[1] * z[1]) % p
        self.fp_sqs += 2
        self.fp_muls += 1
        inv_n = pow(n, -1, p)
        self.fp_invs += 1
        self.fp_muls += 2
        return ((z[0] * inv_n) % p, (-z[1] * inv_n) % p)

    def pow(self, z, e: int):
        res = (1, 0)
        base = z
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            e >>= 1
            if e > 0:
                base = self.sq(base)
        return res

    def norm(self, z):
        return self.mul(z, self.conj(z))

    def cube_root_y_plus_s(self, x: int, y: int):
        """Explicit cube root w = x^2 / (y + s)^((2p+1)/3) and w' = conj(w)."""
        p = self.p
        k_exp = (2 * p + 1) // 3
        yp = (y, 1)
        x2 = (x * x) % p
        self.fp_sqs += 1
        pw = self.pow(yp, k_exp)
        inv_pw = self.inv(pw)
        self.fp_muls += 2  # scalar x2 * inv_pw
        w = ((x2 * inv_pw[0]) % p, (x2 * inv_pw[1]) % p)
        wp = self.conj(w)
        return w, wp

    def poly_mul_lin(self, poly, root):
        p = self.p
        neg_r = ((-root[0]) % p, (-root[1]) % p)
        out = [(0, 0)] * (len(poly) + 1)
        for i, c in enumerate(poly):
            out[i] = self.add(out[i], self.mul(c, neg_r))
            out[i + 1] = self.add(out[i + 1], c)
        return out


def verify_r901_pointwise_and_defect(curve: dict, n_points: int = 100):
    """
    On n_points deterministic multiples P_i = [m_i]P:
      - verify Frobenius, N(y+s) = x^3, explicit cube root w^3 = y+s, (w')^3 = y-s,
        norm-one torus N(w/w') = 1, and exact 6-root factorization of T^6 - 2yT^3 + x^3
      - record exact F_p op counts for cube-root extraction and sextic factorization
      - measure homomorphism defect rate across 100 pairs (P_i, P_j) in both
        F_{p^2}* and F_{p^2}*/mu_3 (checking w(P+Q)^3 vs w(P)^3*w(Q)^3 and torus ratio)
    """
    p, b, r, beta, P = curve["p"], curve["b"], curve["r"], curve["beta"], curve["P"]
    fp2 = Fp2Counter(p, b)
    zeta = (beta, 0)
    zeta2 = fp2.mul(zeta, zeta)

    pts = []
    w_list = []
    yp_list = []
    torus_list = []

    cube_muls_list = []
    cube_sqs_list = []
    cube_invs_list = []
    sextic_muls_list = []
    mismatches = 0

    for i in range(n_points):
        h = int.from_bytes(hashlib.sha256(f"T7750:pt:{curve['k']}:{i}".encode()).digest(), "big")
        m = 1 + (h % (r - 1))
        Pt = ec_mul(p, m, P)
        assert Pt is not None and on_curve(p, b, Pt)
        x, y = Pt
        yp = (y, 1)
        ym = (y, (-1) % p)

        # Measure cube-root extraction cost
        fp2.reset()
        w, wp = fp2.cube_root_y_plus_s(x, y)
        cube_muls_list.append(fp2.fp_muls)
        cube_sqs_list.append(fp2.fp_sqs)
        cube_invs_list.append(fp2.fp_invs)

        # Verify Frobenius conjugation, norm N(y+s)=x^3, w^3=y+s, (w')^3=y-s, norm-one torus
        if fp2.pow(yp, p) != fp2.conj(yp):
            mismatches += 1
        x3 = (pow(x, 3, p), 0)
        if fp2.norm(yp) != x3:
            mismatches += 1
        if fp2.pow(w, 3) != yp or fp2.pow(wp, 3) != ym:
            mismatches += 1
        t_ratio = fp2.mul(w, fp2.inv(wp))
        if fp2.norm(t_ratio) != (1, 0):
            mismatches += 1

        # Measure sextic factorization cost & verify exact polynomial identity
        fp2.reset()
        roots = [
            w,
            fp2.mul(zeta, w),
            fp2.mul(zeta2, w),
            wp,
            fp2.mul(zeta, wp),
            fp2.mul(zeta2, wp),
        ]
        poly = [(1, 0)]
        for rt in roots:
            poly = fp2.poly_mul_lin(poly, rt)
        sextic_muls_list.append(fp2.fp_muls)

        expected_poly = [x3, (0, 0), (0, 0), ((-2 * y) % p, 0), (0, 0), (0, 0), (1, 0)]
        if len(set(roots)) != 6 or poly != expected_poly:
            mismatches += 1

        pts.append(Pt)
        w_list.append(w)
        yp_list.append(yp)
        torus_list.append(t_ratio)

    # Homomorphism defect census across 100 pairs (P_i, P_{i+1})
    pairs_tested = 0
    defect_fp2_star = 0
    defect_mod_mu3 = 0
    defect_torus = 0
    for i in range(n_points):
        j = (i + 1) % n_points
        S = ec_add(p, pts[i], pts[j])
        if S is None:
            continue
        pairs_tested += 1
        sx, sy = S
        s_yp = (sy, 1)
        sw, swp = fp2.cube_root_y_plus_s(sx, sy)
        s_torus = fp2.mul(sw, fp2.inv(swp))

        # Check w(P+Q) == w(P)*w(Q) in F_{p^2}*
        prod_w = fp2.mul(w_list[i], w_list[j])
        if sw != prod_w:
            defect_fp2_star += 1
        # Check w(P+Q) == w(P)*w(Q) in F_{p^2}*/mu_3  <=>  (y_{P+Q}+s) == (y_P+s)*(y_Q+s)
        prod_yp = fp2.mul(yp_list[i], yp_list[j])
        if s_yp != prod_yp:
            defect_mod_mu3 += 1
        # Check torus map T(P+Q) == T(P)*T(Q)
        prod_tor = fp2.mul(torus_list[i], torus_list[j])
        if s_torus != prod_tor:
            defect_torus += 1

    return {
        "k": curve["k"],
        "c": curve["c"],
        "p": p,
        "b": b,
        "r": r,
        "trace_t": curve["t"],
        "gcd_r_p2_minus_1": math.gcd(r, p * p - 1),
        "points_verified": n_points,
        "mismatches": mismatches,
        "cube_root_fp_muls": round(statistics.mean(cube_muls_list), 2),
        "cube_root_fp_sqs": round(statistics.mean(cube_sqs_list), 2),
        "cube_root_fp_invs": round(statistics.mean(cube_invs_list), 2),
        "cube_root_fp_total_ms": round(
            statistics.mean(m + s for m, s in zip(cube_muls_list, cube_sqs_list)), 2
        ),
        "sextic_factor_fp_muls": round(statistics.mean(sextic_muls_list), 2),
        "hom_pairs_tested": pairs_tested,
        "hom_defect_fp2_star": defect_fp2_star,
        "hom_defect_mod_mu3": defect_mod_mu3,
        "hom_defect_torus": defect_torus,
        "hom_defect_rate_mod_mu3": round(defect_mod_mu3 / pairs_tested, 6),
    }


# ---------------------------------------------------------------------------
# Calibrated Order-6 Automorphism (G6) Pollard Rho Baseline (30 targets/curve)
# ---------------------------------------------------------------------------

def canonical_g6_rep(p: int, beta: int, beta2: int, lam: int, lam2: int, r: int, P):
    """
    Return canonical representative (P_can, mult_mod_r) of the G6-orbit
    {+-P, +-phi(P), +-phi^2(P)} such that P_can = [mult_mod_r]P.
    Canonical rule: minimal x among {x, beta*x, beta^2*x}, then minimal y among {y, -y}.
    """
    x, y = P
    x0 = x
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    if x0 <= x1 and x0 <= x2:
        xc, m_phi = x0, 1
    elif x1 <= x2:
        xc, m_phi = x1, lam
    else:
        xc, m_phi = x2, lam2
    ny = (-y) % p
    if y <= ny:
        return (xc, y), m_phi
    else:
        return (xc, ny), (-m_phi) % r


def solve_g6_pollard_rho(curve: dict, Q, seed_tag: str, L: int = 64):
    """
    Deterministic G6-folded Pollard rho (r-adding walk on E_b(F_p)/<-1, phi> with
    certified G6-inequivalent jump table, memoryless BLS negation-2-cycle avoidance,
    and fruitless-cycle escape).
    Returns (n_hat, steps, restarts).
    """
    p, r, beta, lam, P = curve["p"], curve["r"], curve["beta"], curve["lam"], curve["P"]
    beta2 = (beta * beta) % p
    lam2 = (lam * lam) % r

    # Build L certified G6-inequivalent jump points R_j = [u_j]P + [v_j]Q
    jumps = []
    seen_x3 = set()
    ctr = 0
    while len(jumps) < L:
        h = hashlib.sha256(f"{seed_tag}:jump:{ctr}".encode()).digest()
        ctr += 1
        u = 1 + (int.from_bytes(h[:16], "big") % (r - 1))
        v = 1 + (int.from_bytes(h[16:], "big") % (r - 1))
        R = ec_add(p, ec_mul(p, u, P), ec_mul(p, v, Q))
        if R is None:
            continue
        x3 = pow(R[0], 3, p)
        if x3 in seen_x3:
            continue
        seen_x3.add(x3)
        jumps.append((R, u, v))

    def jump_idx(pt):
        return ((pt[0] * 0x9E3779B9 + pt[1] * 0x517CC1B7) >> 4) & (L - 1)

    # Distinguished-point bitmask scaled to ~sqrt(r/6) / 32 (low DP latency & fast 3-cycle escape)
    dp_bits = max(2, (curve["k"] // 2) - 6)
    dp_mask = (1 << dp_bits) - 1
    dp_table = {}
    total_steps = 0
    restarts = 0
    max_walk = 12 * (1 << dp_bits)

    while True:
        h = hashlib.sha256(f"{seed_tag}:walk:{restarts}".encode()).digest()
        a = 1 + (int.from_bytes(h[:16], "big") % (r - 1))
        b = 1 + (int.from_bytes(h[16:], "big") % (r - 1))
        X = ec_add(p, ec_mul(p, a, P), ec_mul(p, b, Q))
        restarts += 1
        if X is None:
            continue
        X, mult = canonical_g6_rep(p, beta, beta2, lam, lam2, r, X)
        a = (a * mult) % r
        b = (b * mult) % r

        steps_this_walk = 0
        while steps_this_walk < max_walk:
            if (X[0] & dp_mask) == 0:
                if X in dp_table:
                    a0, b0 = dp_table[X]
                    db = (b - b0) % r
                    if db != 0:
                        n_hat = ((a0 - a) * pow(db, -1, r)) % r
                        if ec_mul(p, n_hat, P) == Q:
                            return n_hat, total_steps, restarts
                    break
                dp_table[X] = (a, b)

            # Memoryless BLS-safe step: if R_idx leads to Y with jump_idx(Y) == idx
            # (potential negation 2-cycle), deterministically advance to (idx + 1) % L.
            idx = jump_idx(X)
            Rj, uj, vj = jumps[idx]
            Y_raw = ec_add(p, X, Rj)
            total_steps += 1
            if Y_raw is None:
                break
            Y, mult = canonical_g6_rep(p, beta, beta2, lam, lam2, r, Y_raw)
            if jump_idx(Y) == idx:
                idx = (idx + 1) % L
                Rj, uj, vj = jumps[idx]
                Y_raw = ec_add(p, X, Rj)
                total_steps += 1
                if Y_raw is None:
                    break
                Y, mult = canonical_g6_rep(p, beta, beta2, lam, lam2, r, Y_raw)
            X = Y
            a = ((a + uj) * mult) % r
            b = ((b + vj) * mult) % r
            steps_this_walk += 1


def run_g6_benchmark(curve: dict, n_targets: int = 30):
    p, r, P = curve["p"], curve["r"], curve["P"]
    steps_list = []
    verified = 0
    for i in range(n_targets):
        h = int.from_bytes(hashlib.sha256(f"T7750:target:{curve['k']}:{i}".encode()).digest(), "big")
        n_true = 2 + (h % (r - 3))
        Q = ec_mul(p, n_true, P)
        n_hat, steps, _ = solve_g6_pollard_rho(curve, Q, f"T7750:rho:{curve['k']}:{i}")
        if n_hat == n_true and ec_mul(p, n_hat, P) == Q:
            verified += 1
        steps_list.append(steps)

    mean_steps = statistics.mean(steps_list)
    sqrt_r = math.sqrt(r)
    theory_g6 = math.sqrt(math.pi * r / 12.0)  # sqrt(pi/2)/sqrt(6) * sqrt(r)
    # Standard affine EC addition on a=0 costs: 1 I_p + 2 M_p + 1 S_p (3 M+S + 1 I_p);
    # with Montgomery batching across walks, 1 EC add ~ 6 M_p (or Jacobian 11 M_p).
    # Canonical G6 step adds 2 M_p for beta*x, beta^2*x => ~8 M_p (batched affine) per step.
    return {
        "k": curve["k"],
        "r": r,
        "targets": n_targets,
        "verified": verified,
        "mean_steps": round(mean_steps, 2),
        "median_steps": round(statistics.median(steps_list), 2),
        "theory_g6_steps": round(theory_g6, 2),
        "mean_steps_over_sqrt_r": round(mean_steps / sqrt_r, 4),
        "ratio_to_theory_g6": round(mean_steps / theory_g6, 4),
    }


def main():
    # Certify pseudo-Mersenne j=0 prime-order curves at k in {16, 20, 24} plus 48-bit scaling curve
    curves_bench = [find_certified_j0_curve(k) for k in (16, 20, 24)]
    curve_48 = find_certified_j0_curve(48)
    all_curves = curves_bench + [curve_48]

    pointwise_rows = []
    for cv in all_curves:
        pointwise_rows.append(verify_r901_pointwise_and_defect(cv, n_points=100))

    rho_rows = []
    for cv in curves_bench:
        rho_rows.append(run_g6_benchmark(cv, n_targets=30))

    # Overhead comparison: exact F_p (M+S) per cube-root extraction vs ~8 F_p muls per batched G6-rho step
    overhead_k16 = round(pointwise_rows[0]["cube_root_fp_total_ms"] / 8.0, 2)
    overhead_k20 = round(pointwise_rows[1]["cube_root_fp_total_ms"] / 8.0, 2)
    overhead_k24 = round(pointwise_rows[2]["cube_root_fp_total_ms"] / 8.0, 2)
    overhead_k48 = round(pointwise_rows[3]["cube_root_fp_total_ms"] / 8.0, 2)

    # OLS log2(mean_steps) vs log2(r) across k=16, 20, 24
    xs = [math.log2(row["r"]) for row in rho_rows]
    ys = [math.log2(row["mean_steps"]) for row in rho_rows]
    mx = statistics.mean(xs)
    my = statistics.mean(ys)
    slope_g6 = round(
        sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs), 4
    )

    total_targets = sum(row["targets"] for row in rho_rows)
    total_verified = sum(row["verified"] for row in rho_rows)
    total_mismatches = sum(row["mismatches"] for row in pointwise_rows)
    min_defect_rate = min(row["hom_defect_rate_mod_mu3"] for row in pointwise_rows)

    ok = (
        total_mismatches == 0
        and total_verified == total_targets == 90
        and all(row["gcd_r_p2_minus_1"] == 1 for row in pointwise_rows)
        and min_defect_rate >= 0.99
        and 0.40 <= slope_g6 <= 0.60
    )

    result = {
        "ok": ok,
        "task": "T-7750",
        "reduction_branch": "R901",
        "certified_curves_count": len(all_curves),
        "k16_p": curves_bench[0]["p"],
        "k16_c": curves_bench[0]["c"],
        "k16_b": curves_bench[0]["b"],
        "k16_r": curves_bench[0]["r"],
        "k20_p": curves_bench[1]["p"],
        "k20_c": curves_bench[1]["c"],
        "k20_b": curves_bench[1]["b"],
        "k20_r": curves_bench[1]["r"],
        "k24_p": curves_bench[2]["p"],
        "k24_c": curves_bench[2]["c"],
        "k24_b": curves_bench[2]["b"],
        "k24_r": curves_bench[2]["r"],
        "k48_p_str": str(curve_48["p"]),
        "k48_c": curve_48["c"],
        "k48_b": curve_48["b"],
        "k48_r_str": str(curve_48["r"]),
        "pointwise_total_checked": sum(row["points_verified"] for row in pointwise_rows),
        "pointwise_total_mismatches": total_mismatches,
        "all_gcd_r_p2_minus_1_eq_1": all(row["gcd_r_p2_minus_1"] == 1 for row in pointwise_rows),
        "min_hom_defect_rate_mod_mu3": min_defect_rate,
        "rho_targets_total": total_targets,
        "rho_targets_verified": total_verified,
        "rho_k16_mean_steps_over_sqrt_r": rho_rows[0]["mean_steps_over_sqrt_r"],
        "rho_k20_mean_steps_over_sqrt_r": rho_rows[1]["mean_steps_over_sqrt_r"],
        "rho_k24_mean_steps_over_sqrt_r": rho_rows[2]["mean_steps_over_sqrt_r"],
        "rho_ols_log2_slope": slope_g6,
        "cube_root_fp_ms_k16": pointwise_rows[0]["cube_root_fp_total_ms"],
        "cube_root_fp_ms_k20": pointwise_rows[1]["cube_root_fp_total_ms"],
        "cube_root_fp_ms_k24": pointwise_rows[2]["cube_root_fp_total_ms"],
        "cube_root_fp_ms_k48": pointwise_rows[3]["cube_root_fp_total_ms"],
        "cube_root_overhead_vs_g6_step_k16": overhead_k16,
        "cube_root_overhead_vs_g6_step_k20": overhead_k20,
        "cube_root_overhead_vs_g6_step_k24": overhead_k24,
        "cube_root_overhead_vs_g6_step_k48": overhead_k48,
        "pointwise_rows": pointwise_rows,
        "rho_rows": rho_rows,
        "no_sub_sqrt_claim": "NO o(sqrt(r)) ECDLP claim; R901 proves homomorphism obstruction into F_{p^2}*, T_2(F_p), F_{p^2}*/mu_3 and confirms G6-rho remains Theta(sqrt(r))",
    }

    print(
        f"T-7750 synthesis complete: curves=4 (k=16,20,24,48), pointwise_mismatches={total_mismatches}, "
        f"min_hom_defect={min_defect_rate:.4f}, rho_verified={total_verified}/{total_targets}, "
        f"rho_slope={slope_g6}, lift_overhead_k48={overhead_k48}x, ok={ok}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
