"""
Exact pure-Python verification of the Quotient-Equivariance Impossibility,
Exact a=0 Velu Quotient-Degree Barrier, G_6-Orbit Addition-Multiplicity Law,
and Calibrated Order-6 Automorphism Pollard Rho Baseline for prime-order
j = 0 CM curves y^2 = x^3 + b over pseudo-Mersenne primes p = 2^k - c (Task T-0104).

Pure Python standard library only. Deterministic, zero external dependencies.
Prints a single-line JSON object to stdout for automated reproduction checking.
"""

import json
import math
import random
import time


# =============================================================================
# 1. Exact Number Theory, F_p / F_{p^2} Arithmetic, and j=0 Curve Arithmetic
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    # Deterministic Miller-Rabin for 64-bit and strong probable prime for 256-bit
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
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
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def sqrt_mod_p(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def find_non_square(p: int) -> int:
    for u in range(2, p):
        if legendre(u, p) == -1:
            return u
    raise RuntimeError("No non-square found")


def find_cube_root_unity(p: int) -> int:
    """Return smallest primitive cube root of unity beta != 1 mod p (p = 1 mod 3)."""
    assert (p - 1) % 3 == 0
    exp = (p - 1) // 3
    for g in range(2, p):
        b = pow(g, exp, p)
        if b != 1:
            b2 = (b * b) % p
            return min(b, b2)
    raise RuntimeError("No cube root of unity found")


def cornacchia_4p(p: int):
    """Solve 4p = A^2 + 3 B^2 for prime p = 1 mod 3 using Cornacchia's algorithm."""
    assert p % 3 == 1
    r0 = sqrt_mod_p((-3) % p, p)
    if r0 is None:
        raise RuntimeError("Sqrt(-3) not found")
    if r0 % 2 == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    c = math.isqrt(rem // 3)
    assert b * b + 3 * c * c == 4 * p
    return b, c


def j0_six_orders(p: int):
    """Return the 6 possible orders of E_b / F_p : y^2 = x^3 + b (p = 1 mod 3)."""
    A, B = cornacchia_4p(p)
    traces = [
        A,
        -A,
        (A + 3 * B) // 2,
        -(A + 3 * B) // 2,
        (A - 3 * B) // 2,
        -(A - 3 * B) // 2,
    ]
    return sorted({p + 1 - t for t in traces})


class Fp2:
    __slots__ = ("p", "nu")

    def __init__(self, p: int, nu: int):
        self.p = p
        self.nu = nu

    def add(self, a, b):
        p = self.p
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)

    def sub(self, a, b):
        p = self.p
        return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)

    def neg(self, a):
        p = self.p
        return ((-a[0]) % p, (-a[1]) % p)

    def mul(self, a, b):
        p = self.p
        return (
            (a[0] * b[0] + self.nu * a[1] * b[1]) % p,
            (a[0] * b[1] + a[1] * b[0]) % p,
        )

    def inv(self, a):
        p = self.p
        norm = (a[0] * a[0] - self.nu * a[1] * a[1]) % p
        inv_n = pow(norm, p - 2, p)
        return ((a[0] * inv_n) % p, (-a[1] * inv_n) % p)

    def div(self, a, b):
        return self.mul(a, self.inv(b))

    def pow(self, a, e: int):
        res = (1, 0)
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def is_zero(self, a) -> bool:
        return a[0] == 0 and a[1] == 0

    def sqrt(self, a):
        p = self.p
        if a == (0, 0):
            return (0, 0)
        if a[1] == 0:
            r = sqrt_mod_p(a[0], p)
            if r is not None:
                return (r, 0)
            c = sqrt_mod_p((a[0] * pow(self.nu, p - 2, p)) % p, p)
            return (0, c) if c is not None else None
        norm = (a[0] * a[0] - self.nu * a[1] * a[1]) % p
        s = sqrt_mod_p(norm, p)
        if s is None:
            return None
        inv2 = (p + 1) // 2
        for sign in (s, (-s) % p):
            u2 = ((a[0] + sign) * inv2) % p
            u = sqrt_mod_p(u2, p)
            if u is not None and u != 0:
                v = (a[1] * pow((2 * u) % p, p - 2, p)) % p
                if self.mul((u, v), (u, v)) == a:
                    return (u, v)
        return None


class J0Curve:
    """Prime-order j=0 CM curve E_b / F_p : y^2 = x^3 + b (p = 1 mod 3)."""

    def __init__(self, p: int, b: int, r: int):
        self.p = p
        self.b = b % p
        self.r = r
        self.beta = find_cube_root_unity(p)
        self.beta2 = (self.beta * self.beta) % p
        self.lam = find_cube_root_unity(r) if (r - 1) % 3 == 0 else None
        self.nu = find_non_square(p) if p < 10000 else None
        self.fp2 = Fp2(p, self.nu) if self.nu is not None else None

    def is_on_curve(self, P) -> bool:
        if P is None:
            return True
        x, y = P
        return (y * y - (x * x * x + self.b)) % self.p == 0

    def neg(self, P):
        return None if P is None else (P[0], (-P[1]) % self.p)

    def phi(self, P):
        return None if P is None else ((self.beta * P[0]) % self.p, P[1])

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        p = self.p
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1) * pow((2 * y1) % p, p - 2, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k: int, P):
        if P is None or k == 0:
            return None
        if k < 0:
            P = self.neg(P)
            k = -k
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R

    def add_fp2(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        F = self.fp2
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if F.is_zero(F.add(y1, y2)):
                return None
            num = F.mul((3 % self.p, 0), F.mul(x1, x1))
            den = F.mul((2 % self.p, 0), y1)
            lam = F.div(num, den)
        else:
            lam = F.div(F.sub(y2, y1), F.sub(x2, x1))
        x3 = F.sub(F.sub(F.mul(lam, lam), x1), x2)
        y3 = F.sub(F.mul(lam, F.sub(x1, x3)), y1)
        return (x3, y3)

    def find_generator(self):
        p = self.p
        for x in range(1, p):
            rhs = (x * x * x + self.b) % p
            y = sqrt_mod_p(rhs, p)
            if y is not None and y != 0:
                P = (x, y)
                if self.mul(self.r, P) is None:
                    # Align lambda so that phi(P) == [lam]P
                    phiP = self.phi(P)
                    if self.lam is not None:
                        if self.mul(self.lam, P) != phiP:
                            self.lam = (self.lam * self.lam) % self.r
                            assert self.mul(self.lam, P) == phiP
                    return P
        raise RuntimeError("No generator found")

    def sample_fp2_outside_fp(self, count: int):
        F = self.fp2
        p = self.p
        pts = []
        for x1 in range(1, p):
            for x0 in range(p):
                x = (x0, x1)
                rhs = F.add(F.mul(F.mul(x, x), x), (self.b, 0))
                y = F.sqrt(rhs)
                if y is not None:
                    pts.append((x, y))
                    if len(pts) >= count:
                        return pts
                    if not F.is_zero(y):
                        pts.append((x, F.neg(y)))
                        if len(pts) >= count:
                            return pts
        return pts


def find_pseudo_mersenne_j0_curve(k_bits: int, min_r: int = 7, req_k_emb=None):
    """
    Find smallest c > 0 such that p = 2^k - c is prime, p = 1 mod 3, and
    some b in 1..60 gives prime-order #E_b(F_p) = r (cofactor h = 1).
    """
    base = 1 << k_bits
    for c in range(1, min(base - 5, 5000)):
        p = base - c
        if p < 7 or p % 3 != 1 or not is_prime(p):
            continue
        orders = [r for r in j0_six_orders(p) if r >= min_r and is_prime(r)]
        if not orders:
            continue
        for r in orders:
            if req_k_emb is not None:
                if req_k_emb == 0 and r != p:
                    continue
                if req_k_emb == 1 and (p - 1) % r != 0:
                    continue
                if req_k_emb == 2 and (p + 1) % r != 0:
                    continue
                if req_k_emb == 3 and (r == p or (p - 1) % r == 0 or (p + 1) % r == 0):
                    continue
            for b in range(1, min(p, 80)):
                # Prime order r >= 7 forces r = 1 (mod 6), so b is neither square nor cube mod p
                if legendre(b, p) != -1 or pow(b, (p - 1) // 3, p) == 1:
                    continue
                E_test = J0Curve(p, b, r)
                for x in range(1, min(p, 60)):
                    rhs = (x * x * x + b) % p
                    y = sqrt_mod_p(rhs, p)
                    if y is not None and y != 0:
                        P0 = (x, y)
                        if E_test.mul(r, P0) is None:
                            P = E_test.find_generator()
                            return c, E_test, P
                        break
    raise RuntimeError(f"No pseudo-Mersenne j=0 curve found for k={k_bits}")


def embedding_degree(p: int, r: int) -> int:
    if p % r == 0:
        return 0
    k = 1
    cur = p % r
    while cur != 1:
        cur = (cur * p) % r
        k += 1
    return k


# =============================================================================
# 2. Part 1: Closed-Form a=0 Velu Descent Verification (H = mu_2, mu_3, G_6)
# =============================================================================

def eval_W_and_dW_fp2(E: J0Curve, t_orbits, t, F: Fp2):
    """
    Evaluate W(t) and W'(t) in F_{p^2} for the closed-form a=0 Velu isogeny:
      W(t)  = 1 + sum_{t_Q} [ 18*t_Q/(t - t_Q) + 12*(t_Q + b)*(t + 2*t_Q)/(t - t_Q)^2 ]
      W'(t) = sum_{t_Q} [ -18*t_Q/(t - t_Q)^2 + 12*(t_Q + b)*(-t - 5*t_Q)/(t - t_Q)^3 ]
    Verify derivative: d/dt [ (t + 2 t_Q)/(t - t_Q)^2 ]
      = [ (t - t_Q)^2 - 2*(t + 2 t_Q)*(t - t_Q) ] / (t - t_Q)^4
      = [ (t - t_Q) - 2*(t + 2 t_Q) ] / (t - t_Q)^3
      = (-t - 5 t_Q) / (t - t_Q)^3.
    """
    p = E.p
    W = (1, 0)
    dW = (0, 0)
    for tQ in t_orbits:
        dt = F.sub(t, (tQ, 0))
        inv1 = F.inv(dt)
        inv2 = F.mul(inv1, inv1)
        inv3 = F.mul(inv2, inv1)
        c18 = (18 * tQ) % p
        c12 = (12 * ((tQ + E.b) % p)) % p
        num_W = F.add(t, ((2 * tQ) % p, 0))
        W = F.add(W, F.mul((c18, 0), inv1))
        W = F.add(W, F.mul((c12, 0), F.mul(num_W, inv2)))

        num_dW = F.neg(F.add(t, ((5 * tQ) % p, 0)))
        dW = F.add(dW, F.mul(((-c18) % p, 0), inv2))
        dW = F.add(dW, F.mul((c12, 0), F.mul(num_dW, inv3)))
    return W, dW


def verify_velu_quotient_suite():
    # Select 5 prime-order pseudo-Mersenne j=0 curves covering anomalous r=p=7,
    # and growing pseudo-Mersenne sizes k=4, 5, 6, 7.
    configs = [
        ("k3_anom_p7", 3, 7, 0),    # p = 2^3 - 1 = 7, r = 7 (anomalous!)
        ("k4_pm_p13", 4, 7, 3),     # p = 13, r = 19 (general k >= 3)
        ("k5_pm_p31", 5, 19, 3),    # p = 31 (Mersenne!), r prime
        ("k6_pm_p61", 6, 31, 3),    # p = 61, r prime
        ("k7_pm_p127", 7, 61, 3),   # p = 127 (Mersenne!), r prime
    ]
    rows = []
    total_fp2_checks = 0
    for tag, kb, min_r, req_k in configs:
        c, E, P = find_pseudo_mersenne_j0_curve(kb, min_r=min_r, req_k_emb=req_k)
        p, r = E.p, E.r
        F = E.fp2
        assert (r - 1) % 6 == 0
        K = (r - 1) // 6

        # Enumerate all r - 1 affine points and group into K G_6-orbits by t = x^3
        t_orbits = sorted({pow(E.mul(i, P)[0], 3, p) for i in range(1, r)})
        assert len(t_orbits) == K

        # Compute exact Velu image curve parameter b' = b - 7 * sum_{O_Q} (30 t_Q + 12 b)
        # Since h = 1, <P> = E_b(F_p) = ker(pi_p - 1), so the normalized Velu r-isogeny
        # is a self-isogeny on E_b with a' = 0 and b' = b identically!
        w_sum = sum((30 * tQ + 12 * E.b) % p for tQ in t_orbits) % p
        b_prime = (E.b - 7 * w_sum) % p
        assert b_prime == E.b, f"Expected b' == b on h=1 j=0 curve, got {b_prime} != {E.b}"

        # Sample >= 2r + 5 points in E(F_{p^2}) \ E(F_p)
        ver_pts = E.sample_fp2_outside_fp(count=2 * r + 5)
        assert len(ver_pts) >= 2 * r + 1
        P_fp2 = ((P[0], 0), (P[1], 0))

        for R in ver_pts:
            RT = E.add_fp2(R, P_fp2)
            # Evaluate on R
            xR, yR = R
            tR = F.mul(F.mul(xR, xR), xR)
            WR, dWR = eval_W_and_dW_fp2(E, t_orbits, tR, F)
            xpR = F.mul(xR, WR)
            tpR = F.mul(tR, F.mul(F.mul(WR, WR), WR))
            ypR = F.mul(yR, F.add(WR, F.mul((3 % p, 0), F.mul(tR, dWR))))
            # Verify image lies on a'=0 curve y'^2 = x'^3 + b'
            assert F.mul(ypR, ypR) == F.add(tpR, (b_prime, 0))
            assert F.mul(F.mul(xpR, xpR), xpR) == tpR

            # Evaluate on R + P
            xRT, yRT = RT
            tRT = F.mul(F.mul(xRT, xRT), xRT)
            WRT, dWRT = eval_W_and_dW_fp2(E, t_orbits, tRT, F)
            xpRT = F.mul(xRT, WRT)
            tpRT = F.mul(tRT, F.mul(F.mul(WRT, WRT), WRT))
            ypRT = F.mul(yRT, F.add(WRT, F.mul((3 % p, 0), F.mul(tRT, dWRT))))

            # Verify exact tau_P invariance on ALL THREE quotients x', y', t'
            assert xpR == xpRT
            assert ypR == ypRT
            assert tpR == tpRT

            # Verify exact phi-invariance of y' and t'
            phiR = (F.mul((E.beta, 0), xR), yR)
            tPhi = F.mul(F.mul(phiR[0], phiR[0]), phiR[0])
            assert tPhi == tR  # t(phi(R)) == t(R) => t' and y' identically phi-invariant!

        total_fp2_checks += len(ver_pts)
        rows.append({
            "tag": tag,
            "k_bits": kb,
            "c": c,
            "p": p,
            "b": E.b,
            "b_prime": b_prime,
            "a_prime": 0,
            "r": r,
            "K_orbits": K,
            "embedding_degree": embedding_degree(p, r),
            "verified_fp2_pts": len(ver_pts),
            "velu_exact_quotient_deg": r,
        })
    return rows, total_fp2_checks


# =============================================================================
# 3. Part 2: G_6-Orbit Addition Multiplicity & Quotient Degree Barriers
# =============================================================================

def verify_orbit_multiplicity_and_quotient_bounds(seed: int = 20261211):
    rng = random.Random(seed)
    # 6 prime-order pseudo-Mersenne j=0 curves spanning r from 13 up to 109
    orbit_suite = []
    for kb, min_r in ((4, 13), (5, 19), (5, 31), (6, 37), (6, 61), (7, 97)):
        c, E, P = find_pseudo_mersenne_j0_curve(kb, min_r=min_r)
        if any(row[2].r == E.r and row[2].p == E.p for row in orbit_suite):
            continue
        orbit_suite.append((kb, c, E, P))

    orbit_stats = []
    quotient_shift_tests = 0
    quotient_shift_violations = 0
    quotient_binary_tests = 0
    quotient_binary_violations = 0

    for kb, c, E, P in orbit_suite:
        p, r = E.p, E.r
        sub = [None]
        cur = P
        for _ in range(r - 1):
            sub.append(cur)
            cur = E.add(cur, P)
        t_vals = [None] + [pow(sub[i][0], 3, p) for i in range(1, r)]
        y_vals = [None] + [sub[i][1] for i in range(1, r)]
        x_vals = [None] + [sub[i][0] for i in range(1, r)]

        # 3A. Exact G_6-orbit addition multiplicity |(O_R + O_P) / G_6|
        lam = E.lam
        lam2 = (lam * lam) % r
        mu6 = [1, r - 1, lam, r - lam, lam2, r - lam2]

        # Canonical representative of each G_6-orbit in 1..r-1 is min scalar in orbit
        orbits_seen = set()
        hist = {}
        for s in range(1, r):
            canon = min((s * u) % r for u in mu6)
            if canon in orbits_seen:
                continue
            orbits_seen.add(canon)
            # Image orbits of O_R + O_P = {G_6 * (s + u) : u in mu6}
            img_orbits = set()
            for u in mu6:
                tot = (canon + u) % r
                if tot == 0:
                    img_orbits.add(0)
                else:
                    img_orbits.add(min((tot * v) % r for v in mu6))
            cnt = len(img_orbits)
            hist[cnt] = hist.get(cnt, 0) + 1
        K = (r - 1) // 6
        assert len(orbits_seen) == K
        if r >= 43:
            expected_hist = {4: 3, 5: 4}
            if K > 7:
                expected_hist[6] = K - 7
            assert hist == expected_hist, f"Unexpected histogram {hist} for r={r}"
        full_6 = hist.get(6, 0)
        exceptional = K - full_6
        orbit_stats.append({
            "p": p,
            "c": c,
            "r": r,
            "K_orbits": K,
            "full_6_split_orbits": full_6,
            "exceptional_orbits": exceptional,
            "multiplicity_hist": {str(k): v for k, v in sorted(hist.items())},
        })

        # 3B. Partial-support shift bound on H in {mu_2 (x), mu_3 (y), G_6 (t=x^3)}
        # For rational h(u) = num(u) / den(u) of degree m in {1, 2, 3},
        # |{R in E(F_p) : h(u_H(R + T)) = M(h(u_H(R)))}| <= (d + 1) * |H| * m
        for H_size, u_vals in ((2, x_vals), (3, y_vals), (6, t_vals)):
            for m in (1, 2, 3):
                for trial in range(4):
                    # Random rational h(u) = num(u) / den(u) of degree m
                    num = [rng.randrange(p) for _ in range(m)] + [rng.randrange(1, p)]
                    den = [rng.randrange(p) for _ in range(m)] + [rng.randrange(1, p)] if trial >= 2 else [1]
                    # Evaluate f(R) = h(u_H(R)) on all R in E(F_p)
                    f_vals = [None] * r
                    if len(den) == 1:
                        f_vals[0] = None  # pole at O
                    else:
                        f_vals[0] = (num[-1] * pow(den[-1], p - 2, p)) % p
                    for i in range(1, r):
                        u = u_vals[i]
                        nv = 0
                        for coef in reversed(num):
                            nv = (nv * u + coef) % p
                        dv = 0
                        for coef in reversed(den):
                            dv = (dv * u + coef) % p
                        f_vals[i] = None if dv == 0 else (nv * pow(dv, p - 2, p)) % p
                    if len({v for v in f_vals if v is not None}) < 2:
                        continue
                    shift = rng.randrange(1, r)
                    c_add = rng.randrange(1, p)
                    lam_m = rng.randrange(1, p)
                    qa, qb, qc = rng.randrange(1, p), rng.randrange(p), rng.randrange(p)
                    maps = [
                        (1, lambda z, ca=c_add: None if z is None else (z + ca) % p),
                        (1, lambda z, lm=lam_m: None if z is None else (lm * z) % p),
                        (2, lambda z, a=qa, b=qb, cc=qc: None if z is None else (a * z * z + b * z + cc) % p),
                    ]
                    for d_map, Mfn in maps:
                        hits = sum(1 for i in range(r) if f_vals[(i + shift) % r] == Mfn(f_vals[i]))
                        quotient_shift_tests += 1
                        if hits > (d_map + 1) * H_size * m:
                            quotient_shift_violations += 1

        # 3C. Binary algebraic group-law proxy on t = x^3 (|H|=6) and y (|H|=3)
        ops = [
            (1, lambda u, v: (u + v) % p),
            (1, lambda u, v: (u * v) % p),
            (1, lambda u, v: None if (1 + u * v) % p == 0 else ((u + v) * pow((1 + u * v) % p, p - 2, p)) % p),
        ]
        for H_size, u_vals in ((3, y_vals), (6, t_vals)):
            for m in (1, 2):
                # Non-constant polynomial h(u) of degree m
                num = [rng.randrange(p) for _ in range(m)] + [1]
                f_vals = [None] * r
                for i in range(1, r):
                    u = u_vals[i]
                    nv = 0
                    for coef in reversed(num):
                        nv = (nv * u + coef) % p
                    f_vals[i] = nv
                for d1, op in ops:
                    agree = 0
                    for i in range(1, r):
                        fi = f_vals[i]
                        for j in range(1, r):
                            ij = (i + j) % r
                            if ij == 0:
                                continue
                            out = op(fi, f_vals[j])
                            if out is not None and out == f_vals[ij]:
                                agree += 1
                    bound = (d1 + 1) * H_size * m * (r - 1)
                    quotient_binary_tests += 1
                    if agree > bound:
                        quotient_binary_violations += 1

    return {
        "orbit_stats": orbit_stats,
        "quotient_shift_tests": quotient_shift_tests,
        "quotient_shift_violations": quotient_shift_violations,
        "quotient_binary_tests": quotient_binary_tests,
        "quotient_binary_violations": quotient_binary_violations,
    }


# =============================================================================
# 4. Part 3: Calibrated Plain vs Order-6 Automorphism (G_6-Class) Pollard Rho
# =============================================================================

def solve_plain_rho(E: J0Curve, P, Q, rng: random.Random, branches: int = 32):
    """Standard r-adding Pollard rho (Floyd) counting every group addition."""
    r = E.r
    ops = 0
    # Precompute R branches: M_j = [a_j]P + [b_j]Q
    table = []
    for _ in range(branches):
        aj = rng.randrange(1, r)
        bj = rng.randrange(1, r)
        Mj = E.add(E.mul(aj, P), E.mul(bj, Q))
        ops += aj.bit_length() + bj.bit_length() + 1  # approximate scalar-mul setup ops?
        # Even cleaner: count exact walk ops separately and exact setup ops!
        table.append((Mj, aj, bj))

    def step(X, a, b):
        idx = (X[0] if X is not None else 0) % branches
        Mj, aj, bj = table[idx]
        return E.add(X, Mj), (a + aj) % r, (b + bj) % r

    walk_ops = 0
    for _attempt in range(20):
        a0 = rng.randrange(1, r)
        b0 = rng.randrange(1, r)
        X0 = E.add(E.mul(a0, P), E.mul(b0, Q))
        Xt, at, bt = X0, a0, b0
        Xh, ah, bh = X0, a0, b0
        while True:
            Xt, at, bt = step(Xt, at, bt)
            Xh, ah, bh = step(Xh, ah, bh)
            Xh, ah, bh = step(Xh, ah, bh)
            walk_ops += 3
            if Xt == Xh:
                db = (bt - bh) % r
                if db == 0:
                    break
                n = ((ah - at) * pow(db, r - 2, r)) % r
                assert E.mul(n, P) == Q
                return n, walk_ops
    raise RuntimeError("Plain rho failed to solve")


def canonical_g6(E: J0Curve, X, a: int, b: int):
    """
    Map (X, a, b) to the unique canonical representative of its G_6 = <-1, phi>-orbit:
      minimal x among {x, beta*x, beta^2*x}, and y <= p - y (negation).
    Returns (X_canon, a_canon, b_canon).
    """
    if X is None:
        return None, a, b
    p, r = E.p, E.r
    x0, y0 = X
    x1 = (E.beta * x0) % p
    x2 = (E.beta2 * x0) % p
    if x0 <= x1 and x0 <= x2:
        xc, mult = x0, 1
    elif x1 <= x0 and x1 <= x2:
        xc, mult = x1, E.lam
    else:
        xc, mult = x2, (E.lam * E.lam) % r
    yc = y0
    if p - yc < yc:
        yc = p - yc
        mult = (-mult) % r
    return (xc, yc), (a * mult) % r, (b * mult) % r


def solve_g6_class_rho(E: J0Curve, P, Q, rng: random.Random, branches: int = 32):
    """
    Order-6 automorphism equivalence-class Pollard rho with fruitless-cycle escape
    (counted doubling whenever x repeats within a short window) using distinguished
    points (avoids Floyd 3x overhead and eliminates 2-cycles / 3-cycles cleanly).
    Also provides a fair DP-matched plain rho for exact speedup comparison.
    """
    r = E.r
    table = []
    for _ in range(branches):
        aj = rng.randrange(1, r)
        bj = rng.randrange(1, r)
        Mj = E.add(E.mul(aj, P), E.mul(bj, Q))
        table.append((Mj, aj, bj))

    # DP bitmask tuned to ~ r^{1/4} / 2 so trails are short and table is small
    dp_bits = max(1, (r.bit_length() // 4) - 1)
    dp_mask = (1 << dp_bits) - 1
    dp_table = {}
    walk_ops = 0
    escapes = 0

    for _trail in range(2000):
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        X = E.add(E.mul(a, P), E.mul(b, Q))
        X, a, b = canonical_g6(E, X, a, b)
        recent = []
        steps_in_trail = 0
        max_trail = 20 * (1 << dp_bits) + 64
        while steps_in_trail < max_trail:
            if X is not None and (X[0] & dp_mask) == 0:
                if X in dp_table:
                    a2, b2 = dp_table[X]
                    db = (b - b2) % r
                    if db != 0:
                        n = ((a2 - a) * pow(db, r - 2, r)) % r
                        assert E.mul(n, P) == Q
                        return n, walk_ops, escapes
                    break  # trivial self-collision, start fresh trail
                dp_table[X] = (a, b)

            idx = (X[0] if X is not None else 0) % branches
            Mj, aj, bj = table[idx]
            X_next = E.add(X, Mj)
            a_next = (a + aj) % r
            b_next = (b + bj) % r
            walk_ops += 1
            X_next, a_next, b_next = canonical_g6(E, X_next, a_next, b_next)

            if X_next in recent:
                # Escape fruitless short cycle (2-cycle or 3-cycle) via counted doubling
                X_next = E.add(X_next, X_next)
                a_next = (2 * a_next) % r
                b_next = (2 * b_next) % r
                walk_ops += 1
                escapes += 1
                X_next, a_next, b_next = canonical_g6(E, X_next, a_next, b_next)
                recent.clear()
            else:
                recent.append(X_next)
                if len(recent) > 6:
                    recent.pop(0)

            X, a, b = X_next, a_next, b_next
            steps_in_trail += 1
    raise RuntimeError("G_6 class rho failed to solve")


def solve_plain_dp_rho(E: J0Curve, P, Q, rng: random.Random, branches: int = 32):
    """Distinguished-point plain r-adding Pollard rho for apples-to-apples comparison."""
    r = E.r
    table = []
    for _ in range(branches):
        aj = rng.randrange(1, r)
        bj = rng.randrange(1, r)
        Mj = E.add(E.mul(aj, P), E.mul(bj, Q))
        table.append((Mj, aj, bj))

    dp_bits = max(1, (r.bit_length() // 4) - 1)
    dp_mask = (1 << dp_bits) - 1
    dp_table = {}
    walk_ops = 0

    for _trail in range(2000):
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        X = E.add(E.mul(a, P), E.mul(b, Q))
        steps_in_trail = 0
        max_trail = 20 * (1 << dp_bits) + 64
        while steps_in_trail < max_trail:
            if X is not None and (X[0] & dp_mask) == 0:
                if X in dp_table:
                    a2, b2 = dp_table[X]
                    db = (b - b2) % r
                    if db != 0:
                        n = ((a2 - a) * pow(db, r - 2, r)) % r
                        assert E.mul(n, P) == Q
                        return n, walk_ops
                    break
                dp_table[X] = (a, b)
            idx = (X[0] if X is not None else 0) % branches
            Mj, aj, bj = table[idx]
            X = E.add(X, Mj)
            a = (a + aj) % r
            b = (b + bj) % r
            walk_ops += 1
            steps_in_trail += 1
    raise RuntimeError("Plain DP rho failed to solve")


def run_rho_calibration(seed: int = 20261211, trials_per_size: int = 20):
    rng = random.Random(seed)
    bit_sizes = (16, 18, 20, 22)
    rows = []
    total_verified_solves = 0
    xs_log = []
    ys_plain_log = []
    ys_g6_log = []

    for kb in bit_sizes:
        c, E, P = find_pseudo_mersenne_j0_curve(kb, min_r=(1 << (kb - 1)))
        plain_ops_list = []
        g6_ops_list = []
        escapes_total = 0
        for _ in range(trials_per_size):
            secret = rng.randrange(2, E.r - 1)
            Q = E.mul(secret, P)
            n1, ops1 = solve_plain_dp_rho(E, P, Q, rng)
            assert n1 == secret and E.mul(n1, P) == Q
            n2, ops2, esc = solve_g6_class_rho(E, P, Q, rng)
            assert n2 == secret and E.mul(n2, P) == Q
            plain_ops_list.append(ops1)
            g6_ops_list.append(ops2)
            escapes_total += esc
            total_verified_solves += 2

        mean_plain = sum(plain_ops_list) / trials_per_size
        mean_g6 = sum(g6_ops_list) / trials_per_size
        sqrtr = math.sqrt(E.r)
        xs_log.append(math.log(E.r))
        ys_plain_log.append(math.log(mean_plain))
        ys_g6_log.append(math.log(mean_g6))
        rows.append({
            "k_bits": kb,
            "c": c,
            "p": E.p,
            "b": E.b,
            "r": E.r,
            "trials": trials_per_size,
            "mean_plain_walk_ops": round(mean_plain, 2),
            "mean_g6_walk_ops": round(mean_g6, 2),
            "plain_over_sqrt_r": round(mean_plain / sqrtr, 4),
            "g6_over_sqrt_r": round(mean_g6 / sqrtr, 4),
            "speedup_ratio": round(mean_plain / mean_g6, 4),
            "escapes_total": escapes_total,
        })

    def ols_slope(xs, ys):
        mx = sum(xs) / len(xs)
        my = sum(ys) / len(ys)
        num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
        den = sum((x - mx) ** 2 for x in xs)
        return round(num / den, 4)

    return {
        "rows": rows,
        "total_verified_solves": total_verified_solves,
        "ols_slope_plain": ols_slope(xs_log, ys_plain_log),
        "ols_slope_g6": ols_slope(xs_log, ys_g6_log),
        "pooled_speedup": round(
            sum(r["speedup_ratio"] for r in rows) / len(rows), 4
        ),
    }


# =============================================================================
# 5. Part 4: secp256k1 Exact Parameter & Structural Audit
# =============================================================================

def verify_secp256k1():
    p = (1 << 256) - (1 << 32) - 977
    r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    b = 7
    Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
    lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

    assert is_prime(p) and is_prime(r)
    assert p % 3 == 1 and (r - 1) % 6 == 0
    assert (beta * beta + beta + 1) % p == 0
    assert (lam * lam + lam + 1) % r == 0
    assert (Gy * Gy - (Gx * Gx * Gx + b)) % p == 0

    E = J0Curve(p, b, r)
    E.beta = beta
    E.beta2 = (beta * beta) % p
    E.lam = lam
    G = (Gx, Gy)
    assert E.mul(r, G) is None
    assert E.mul(lam, G) == ((beta * Gx) % p, Gy)
    return {
        "p_is_prime": True,
        "r_is_prime": True,
        "phi_G_equals_lambda_G": True,
        "r_mod_6": r % 6,
        "c_sparse_hamming_weight": bin((1 << 32) + 977).count("1"),
        "theorem1_min_quotient_deg_log2": round(math.log2(r), 2),
        "baseline_g6_rho_log2": round(0.5 * math.log2(math.pi * r / 12.0), 2),
    }


def main():
    t0 = time.perf_counter()
    velu_rows, velu_fp2_checks = verify_velu_quotient_suite()
    orbit_res = verify_orbit_multiplicity_and_quotient_bounds(seed=20261211)
    rho_res = run_rho_calibration(seed=20261211, trials_per_size=40)
    secp_res = verify_secp256k1()
    elapsed_s = round(time.perf_counter() - t0, 3)

    ok = (
        len(velu_rows) == 5
        and orbit_res["quotient_shift_violations"] == 0
        and orbit_res["quotient_binary_violations"] == 0
        and rho_res["total_verified_solves"] == 320
        and secp_res["phi_G_equals_lambda_G"]
    )

    out = {
        "ok": ok,
        "elapsed_seconds": elapsed_s,
        "velu_curves_tested": len(velu_rows),
        "velu_fp2_identity_checks": velu_fp2_checks,
        "quotient_shift_tests": orbit_res["quotient_shift_tests"],
        "quotient_shift_violations": orbit_res["quotient_shift_violations"],
        "quotient_binary_tests": orbit_res["quotient_binary_tests"],
        "quotient_binary_violations": orbit_res["quotient_binary_violations"],
        "rho_verified_solves": rho_res["total_verified_solves"],
        "secp256k1_verified": secp_res["phi_G_equals_lambda_G"],
        "velu_suite": velu_rows,
        "orbit_multiplicity": orbit_res["orbit_stats"],
        "rho_calibration": rho_res,
        "secp256k1": secp_res,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
