#!/usr/bin/env python3
r"""Falsifiable verifier for T-8448:
Bilinear elliptic-net kernel rank on Type-I prime-order j = 0 CM curves
across deterministic 10-to-20-bit families (pure Python stdlib, seed=20261225).

Protocol:
  1. For each k in {10, 12, 14, 16, 18, 20}, select the first 2 distinct primes
     p > 2^k with p == 1 (mod 3) having a prime factor ell >= 5 dividing p - 1
     (taking the smallest such ell >= 5) that admit a curve y^2 = x^3 + b with
     b in {1, ..., 100}, prime order r = #E(F_p), and gcd(r, p - 1) = 1
     (picking the smallest such b).
  2. Pick generator P with smallest x >= 1 and 1 <= y <= (p - 1) // 2; verify
     unreduced [r]P = O, [r - 1]P = -P, beta^3 = 1 (mod p), phi(P) = [lam]P,
     and 10 seeded random [m]P = Q checks (with division-polynomial x-check).
  3. Construct the unique r-periodic odd elliptic net a_z = cbar^(z^2) * psi_z(P)
     mod p satisfying a_{r-1} = -a_1 and a_{r+1} = a_1, and verify full
     r-periodicity plus the CM equivariance law a_{lam*z mod r} == beta * a_z.
  4. Using the smallest primitive root g of F_p*, compute alpha(u) = log_g(u)
     mod ell in O(sqrt(ell)) via BSGS on the order-ell subgroup u^((p-1)/ell).
  5. Evaluate exact F_ell rank of the 10x10 matrix
     M_{hk} = alpha(a_{b_h*b_k}) - alpha(a_{b_h}) - alpha(a_{b_k}) mod ell
     on (i) prime basis B0 = first 10 primes not dividing r,
     (ii) CM-coupled basis B_CM = {b_1..b_5, lam*b_1 mod r .. lam*b_5 mod r},
     and (iii) planted quadratic-norm control f(z) = g^(z^2) mod p.
"""

import json
import math
import random
import sys
import time

SEED = 20261225
BIT_LENGTHS = (10, 12, 14, 16, 18, 20)
CURVES_PER_BIT = 2
BASIS_SIZE = 10
RANDOM_MP_CHECKS = 10


def is_prime(n: int) -> bool:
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


def smallest_prime_factor_ge5(n: int):
    d = 2
    while d * d <= n:
        if n % d == 0:
            if d >= 5:
                return d
            while n % d == 0:
                n //= d
        d += 1
    return n if n >= 5 else None


def distinct_prime_factors(n: int):
    fs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        fs.append(n)
    return fs


def smallest_primitive_root(p: int) -> int:
    fs = distinct_prime_factors(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fs):
            return g
    raise ValueError(f"No primitive root mod {p}")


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


def cornacchia_j0_orders(p: int):
    """For prime p == 1 (mod 3), compute the 6 sextic-twist orders of y^2 = x^3 + b
    via exact Cornacchia x^2 + 3*y^2 = p, and return (orders, canonical_beta)."""
    # Canonical cube root of unity beta != 1: smallest primitive root^((p-1)//3)
    g = smallest_primitive_root(p)
    beta = pow(g, (p - 1) // 3, p)
    assert beta != 1 and pow(beta, 3, p) == 1
    r0 = (2 * beta + 1) % p
    if r0 > p // 2:
        r0 = p - r0
    assert (r0 * r0 + 3) % p == 0
    r1, r2 = p, r0
    lim = math.isqrt(p)
    while r2 > lim:
        r1, r2 = r2, r1 % r2
    rem = p - r2 * r2
    assert rem % 3 == 0
    y = math.isqrt(rem // 3)
    assert r2 * r2 + 3 * y * y == p
    traces = (
        2 * r2,
        -2 * r2,
        r2 + 3 * y,
        -(r2 + 3 * y),
        r2 - 3 * y,
        -(r2 - 3 * y),
    )
    return [p + 1 - t for t in traces], beta, g


# ---------------------------------------------------------------------------
# Short-Weierstrass y^2 = x^3 + b arithmetic (unreduced scalar mul)
# ---------------------------------------------------------------------------
def ec_on_curve(pt, b: int, p: int) -> bool:
    if pt is None:
        return True
    x, y = pt
    return 0 <= x < p and 0 <= y < p and (y * y - (x * x * x + b)) % p == 0


def ec_neg(pt, p: int):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def ec_add(p1, p2, p: int):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, p: int):
    """Exact binary double-and-add WITHOUT reducing k modulo r."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(pt, p), p)
    acc = None
    addend = pt
    n = k
    while n > 0:
        if n & 1:
            acc = ec_add(acc, addend, p)
        addend = ec_add(addend, addend, p)
        n >>= 1
    return acc


def find_generator(p: int, b: int):
    """Smallest x >= 1 with 1 <= y <= (p - 1) // 2 on y^2 = x^3 + b."""
    half = (p - 1) // 2
    for x in range(1, p):
        y = tonelli_shanks((x * x * x + b) % p, p)
        if y is not None and y != 0:
            if y > half:
                y = p - y
            return (x, y)
    return None


def exact_order_from_candidates(p: int, b: int, cand_orders):
    pt = find_generator(p, b)
    if pt is None:
        return None, None
    hits = [n for n in cand_orders if ec_mul_unreduced(n, pt, p) is None]
    if len(hits) == 1:
        return hits[0], pt
    for x in range(pt[0] + 1, p):
        y = tonelli_shanks((x * x * x + b) % p, p)
        if y is not None and y != 0:
            q = (x, y)
            hits = [n for n in hits if ec_mul_unreduced(n, q, p) is None]
            if len(hits) == 1:
                return hits[0], pt
    return None, None


def find_cm_eigenvalue(p: int, r: int, beta: int, pt):
    """Find exact lambda in [2, r - 1] with phi(P) = (beta*x, y) = [lambda]P."""
    phi_p = ((beta * pt[0]) % p, pt[1])
    assert (r - 1) % 3 == 0
    for g_r in range(2, r):
        lam = pow(g_r, (r - 1) // 3, r)
        if lam != 1:
            if ec_mul_unreduced(lam, pt, p) == phi_p:
                return lam
            lam2 = (lam * lam) % r
            if ec_mul_unreduced(lam2, pt, p) == phi_p:
                return lam2
    raise ValueError("No CM eigenvalue found")


# ---------------------------------------------------------------------------
# Elliptic division polynomials psi_n(P) mod p in O(log n) via memoized recurrence
# ---------------------------------------------------------------------------
class DivisionPolyEval:
    def __init__(self, x: int, y: int, b: int, p: int):
        self.p = p
        self.inv2y = pow((2 * y) % p, -1, p)
        x2 = (x * x) % p
        x3 = (x2 * x) % p
        x4 = (x2 * x2) % p
        x6 = (x3 * x3) % p
        self.memo = {
            0: 0,
            1: 1,
            2: (2 * y) % p,
            3: (3 * x4 + 12 * b * x) % p,
            4: (4 * y * (x6 + 20 * b * x3 - 8 * b * b)) % p,
        }

    def eval(self, k: int) -> int:
        if k < 0:
            return (-self.eval(-k)) % self.p
        if k in self.memo:
            return self.memo[k]
        p = self.p
        if k & 1:
            m = k // 2
            v = (
                self.eval(m + 2) * pow(self.eval(m), 3, p)
                - self.eval(m - 1) * pow(self.eval(m + 1), 3, p)
            ) % p
        else:
            m = k // 2
            v = (
                self.eval(m)
                * (
                    self.eval(m + 2) * pow(self.eval(m - 1), 2, p)
                    - self.eval(m - 2) * pow(self.eval(m + 1), 2, p)
                )
                % p
                * self.inv2y
            ) % p
        self.memo[k] = v
        return v


def egcd(a: int, b: int):
    if b == 0:
        return a, 1, 0
    g, s, t = egcd(b, a % b)
    return g, t, s - (a // b) * t


def compute_periodic_gauge(r: int, p: int, psi_ev: DivisionPolyEval) -> int:
    """Compute unique cbar in F_p* such that a_z = cbar^(z^2) * psi_z(P) mod p
    satisfies a_{r-1} = -a_1 and a_{r+1} = a_1 (since r is odd and gcd(r, p-1)=1,
    gcd(r-2, r+2) = 1 gives cbar^r explicitly in O(log p) time)."""
    prm1 = psi_ev.eval(r - 1)
    prp1 = psi_ev.eval(r + 1)
    u1 = (-pow(prm1, -1, p)) % p
    u2 = pow(prp1, -1, p)
    g_e, s, t = egcd(r - 2, r + 2)
    assert g_e == 1
    u = (pow(u1, s % (p - 1), p) * pow(u2, t % (p - 1), p)) % p
    inv_r = pow(r, -1, p - 1)
    return pow(u, inv_r, p)


# ---------------------------------------------------------------------------
# O(sqrt(ell)) subgroup-projection BSGS for alpha(u) = log_g(u) mod ell
# ---------------------------------------------------------------------------
class EllLogSolver:
    def __init__(self, p: int, ell: int, g: int):
        self.p = p
        self.ell = ell
        self.cofac = (p - 1) // ell
        self.ge = pow(g, self.cofac, p)
        assert self.ge != 1 and pow(self.ge, ell, p) == 1
        self.m = math.isqrt(ell) + 1
        self.baby = {}
        cur = 1
        for j in range(self.m):
            self.baby[cur] = j
            cur = (cur * self.ge) % p
        self.giant_inv = pow(pow(self.ge, self.m, p), -1, p)

    def dlog(self, u: int) -> int:
        ue = pow(u % self.p, self.cofac, self.p)
        cur = ue
        for i in range(self.m + 1):
            if cur in self.baby:
                ans = (i * self.m + self.baby[cur]) % self.ell
                assert pow(self.ge, ans, self.p) == ue
                return ans
            cur = (cur * self.giant_inv) % self.p
        raise ValueError("BSGS failed in order-ell subgroup")


def rank_mod_ell(matrix, ell: int) -> int:
    a = [[v % ell for v in row] for row in matrix]
    n = len(a)
    rk = 0
    for col in range(n):
        piv = None
        for row in range(rk, n):
            if a[row][col] != 0:
                piv = row
                break
        if piv is None:
            continue
        a[rk], a[piv] = a[piv], a[rk]
        inv = pow(a[rk][col], -1, ell)
        a[rk] = [(v * inv) % ell for v in a[rk]]
        for row in range(n):
            if row != rk and a[row][col] != 0:
                fac = a[row][col]
                a[row] = [(a[row][j] - fac * a[rk][j]) % ell for j in range(n)]
        rk += 1
    return rk


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Deterministically select 12 Type-I prime-order j = 0 CM curves
    curves = []
    for k in BIT_LENGTHS:
        found = 0
        p = (1 << k) + 1
        while found < CURVES_PER_BIT:
            if is_prime(p) and (p % 3 == 1):
                ell = smallest_prime_factor_ge5(p - 1)
                if ell is not None:
                    cand_orders, beta, g = cornacchia_j0_orders(p)
                    if any(is_prime(n) and math.gcd(n, p - 1) == 1 for n in cand_orders):
                        for b in range(1, 101):
                            r, pt = exact_order_from_candidates(p, b, cand_orders)
                            if r is not None and is_prime(r) and math.gcd(r, p - 1) == 1:
                                curves.append((k, p, b, r, ell, beta, g, pt))
                                found += 1
                                break
            p += 2

    assert len(curves) == len(BIT_LENGTHS) * CURVES_PER_BIT

    prime_ranks = []
    cm_ranks = []
    ctrl_prime_ranks = []
    ctrl_cm_ranks = []
    cm_equivariance_curves_ok = 0
    cm_block_identity_curves_ok = 0
    total_random_mp_checked = 0
    total_random_mp_passed = 0

    out = {
        "seed": SEED,
        "curve_count": len(curves),
        "basis_size": BASIS_SIZE,
    }

    print(
        f"{'idx':>3} {'k':>2} {'p':>8} {'b':>3} {'r':>8} {'ell':>6} "
        f"{'P':>18} {'rk_p':>5} {'rk_cm':>5} {'ctrl':>5} {'cm_eq':>5}"
    )

    for idx, (k, p, b, r, ell, beta, g, pt) in enumerate(curves):
        # Certify curve, unreduced [r]P = O, [r - 1]P = -P, CM endomorphism
        if not (
            is_prime(p)
            and is_prime(r)
            and is_prime(ell)
            and (p % 3 == 1)
            and ((p - 1) % ell == 0)
            and ell >= 5
            and math.gcd(r, p - 1) == 1
            and ec_on_curve(pt, b, p)
            and ec_mul_unreduced(r, pt, p) is None
            and ec_mul_unreduced(r - 1, pt, p) == ec_neg(pt, p)
            and pow(beta, 3, p) == 1
            and beta != 1
        ):
            violations += 1

        lam = find_cm_eigenvalue(p, r, beta, pt)
        phi_p = ((beta * pt[0]) % p, pt[1])
        if not (
            (lam * lam + lam + 1) % r == 0
            and ec_mul_unreduced(lam, pt, p) == phi_p
        ):
            violations += 1

        # Build r-periodic odd elliptic net a_z = cbar^(z^2) * psi_z(P) mod p
        psi_ev = DivisionPolyEval(pt[0], pt[1], b, p)
        if psi_ev.eval(r) != 0:
            violations += 1
        cbar = compute_periodic_gauge(r, p, psi_ev)

        def a_unreduced(z: int) -> int:
            return (pow(cbar, (z * z) % (p - 1), p) * psi_ev.eval(z)) % p

        def a_net(z: int) -> int:
            zr = z % r
            if zr == 0:
                return 0
            return (pow(cbar, (zr * zr) % (p - 1), p) * psi_ev.eval(zr)) % p

        a1 = a_net(1)
        if not (
            a1 == cbar % p
            and a_unreduced(r - 1) == (-a1) % p
            and a_unreduced(r + 1) == a1
            and all(a_unreduced(r + z) == a_net(z) for z in range(1, 11))
            and all(a_unreduced(r - z) == (-a_net(z)) % p for z in range(1, 11))
        ):
            violations += 1

        # Verify exact CM equivariance law: a_{lam*z mod r} == beta * a_z (mod p)
        cm_eq_ok = all(
            a_net((lam * z) % r) == (beta * a_net(z)) % p
            for z in range(1, 21)
        )
        if cm_eq_ok:
            cm_equivariance_curves_ok += 1
        else:
            violations += 1

        # Random [m]P = Q checks (seed 20261225) + division-polynomial x-coordinate check
        for _ in range(RANDOM_MP_CHECKS):
            m_val = rng.randrange(2, r - 1)
            q_pt = ec_mul_unreduced(m_val, pt, p)
            neg_q = ec_mul_unreduced(r - m_val, pt, p)
            # Also verify x([m]P) = x_P - psi_{m-1}*psi_{m+1}/psi_m^2 (mod p)
            pm = psi_ev.eval(m_val)
            x_from_psi = (
                pt[0] - psi_ev.eval(m_val - 1) * psi_ev.eval(m_val + 1) % p * pow((pm * pm) % p, -1, p)
            ) % p
            total_random_mp_checked += 1
            if (
                q_pt is not None
                and ec_on_curve(q_pt, b, p)
                and neg_q == ec_neg(q_pt, p)
                and ec_add(q_pt, neg_q, p) is None
                and q_pt[0] == x_from_psi
            ):
                total_random_mp_passed += 1
            else:
                violations += 1

        # O(sqrt(ell)) subgroup BSGS discrete log mod ell
        log_solver = EllLogSolver(p, ell, g)

        # Prime basis B0 = first 10 primes not dividing r
        b0 = []
        cand_q = 2
        while len(b0) < BASIS_SIZE:
            if is_prime(cand_q) and (r % cand_q != 0):
                b0.append(cand_q)
            cand_q += 1

        # CM-coupled basis B_CM = {b_1..b_5, lam*b_1 mod r .. lam*b_5 mod r}
        b_cm = b0[:5] + [(lam * q) % r for q in b0[:5]]

        def build_net_matrix(basis):
            al = [log_solver.dlog(a_net(z)) for z in basis]
            mat = []
            for h, bh in enumerate(basis):
                row = []
                for kk, bk in enumerate(basis):
                    entry = (log_solver.dlog(a_net((bh * bk) % r)) - al[h] - al[kk]) % ell
                    row.append(entry)
                mat.append(row)
            return mat

        def build_ctrl_matrix(basis):
            # Planted quadratic-norm control f(z) = g^(z^2) mod p (exact algebraic rank <= 2)
            al = [log_solver.dlog(pow(g, (z * z) % (p - 1), p)) for z in basis]
            mat = []
            for h, bh in enumerate(basis):
                row = []
                for kk, bk in enumerate(basis):
                    prod_sq = ((bh * bk) ** 2) % (p - 1)
                    entry = (log_solver.dlog(pow(g, prod_sq, p)) - al[h] - al[kk]) % ell
                    row.append(entry)
                mat.append(row)
            return mat

        m_prime = build_net_matrix(b0)
        m_cm = build_net_matrix(b_cm)
        m_ctrl_p = build_ctrl_matrix(b0)
        m_ctrl_cm = build_ctrl_matrix(b_cm)

        # Verify exact 2x2 identical block collapse M_CM = [[M5, M5], [M5, M5]] mod ell
        block_ok = True
        for h in range(5):
            for kk in range(5):
                v0 = m_cm[h][kk]
                if not (
                    m_cm[h][kk + 5] == v0
                    and m_cm[h + 5][kk] == v0
                    and m_cm[h + 5][kk + 5] == v0
                ):
                    block_ok = False
        if block_ok:
            cm_block_identity_curves_ok += 1
        else:
            violations += 1

        rk_p = rank_mod_ell(m_prime, ell)
        rk_cm = rank_mod_ell(m_cm, ell)
        rk_cp = rank_mod_ell(m_ctrl_p, ell)
        rk_ccm = rank_mod_ell(m_ctrl_cm, ell)

        if rk_cp > 2 or rk_ccm > 2:
            violations += 1

        prime_ranks.append(rk_p)
        cm_ranks.append(rk_cm)
        ctrl_prime_ranks.append(rk_cp)
        ctrl_cm_ranks.append(rk_ccm)

        tag = f"c{idx:02d}"
        out[f"{tag}_k"] = k
        out[f"{tag}_p"] = p
        out[f"{tag}_b"] = b
        out[f"{tag}_r"] = r
        out[f"{tag}_ell"] = ell
        out[f"{tag}_rk_prime"] = rk_p
        out[f"{tag}_rk_cm"] = rk_cm
        out[f"{tag}_rk_ctrl_prime"] = rk_cp
        out[f"{tag}_rk_ctrl_cm"] = rk_ccm

        print(
            f"{idx:3d} {k:2d} {p:8d} {b:3d} {r:8d} {ell:6d} "
            f"{str(pt):>18} {rk_p:2d}/10 {rk_cm:2d}/10 {rk_cp:2d}/{rk_ccm:<2d} {str(cm_eq_ok):>5}"
        )

    n_c = len(curves)
    prime_mean_ratio = round(sum(prime_ranks) / (n_c * BASIS_SIZE), 6)
    prime_min_ratio = round(min(prime_ranks) / BASIS_SIZE, 6)
    prime_ge9_count = sum(1 for rk in prime_ranks if rk >= 9)
    prime_ge9_frac = round(prime_ge9_count / n_c, 6)

    cm_mean_ratio = round(sum(cm_ranks) / (n_c * BASIS_SIZE), 6)
    cm_min_ratio = round(min(cm_ranks) / BASIS_SIZE, 6)
    cm_max_ratio = round(max(cm_ranks) / BASIS_SIZE, 6)
    cm_ge9_count = sum(1 for rk in cm_ranks if rk >= 9)
    cm_ge9_frac = round(cm_ge9_count / n_c, 6)

    ctrl_max_rank = max(max(ctrl_prime_ranks), max(ctrl_cm_ranks))
    ctrl_le2_all_ok = (ctrl_max_rank <= 2)

    prime_meets_threshold = (prime_mean_ratio >= 0.90) and (prime_ge9_frac >= 0.90)
    cm_meets_threshold = (cm_mean_ratio >= 0.90) and (cm_ge9_frac >= 0.90)
    hypothesis_supported = bool(prime_meets_threshold and cm_meets_threshold and ctrl_le2_all_ok)

    out.update({
        "prime_mean_rank_ratio": prime_mean_ratio,
        "prime_min_rank_ratio": prime_min_ratio,
        "prime_ge9_count": prime_ge9_count,
        "prime_ge9_frac": prime_ge9_frac,
        "prime_meets_threshold": prime_meets_threshold,
        "cm_mean_rank_ratio": cm_mean_ratio,
        "cm_min_rank_ratio": cm_min_ratio,
        "cm_max_rank_ratio": cm_max_ratio,
        "cm_ge9_count": cm_ge9_count,
        "cm_ge9_frac": cm_ge9_frac,
        "cm_meets_threshold": cm_meets_threshold,
        "ctrl_max_rank": ctrl_max_rank,
        "ctrl_le2_all_ok": ctrl_le2_all_ok,
        "cm_equivariance_curves_ok": cm_equivariance_curves_ok,
        "cm_block_identity_curves_ok": cm_block_identity_curves_ok,
        "random_mp_checked": total_random_mp_checked,
        "random_mp_passed": total_random_mp_passed,
        "hypothesis_supported": hypothesis_supported,
        "violations": violations,
    })

    elapsed = time.perf_counter() - t0
    print(f"T-8448 verification completed in {elapsed:.3f}s (violations={violations})", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
