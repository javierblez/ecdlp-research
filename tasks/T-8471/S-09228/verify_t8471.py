#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8471:
Weil-zeta extension orders, Frobenius trace splitting E(F_{p^n}) = E(F_p) + ker(Tr),
and prime-field Weil-descent immunity vs. non-subfield curves over F_{p^n}.

Implements exact F_{p^2} = F_p[u]/(u^2 - eta) and F_{p^3} = F_p[w]/(w^3 - xi)
arithmetic, Frobenius endomorphism pi(x, y) = (x^p, y^p), and elliptic-curve
group laws over p in {1009, 2029}.

Certified ordinary prime-order curves E(F_p):
  - c1_1009: y^2 = x^3 + x + 14 mod 1009, N1 = 1013 (prime), t = -3
  - c2_1009: y^2 = x^3 + x + 56 mod 1009, N1 = 1049 (prime), t = -39
  - c3_2029: y^2 = x^3 + x + 81 mod 2029, N1 = 1997 (prime), t = 33

For every curve and n in {1, 2, 3}:
  (a) Certifies exact Weil-zeta order N_n = p^n + 1 - (alpha^n + alpha_bar^n)
      and |ker(Tr_n)| = K_n = N_n / N_1 via explicit generator certification
      (cyclic ker(Tr_2) of order K_2; ker(Tr_3) = Z/2 x Z/(K_3/2) via
      order-(K_3/2) generator Q_3 + independent 2-torsion T_2) + Hasse bound.
  (b) Exhaustively verifies Tr_n(R) = [n]R and E(F_p) cap ker(Tr_n) = {O}
      across all N_1 points of E(F_p).
  (c) Verifies exact direct-sum splitting P = P_rat + P_ker
      (P_rat = [n^-1 mod N_1]Tr_n(P) in E(F_p), P_ker in ker(Tr_n)),
      unreduced [N_n]P = O, unreduced [K_n]P_ker = O, and Frobenius
      characteristic equation pi^2(P) - [t]pi(P) + [p]P = O on 250 seeded
      random points per (curve, n) (1,500 extension-field points total).
  (d) Contrasts with non-subfield curves E'/F_{p^n} (j(E') not in F_p),
      confirming pi(P) leaves E' so no F_p-trace collapse exists.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json
import math
import random

CURVES = (
    ("c1_1009", 1009, 1, 14, 1013, -3),
    ("c2_1009", 1009, 1, 56, 1049, -39),
    ("c3_2029", 2029, 1, 81, 1997, 33),
)
RAND_SAMPLES_PER_CELL = 250
NONSUBFIELD_SAMPLES = 20
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def is_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factor_int(n):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def find_qnr(p):
    for c in range(2, p):
        if pow(c, (p - 1) // 2, p) == p - 1:
            return c
    raise ValueError("No QNR")


def find_cnr(p):
    assert (p - 1) % 3 == 0
    for c in range(2, p):
        if pow(c, (p - 1) // 3, p) != 1:
            return c
    raise ValueError("No CNR")


# ---------- F_{p^2} = F_p[u] / (u^2 - eta) ----------
class Fp2:
    def __init__(self, p, eta):
        self.p = p
        self.eta = eta
        self.zero = (0, 0)
        self.one = (1, 0)
        self.order = p * p
        assert pow(eta, (p - 1) // 2, p) == p - 1

    def from_fp(self, c):
        return (c % self.p, 0)

    def is_fp(self, a):
        return a[1] == 0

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
            (a[0] * b[0] + self.eta * a[1] * b[1]) % p,
            (a[0] * b[1] + a[1] * b[0]) % p,
        )

    def sq(self, a):
        return self.mul(a, a)

    def inv(self, a):
        p = self.p
        norm = (a[0] * a[0] - self.eta * a[1] * a[1]) % p
        inv_n = pow(norm, -1, p)
        return ((a[0] * inv_n) % p, (-a[1] * inv_n) % p)

    def pow(self, a, e):
        res = self.one
        base = a
        n = e
        while n > 0:
            if n & 1:
                res = self.mul(res, base)
            base = self.sq(base)
            n >>= 1
        return res

    def frob(self, a):
        return (a[0], (-a[1]) % self.p)

    def sqrt(self, a):
        if a == self.zero:
            return self.zero
        q = self.order
        if self.pow(a, (q - 1) // 2) != self.one:
            return None
        # Tonelli-Shanks over F_{p^2}
        s = 0
        m_odd = q - 1
        while m_odd % 2 == 0:
            m_odd //= 2
            s += 1
        # Deterministic non-square in F_{p^2}
        z = (1, 1)
        k = 1
        while self.pow(z, (q - 1) // 2) == self.one:
            k += 1
            z = (k % self.p, 1)
        m = s
        c = self.pow(z, m_odd)
        t = self.pow(a, m_odd)
        r = self.pow(a, (m_odd + 1) // 2)
        while t != self.one:
            i = 1
            tt = self.sq(t)
            while tt != self.one:
                tt = self.sq(tt)
                i += 1
            b = self.pow(c, 1 << (m - i - 1))
            b2 = self.sq(b)
            m, c, t, r = i, b2, self.mul(t, b2), self.mul(r, b)
        return r


# ---------- F_{p^3} = F_p[w] / (w^3 - xi) ----------
class Fp3:
    def __init__(self, p, xi):
        self.p = p
        self.xi = xi
        self.zero = (0, 0, 0)
        self.one = (1, 0, 0)
        self.order = p * p * p
        w1 = pow(xi, (p - 1) // 3, p)
        assert w1 != 1 and pow(w1, 3, p) == 1
        self.w1 = w1
        self.w2 = (w1 * w1) % p
        # Cache a non-square z in F_{p^3} for Tonelli-Shanks
        q = self.order
        z = (0, 1, 0)
        k = 0
        while self.pow(z, (q - 1) // 2) == self.one:
            k += 1
            z = (k % p, 1, (k * k) % p)
        self._ts_z = z
        s = 0
        m_odd = q - 1
        while m_odd % 2 == 0:
            m_odd //= 2
            s += 1
        self._ts_s = s
        self._ts_m = m_odd
        self._ts_c0 = self.pow(z, m_odd)

    def from_fp(self, c):
        return (c % self.p, 0, 0)

    def is_fp(self, a):
        return a[1] == 0 and a[2] == 0

    def add(self, a, b):
        p = self.p
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p, (a[2] + b[2]) % p)

    def sub(self, a, b):
        p = self.p
        return ((a[0] - b[0]) % p, (a[1] - b[1]) % p, (a[2] - b[2]) % p)

    def neg(self, a):
        p = self.p
        return ((-a[0]) % p, (-a[1]) % p, (-a[2]) % p)

    def mul(self, a, b):
        p = self.p
        xi = self.xi
        a0, a1, a2 = a
        b0, b1, b2 = b
        c0 = (a0 * b0 + xi * (a1 * b2 + a2 * b1)) % p
        c1 = (a0 * b1 + a1 * b0 + xi * a2 * b2) % p
        c2 = (a0 * b2 + a1 * b1 + a2 * b0) % p
        return (c0, c1, c2)

    def sq(self, a):
        return self.mul(a, a)

    def inv(self, a):
        p = self.p
        xi = self.xi
        a0, a1, a2 = a
        # Adj / Norm for w^3 = xi:
        # (a0 + a1 w + a2 w^2)(b0 + b1 w + b2 w^2) = N
        b0 = (a0 * a0 - xi * a1 * a2) % p
        b1 = (xi * a2 * a2 - a0 * a1) % p
        b2 = (a1 * a1 - a0 * a2) % p
        norm = (a0 * b0 + xi * (a1 * b2 + a2 * b1)) % p
        inv_n = pow(norm, -1, p)
        return ((b0 * inv_n) % p, (b1 * inv_n) % p, (b2 * inv_n) % p)

    def pow(self, a, e):
        res = self.one
        base = a
        n = e
        while n > 0:
            if n & 1:
                res = self.mul(res, base)
            base = self.sq(base)
            n >>= 1
        return res

    def frob(self, a):
        p = self.p
        return (a[0], (a[1] * self.w1) % p, (a[2] * self.w2) % p)

    def sqrt(self, a):
        if a == self.zero:
            return self.zero
        q = self.order
        if self.pow(a, (q - 1) // 2) != self.one:
            return None
        m = self._ts_s
        c = self._ts_c0
        t = self.pow(a, self._ts_m)
        r = self.pow(a, (self._ts_m + 1) // 2)
        while t != self.one:
            i = 1
            tt = self.sq(t)
            while tt != self.one:
                tt = self.sq(tt)
                i += 1
            b = self.pow(c, 1 << (m - i - 1))
            b2 = self.sq(b)
            m, c, t, r = i, b2, self.mul(t, b2), self.mul(r, b)
        return r


# ---------- Generic EC over field F ----------
def ec_on_curve(F, P, a_el, b_el):
    if P is None:
        return True
    x, y = P
    lhs = F.sq(y)
    rhs = F.add(F.add(F.mul(F.sq(x), x), F.mul(a_el, x)), b_el)
    return lhs == rhs


def ec_neg(F, P):
    if P is None:
        return None
    return (P[0], F.neg(P[1]))


def ec_add(F, P, Q, a_el):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if F.add(y1, y2) == F.zero:
            return None
        num = F.add(F.mul(F.from_fp(3), F.sq(x1)), a_el)
        den = F.add(y1, y1)
        lam = F.mul(num, F.inv(den))
    else:
        lam = F.mul(F.sub(y2, y1), F.inv(F.sub(x2, x1)))
    x3 = F.sub(F.sub(F.sq(lam), x1), x2)
    y3 = F.sub(F.mul(lam, F.sub(x1, x3)), y1)
    return (x3, y3)


def ec_mul_unreduced(F, k, P, a_el):
    """Unreduced binary scalar multiplication (handles negative k too)."""
    if k < 0:
        return ec_mul_unreduced(F, -k, ec_neg(F, P), a_el)
    acc = None
    base = P
    n = k
    while n > 0:
        if n & 1:
            acc = ec_add(F, acc, base, a_el)
        base = ec_add(F, base, base, a_el)
        n >>= 1
    return acc


def ec_frob(F, P):
    if P is None:
        return None
    return (F.frob(P[0]), F.frob(P[1]))


def ec_trace(F, P, n, a_el):
    acc = None
    cur = P
    for _ in range(n):
        acc = ec_add(F, acc, cur, a_el)
        cur = ec_frob(F, cur)
    return acc


def ec_is_fp_point(F, P):
    if P is None:
        return True
    return F.is_fp(P[0]) and F.is_fp(P[1])


def sample_random_point(F, a_el, b_el, deg, rng):
    p = F.p
    while True:
        if deg == 2:
            x = (rng.randrange(p), rng.randrange(p))
        else:
            x = (rng.randrange(p), rng.randrange(p), rng.randrange(p))
        rhs = F.add(F.add(F.mul(F.sq(x), x), F.mul(a_el, x)), b_el)
        y = F.sqrt(rhs)
        if y is not None:
            if rng.randrange(2) == 1:
                y = F.neg(y)
            return (x, y)


def has_exact_order(F, P, ord_val, prime_factors, a_el):
    if P is None:
        return False
    if ec_mul_unreduced(F, ord_val, P, a_el) is not None:
        return False
    for q in prime_factors:
        if ec_mul_unreduced(F, ord_val // q, P, a_el) is None:
            return False
    return True


def enumerate_fp_points(p, a, b):
    sq_roots = {0: (0,)}
    for y in range(1, (p - 1) // 2 + 1):
        sq_roots[(y * y) % p] = (y, p - y)
    pts = [None]
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        ys = sq_roots.get(rhs)
        if ys is not None:
            for y in ys:
                pts.append((x, y))
    return pts


def main():
    violations = 0
    out = {
        "task_id": "T-8471",
        "random_samples_per_curve_ext": RAND_SAMPLES_PER_CELL,
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }

    # Build extension fields once per prime
    fields = {}
    for p in (1009, 2029):
        assert is_prime(p)
        eta = find_qnr(p)
        xi = find_cnr(p)
        F2 = Fp2(p, eta)
        F3 = Fp3(p, xi)
        # Verify Frobenius formula matches direct p-th powering on sample elements
        e2 = (3, 5)
        e3 = (3, 5, 7)
        if F2.frob(e2) != F2.pow(e2, p) or F3.frob(e3) != F3.pow(e3, p):
            violations += 1
        fields[p] = (eta, xi, F2, F3)
        out[f"p{p}_fp2_eta"] = eta
        out[f"p{p}_fp3_xi"] = xi

    all_weil_certified_ok = True
    all_fp_trace_ok = True
    all_splitting_ok = True
    all_frob_charpoly_ok = True
    all_nonsubfield_contrast_ok = True
    total_fp_trace_checks = 0
    total_ext_splitting_checks = 0
    total_frob_charpoly_checks = 0
    total_nonsubfield_checks = 0

    for label, p, a, b, N1_expected, t_expected in CURVES:
        eta, xi, F2, F3 = fields[p]
        a2, b2 = F2.from_fp(a), F2.from_fp(b)
        a3, b3 = F3.from_fp(a), F3.from_fp(b)

        # (a) Exact n = 1 enumeration and certification
        fp_pts = enumerate_fp_points(p, a, b)
        N1 = len(fp_pts)
        t1 = p + 1 - N1
        c1_ok = (
            is_prime(N1)
            and N1 == N1_expected
            and t1 == t_expected
            and t1 != 0
            and math.gcd(2, N1) == 1
            and math.gcd(3, N1) == 1
        )
        # Exact quadratic twist order |E~(F_p)| = p + 1 + t1
        # Twist E~ : y^2 = x^3 + a*eta^2*x + b*eta^3
        a_tw = (a * eta * eta) % p
        b_tw = (b * pow(eta, 3, p)) % p
        twist_order = len(enumerate_fp_points(p, a_tw, b_tw))

        # Weil-zeta Newton recurrence: t_n = alpha^n + alpha_bar^n
        t2 = t1 * t1 - 2 * p
        t3 = t1 * t2 - p * t1
        N2 = p * p + 1 - t2
        N3 = p * p * p + 1 - t3
        K2 = N2 // N1
        K3 = N3 // N1
        if N2 % N1 != 0 or N3 % N1 != 0 or K2 != twist_order:
            all_weil_certified_ok = False
            violations += 1
        # Exact Hasse uniqueness: p^n + 1 + 2*p^(n/2) < 2*N_n
        hasse2_ok = (2 * N2 > p * p + 1) and ((2 * N2 - (p * p + 1)) ** 2 > 4 * p * p)
        hasse3_ok = (2 * N3 > p ** 3 + 1) and ((2 * N3 - (p ** 3 + 1)) ** 2 > 4 * (p ** 3))
        if not (c1_ok and hasse2_ok and hasse3_ok):
            all_weil_certified_ok = False
            violations += 1

        # Pick generator G1 on E(F_p) and verify unreduced [N1]G1 = O
        G1_fp = fp_pts[1]
        G1_2 = (F2.from_fp(G1_fp[0]), F2.from_fp(G1_fp[1]))
        if ec_mul_unreduced(F2, N1, G1_2, a2) is not None or ec_mul_unreduced(F2, N1 - 1, G1_2, a2) != ec_neg(F2, G1_2):
            all_weil_certified_ok = False
            violations += 1

        # (b) Exhaustively verify Tr_n(R) = [n]R and E(F_p) cap ker(Tr_n) = {O} across all N1 points of E(F_p)
        fp_tr2_ok = 0
        fp_tr3_ok = 0
        ker2_inter_fp = 0
        ker3_inter_fp = 0
        for pt in fp_pts:
            P2 = None if pt is None else (F2.from_fp(pt[0]), F2.from_fp(pt[1]))
            P3 = None if pt is None else (F3.from_fp(pt[0]), F3.from_fp(pt[1]))
            tr2 = ec_trace(F2, P2, 2, a2)
            tr3 = ec_trace(F3, P3, 3, a3)
            if tr2 == ec_mul_unreduced(F2, 2, P2, a2):
                fp_tr2_ok += 1
            else:
                all_fp_trace_ok = False
                violations += 1
            if tr3 == ec_mul_unreduced(F3, 3, P3, a3):
                fp_tr3_ok += 1
            else:
                all_fp_trace_ok = False
                violations += 1
            if tr2 is None:
                ker2_inter_fp += 1
            if tr3 is None:
                ker3_inter_fp += 1
        if ker2_inter_fp != 1 or ker3_inter_fp != 1:
            all_fp_trace_ok = False
            violations += 1
        total_fp_trace_checks += fp_tr2_ok + fp_tr3_ok

        # (c1) Certify |ker(Tr_2)| = K2 via generator Q2 in ker(Tr_2) + Hasse bound
        rng2 = random.Random(int.from_bytes(
            hashlib.sha256(f"T-8471:fp2:{label}".encode("ascii")).digest()[:8], "big"
        ))
        K2_primes = list(factor_int(K2).keys())
        inv2 = pow(2, -1, N1)
        Q2_cert_ok = False
        for _ in range(500):
            R = sample_random_point(F2, a2, b2, 2, rng2)
            T = ec_trace(F2, R, 2, a2)
            P_rat = ec_mul_unreduced(F2, inv2, T, a2)
            P_ker = ec_add(F2, R, ec_neg(F2, P_rat), a2)
            if ec_trace(F2, P_ker, 2, a2) is None and has_exact_order(F2, P_ker, K2, K2_primes, a2):
                Q2_cert_ok = True
                break
        if not Q2_cert_ok:
            all_weil_certified_ok = False
            violations += 1

        # (c2) Certify |ker(Tr_3)| = K3 (ker(Tr_3) = Z/2 x Z/(K3/2)) via Q3 of exact order K3/2
        #      and independent 2-torsion point T2 != [K3/4]Q3
        rng3 = random.Random(int.from_bytes(
            hashlib.sha256(f"T-8471:fp3:{label}".encode("ascii")).digest()[:8], "big"
        ))
        assert K3 % 4 == 0
        K3_half = K3 // 2
        K3_half_primes = list(factor_int(K3_half).keys())
        inv3 = pow(3, -1, N1)
        Q3_pt = None
        two_tors = set()
        for _ in range(1000):
            R = sample_random_point(F3, a3, b3, 3, rng3)
            T = ec_trace(F3, R, 3, a3)
            P_rat = ec_mul_unreduced(F3, inv3, T, a3)
            P_ker = ec_add(F3, R, ec_neg(F3, P_rat), a3)
            if ec_trace(F3, P_ker, 3, a3) is not None:
                violations += 1
                continue
            if Q3_pt is None and has_exact_order(F3, P_ker, K3_half, K3_half_primes, a3):
                Q3_pt = P_ker
            # Extract 2-torsion component via [K3 // 4] P_ker
            t2_cand = ec_mul_unreduced(F3, K3 // 4, P_ker, a3)
            if t2_cand is not None and ec_mul_unreduced(F3, 2, t2_cand, a3) is None:
                two_tors.add(t2_cand)
            if Q3_pt is not None and len(two_tors) >= 2:
                break
        Q3_cert_ok = False
        if Q3_pt is not None and len(two_tors) >= 2:
            q3_2tors = ec_mul_unreduced(F3, K3 // 4, Q3_pt, a3)
            indep_t2 = [pt for pt in two_tors if pt != q3_2tors]
            if indep_t2 and ec_trace(F3, indep_t2[0], 3, a3) is None:
                Q3_cert_ok = True
        if not Q3_cert_ok:
            all_weil_certified_ok = False
            violations += 1

        # (d) Verify E(F_{p^n}) = E(F_p) (+) ker(Tr_n) and Frobenius charpoly on 250 random points for n=2 and n=3
        split2_ok = 0
        frob2_ok = 0
        for _ in range(RAND_SAMPLES_PER_CELL):
            P = sample_random_point(F2, a2, b2, 2, rng2)
            # Frobenius characteristic polynomial: pi^2(P) - [t1]pi(P) + [p]P = O
            piP = ec_frob(F2, P)
            pi2P = ec_frob(F2, piP)
            char_val = ec_add(
                F2,
                ec_add(F2, pi2P, ec_mul_unreduced(F2, -t1, piP, a2), a2),
                ec_mul_unreduced(F2, p, P, a2),
                a2,
            )
            if ec_on_curve(F2, piP, a2, b2) and char_val is None:
                frob2_ok += 1
            else:
                all_frob_charpoly_ok = False
                violations += 1
            # Direct-sum splitting
            T = ec_trace(F2, P, 2, a2)
            P_rat = ec_mul_unreduced(F2, inv2, T, a2)
            P_ker = ec_add(F2, P, ec_neg(F2, P_rat), a2)
            ok_pt = (
                ec_is_fp_point(F2, T)
                and ec_is_fp_point(F2, P_rat)
                and ec_trace(F2, P_ker, 2, a2) is None
                and ec_add(F2, P_rat, P_ker, a2) == P
                and ec_mul_unreduced(F2, K2, P_ker, a2) is None
                and ec_mul_unreduced(F2, N2, P, a2) is None
            )
            if ok_pt:
                split2_ok += 1
            else:
                all_splitting_ok = False
                violations += 1

        split3_ok = 0
        frob3_ok = 0
        for _ in range(RAND_SAMPLES_PER_CELL):
            P = sample_random_point(F3, a3, b3, 3, rng3)
            piP = ec_frob(F3, P)
            pi2P = ec_frob(F3, piP)
            char_val = ec_add(
                F3,
                ec_add(F3, pi2P, ec_mul_unreduced(F3, -t1, piP, a3), a3),
                ec_mul_unreduced(F3, p, P, a3),
                a3,
            )
            if ec_on_curve(F3, piP, a3, b3) and char_val is None:
                frob3_ok += 1
            else:
                all_frob_charpoly_ok = False
                violations += 1
            T = ec_trace(F3, P, 3, a3)
            P_rat = ec_mul_unreduced(F3, inv3, T, a3)
            P_ker = ec_add(F3, P, ec_neg(F3, P_rat), a3)
            ok_pt = (
                ec_is_fp_point(F3, T)
                and ec_is_fp_point(F3, P_rat)
                and ec_trace(F3, P_ker, 3, a3) is None
                and ec_add(F3, P_rat, P_ker, a3) == P
                and ec_mul_unreduced(F3, K3_half, P_ker, a3) is None
                and ec_mul_unreduced(F3, N3, P, a3) is None
            )
            if ok_pt:
                split3_ok += 1
            else:
                all_splitting_ok = False
                violations += 1

        total_ext_splitting_checks += split2_ok + split3_ok
        total_frob_charpoly_checks += frob2_ok + frob3_ok

        out[f"{label}_p"] = p
        out[f"{label}_a"] = a
        out[f"{label}_b"] = b
        out[f"{label}_N1"] = N1
        out[f"{label}_t1"] = t1
        out[f"{label}_N2"] = N2
        out[f"{label}_K2"] = K2
        out[f"{label}_N3"] = N3
        out[f"{label}_K3"] = K3
        out[f"{label}_K2_eq_twist_ok"] = (K2 == twist_order)
        out[f"{label}_ker2_order_certified_ok"] = Q2_cert_ok
        out[f"{label}_ker3_order_certified_ok"] = Q3_cert_ok
        out[f"{label}_fp_tr2_ok"] = fp_tr2_ok
        out[f"{label}_fp_tr3_ok"] = fp_tr3_ok
        out[f"{label}_ker_inter_fp_trivial_ok"] = (ker2_inter_fp == 1 and ker3_inter_fp == 1)
        out[f"{label}_fp2_splitting_ok"] = split2_ok
        out[f"{label}_fp3_splitting_ok"] = split3_ok
        out[f"{label}_fp2_frob_charpoly_ok"] = frob2_ok
        out[f"{label}_fp3_frob_charpoly_ok"] = frob3_ok

    # Contrast: non-subfield curves E'_n / F_{p^n} with j(E'_n) not in F_p
    for p in (1009, 2029):
        _, _, F2, F3 = fields[p]
        rng_ns = random.Random(int.from_bytes(
            hashlib.sha256(f"T-8471:nonsub:{p}".encode("ascii")).digest()[:8], "big"
        ))
        # E'_2: y^2 = x^3 + x + (1 + u) over F_{p^2}, b' = (1, 1) so b'^2 = (1+eta) + 2u not in F_p
        a_ns2, b_ns2 = (1, 0), (1, 1)
        disc2 = F2.add(F2.from_fp(4), F2.mul(F2.from_fp(27), F2.sq(b_ns2)))
        j_ns2 = F2.mul(F2.from_fp(1728 * 4), F2.inv(disc2))
        j2_not_fp = not F2.is_fp(j_ns2)
        leaves2 = 0
        for _ in range(NONSUBFIELD_SAMPLES):
            P = sample_random_point(F2, a_ns2, b_ns2, 2, rng_ns)
            piP = ec_frob(F2, P)
            # pi(P) lies on conjugate curve E'^{(p)}: y^2 = x^3 + x + pi(u), NOT on E'
            if not ec_on_curve(F2, piP, a_ns2, b_ns2) and ec_on_curve(F2, piP, a_ns2, F2.frob(b_ns2)):
                leaves2 += 1
            else:
                all_nonsubfield_contrast_ok = False
                violations += 1
        # E'_3: y^2 = x^3 + x + w over F_{p^3}, b' = (0, 1, 0)
        a_ns3, b_ns3 = (1, 0, 0), (0, 1, 0)
        disc3 = F3.add(F3.from_fp(4), F3.mul(F3.from_fp(27), F3.sq(b_ns3)))
        j_ns3 = F3.mul(F3.from_fp(1728 * 4), F3.inv(disc3))
        j3_not_fp = not F3.is_fp(j_ns3)
        leaves3 = 0
        for _ in range(NONSUBFIELD_SAMPLES):
            P = sample_random_point(F3, a_ns3, b_ns3, 3, rng_ns)
            piP = ec_frob(F3, P)
            if not ec_on_curve(F3, piP, a_ns3, b_ns3) and ec_on_curve(F3, piP, a_ns3, F3.frob(b_ns3)):
                leaves3 += 1
            else:
                all_nonsubfield_contrast_ok = False
                violations += 1
        if not (j2_not_fp and j3_not_fp):
            all_nonsubfield_contrast_ok = False
            violations += 1
        total_nonsubfield_checks += leaves2 + leaves3
        out[f"p{p}_nonsub_fp2_j_not_fp"] = j2_not_fp
        out[f"p{p}_nonsub_fp2_frob_leaves_curve"] = leaves2
        out[f"p{p}_nonsub_fp3_j_not_fp"] = j3_not_fp
        out[f"p{p}_nonsub_fp3_frob_leaves_curve"] = leaves3

    out["all_weil_orders_certified_ok"] = all_weil_certified_ok
    out["all_fp_trace_identities_ok"] = all_fp_trace_ok
    out["all_direct_sum_splittings_ok"] = all_splitting_ok
    out["all_frob_charpoly_ok"] = all_frob_charpoly_ok
    out["all_nonsubfield_contrast_ok"] = all_nonsubfield_contrast_ok
    out["total_fp_trace_checks_ok"] = total_fp_trace_checks
    out["total_ext_splitting_checks_ok"] = total_ext_splitting_checks
    out["total_frob_charpoly_checks_ok"] = total_frob_charpoly_checks
    out["total_nonsubfield_checks_ok"] = total_nonsubfield_checks
    out["ok"] = (
        violations == 0
        and all_weil_certified_ok
        and all_fp_trace_ok
        and all_splitting_ok
        and all_frob_charpoly_ok
        and all_nonsubfield_contrast_ok
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8471 Weil-zeta extension orders + Frobenius trace splitting verifier.")
    print(
        f"fp_trace={total_fp_trace_checks}, ext_split={total_ext_splitting_checks}, "
        f"frob_char={total_frob_charpoly_checks}, nonsub={total_nonsubfield_checks}, violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
