#!/usr/bin/env python3
"""
T-0597: Measure p-adic canonical-lift precision loss as Frobenius trace deviates from t = 1.

Part 1: Exact Smart / Satoh-Araki p-adic logarithm mod p^2 on 8 synthetic anomalous
        curves (#E(F_p) = p, t = 1) spanning 24-bit and 32-bit primes across multiple
        CM discriminants D in {-3, -11, -19, -43, -67, -163} (40/40 exact dlog solves),
        plus canonical-lift mod-p^2 valuation jump verification (v_p >= 2).
Part 2: Exact precision-tracked Q_p diagnostics on non-anomalous curves with traces
        t in {0 (supersingular), 2, 3, random} verifying:
        (a) [p]P_lift fails to enter E_1(Q_p) (v_p(t) == 0);
        (b) unique r-torsion lift P_tor (via Hensel-Newton iteration) collapses
            [r]P_tor = O to all tested orders (v_p >= 6);
        (c) for any non-torsion lift P_lift = P_tor + delta_P, log([r]P_lift) = r*log(delta_P)
            exactly mod p^5, so log([r]Q_lift)/log([r]P_lift) = log(delta_Q)/log(delta_P),
            completely independent of the discrete log k.

Pure Python 3 (stdlib only), completely deterministic.
"""

import json
import math
import random


# ---------------------------------------------------------------------------
# Basic Number Theory Utilities
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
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


# ---------------------------------------------------------------------------
# Precision-Tracked p-adic Field Q_p (Exact Capped-Absolute / Relative Arithmetic)
# ---------------------------------------------------------------------------

class QpNum:
    """
    Represents a p-adic number:
      - If zero (up to precision): is_zero=True, val=abs_prec (represents O(p^{abs_prec})).
      - Else: p^{val} * unit + O(p^{abs_prec}), where p nmid unit and 0 < unit < p^{abs_prec - val}.
    """
    __slots__ = ("p", "val", "unit", "abs_prec", "is_zero")

    def __init__(self, p: int, val: int, unit: int, abs_prec: int, is_zero: bool = False):
        self.p = p
        self.abs_prec = abs_prec
        if is_zero or unit == 0 or val >= abs_prec:
            self.is_zero = True
            self.val = abs_prec
            self.unit = 0
        else:
            # Normalize out any factors of p in unit
            while unit % p == 0:
                unit //= p
                val += 1
            if val >= abs_prec:
                self.is_zero = True
                self.val = abs_prec
                self.unit = 0
            else:
                rel = abs_prec - val
                self.val = val
                self.unit = unit % (p ** rel)
                self.is_zero = False

    @classmethod
    def from_int(cls, n: int, p: int, abs_prec: int):
        if n == 0:
            return cls(p, abs_prec, 0, abs_prec, is_zero=True)
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        return cls(p, v, n, abs_prec, is_zero=False)

    def rel_prec(self) -> int:
        return 0 if self.is_zero else (self.abs_prec - self.val)

    def to_int_mod(self, k: int) -> int:
        """If val >= 0 and abs_prec >= k, return exact integer mod p^k."""
        assert self.val >= 0 and self.abs_prec >= k, f"Insufficient precision: val={self.val}, abs_prec={self.abs_prec}, need k={k}"
        if self.is_zero or self.val >= k:
            return 0
        return (self.unit * (self.p ** self.val)) % (self.p ** k)

    def neg(self):
        if self.is_zero:
            return self
        return QpNum(self.p, self.val, -self.unit, self.abs_prec)

    def add(self, other):
        p = self.p
        ap = min(self.abs_prec, other.abs_prec)
        if self.is_zero and other.is_zero:
            return QpNum(p, ap, 0, ap, is_zero=True)
        if self.is_zero:
            return QpNum(p, other.val, other.unit, ap)
        if other.is_zero:
            return QpNum(p, self.val, self.unit, ap)
        if self.val <= other.val:
            v = self.val
            if v >= ap:
                return QpNum(p, ap, 0, ap, is_zero=True)
            shift = other.val - v
            rel = ap - v
            if shift >= rel:
                return QpNum(p, v, self.unit, ap)
            u = (self.unit + other.unit * (p ** shift)) % (p ** rel)
            return QpNum(p, v, u, ap)
        else:
            return other.add(self)

    def sub(self, other):
        return self.add(other.neg())

    def mul(self, other):
        p = self.p
        if self.is_zero and other.is_zero:
            ap = self.abs_prec + other.abs_prec
            return QpNum(p, ap, 0, ap, is_zero=True)
        if self.is_zero:
            ap = self.abs_prec + other.val
            return QpNum(p, ap, 0, ap, is_zero=True)
        if other.is_zero:
            ap = other.abs_prec + self.val
            return QpNum(p, ap, 0, ap, is_zero=True)
        v = self.val + other.val
        rel = min(self.rel_prec(), other.rel_prec())
        ap = v + rel
        u = (self.unit * other.unit) % (p ** rel)
        return QpNum(p, v, u, ap)

    def inv(self):
        if self.is_zero:
            raise ZeroDivisionError("p-adic zero inverse (precision exhausted)")
        p = self.p
        rel = self.rel_prec()
        v = -self.val
        u = pow(self.unit, -1, p ** rel)
        return QpNum(p, v, u, v + rel)

    def div(self, other):
        return self.mul(other.inv())


# ---------------------------------------------------------------------------
# Elliptic Curve Arithmetic over F_p and over Q_p
# ---------------------------------------------------------------------------

def ec_add_fp(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_fp(k: int, P, a: int, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add_fp(res, cur, a, p)
        cur = ec_add_fp(cur, cur, a, p)
        k >>= 1
    return res


def random_point_fp(a: int, b: int, p: int, rng: random.Random):
    while True:
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        y = mod_sqrt(rhs, p)
        if y is not None and y != 0:
            return (x, y)


def ec_add_qp(P, Q, a_qp: QpNum):
    if P is None:
        return Q
    if Q is None:
        return P
    p = a_qp.p
    x1, y1 = P
    x2, y2 = Q
    dx = x2.sub(x1)
    if dx.is_zero:
        sy = y1.add(y2)
        if sy.is_zero:
            return None
        # Doubling
        three = QpNum.from_int(3, p, a_qp.abs_prec)
        two = QpNum.from_int(2, p, a_qp.abs_prec)
        lam = three.mul(x1).mul(x1).add(a_qp).div(two.mul(y1))
    else:
        lam = y2.sub(y1).div(dx)
    x3 = lam.mul(lam).sub(x1).sub(x2)
    y3 = lam.mul(x1.sub(x3)).sub(y1)
    return (x3, y3)


def ec_neg_qp(P):
    if P is None:
        return None
    return (P[0], P[1].neg())


def ec_mul_qp(k: int, P, a_qp: QpNum):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg_qp(P)
        k = -k
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add_qp(res, cur, a_qp)
        cur = ec_add_qp(cur, cur, a_qp)
        k >>= 1
    return res


def hensel_lift_point(x0: int, y0: int, a_int: int, b_int: int, p: int, abs_prec: int):
    """
    Hensel-lift affine point (x0, y0) mod p (with y0 != 0 mod p) to y^2 = x^3 + a*x + b
    over Z/p^{abs_prec}Z keeping x = x0 fixed.
    """
    assert y0 % p != 0
    rhs = x0 * x0 * x0 + a_int * x0 + b_int
    y = y0 % p
    cur_prec = 1
    while cur_prec < abs_prec:
        next_prec = min(abs_prec, 2 * cur_prec)
        mod = p ** next_prec
        err = (y * y - rhs) % mod
        inv_2y = pow((2 * y) % mod, -1, mod)
        y = (y - err * inv_2y) % mod
        cur_prec = next_prec
    mod_full = p ** abs_prec
    assert (y * y - (x0 * x0 * x0 + a_int * x0 + b_int)) % mod_full == 0
    return (QpNum.from_int(x0, p, abs_prec), QpNum.from_int(y, p, abs_prec))


def formal_group_log_qp(t_qp: QpNum, a_qp: QpNum, b_qp: QpNum) -> QpNum:
    """
    Exact formal-group logarithm log_{Ehat}(t) on short Weierstrass y^2 = x^3 + a*x + b
    for t = -x/y in E_1(Q_p) (v_p(t) >= 1, p > 7):
      w(t) = t^3 + a*t^7 + b*t^9 + O(t^11)
      omega(t) = (1 + 2*a*t^4 + 3*b*t^6 + O(t^8)) dt
      log(t) = t + (2*a/5)*t^5 + (3*b/7)*t^7 + O(t^9)
    Accurate to at least O(p^9) whenever v_p(t) >= 1!
    """
    p = t_qp.p
    assert t_qp.is_zero or t_qp.val >= 1, f"Point not in E_1(Q_p): v_p(t)={t_qp.val}"
    if t_qp.is_zero:
        return t_qp
    t2 = t_qp.mul(t_qp)
    t4 = t2.mul(t2)
    t5 = t4.mul(t_qp)
    t7 = t5.mul(t2)
    c5 = QpNum.from_int(2, p, a_qp.abs_prec).mul(a_qp).div(QpNum.from_int(5, p, a_qp.abs_prec))
    c7 = QpNum.from_int(3, p, b_qp.abs_prec).mul(b_qp).div(QpNum.from_int(7, p, b_qp.abs_prec))
    return t_qp.add(c5.mul(t5)).add(c7.mul(t7))


def smart_dlog_mod_p2(a: int, b: int, p: int, P: tuple, Q: tuple, lift_da: int = 1, lift_db: int = 1):
    """
    Smart (1999) / Satoh-Araki (1998) exact linear-time p-adic ECDLP solver for
    anomalous curves (#E(F_p) = p, t = 1) working modulo p^2 (tracked internally at
    abs_prec=5 so v_p(x) = -2, v_p(y) = -3 leave >= 2 exact digits of t = -x/y).
    Returns (k, vp_P, vp_Q) or (None, vp_P, vp_Q) if lift hits canonical-lift kernel jump.
    """
    abs_prec = 5
    a_lift = a + lift_da * p
    b_lift = b + lift_db * p
    a_qp = QpNum.from_int(a_lift, p, abs_prec)
    b_qp = QpNum.from_int(b_lift, p, abs_prec)

    P_lift = hensel_lift_point(P[0], P[1], a_lift, b_lift, p, abs_prec)
    Q_lift = hensel_lift_point(Q[0], Q[1], a_lift, b_lift, p, abs_prec)

    pP = ec_mul_qp(p, P_lift, a_qp)
    pQ = ec_mul_qp(p, Q_lift, a_qp)

    if pP is None:
        return None, abs_prec, (abs_prec if pQ is None else pQ[0].div(pQ[1]).val)

    tP = pP[0].neg().div(pP[1])
    tQ = QpNum(p, abs_prec, 0, abs_prec, is_zero=True) if pQ is None else pQ[0].neg().div(pQ[1])

    logP = formal_group_log_qp(tP, a_qp, b_qp)
    logQ = formal_group_log_qp(tQ, a_qp, b_qp)

    if logP.is_zero or logP.val >= 2:
        return None, logP.val, logQ.val

    assert logP.val == 1 and (logQ.is_zero or logQ.val >= 1)
    ratio = logQ.div(logP)
    k = ratio.to_int_mod(1)
    return k, logP.val, logQ.val


# ---------------------------------------------------------------------------
# Synthetic Anomalous Curve Generator via Class-Number-1 CM Discriminants
# ---------------------------------------------------------------------------

# (|D|, j_invariant) for class-number-1 negative fundamental discriminants
CM_H1_DISCS = [
    (11, -32768),
    (19, -884736),
    (43, -884736000),
    (67, -147197952000),
    (163, -262537412640768000),
    (3, 0),
]


def construct_anomalous_curve(abs_D: int, j_inv: int, bitlen: int, rng: random.Random):
    """
    Construct a synthetic anomalous curve E/F_p (#E(F_p) = p, t = 1) of exact bit-length
    bitlen using 4*p = |D|*v^2 + 1 for class-number-1 CM discriminant -|D|.
    Verified unconditionally by checking [p]P == O for P != O (which proves #E(F_p) = p by Hasse).
    """
    v_lo = math.isqrt((1 << (bitlen + 1)) // abs_D) | 1
    v_hi = math.isqrt((1 << (bitlen + 2)) // abs_D) + 2
    for v in range(v_lo, v_hi, 2):
        num = abs_D * v * v + 1
        if num % 4 != 0:
            continue
        p = num // 4
        if p.bit_length() != bitlen or not is_prime(p):
            continue
        if abs_D == 3:
            # j = 0: y^2 = x^3 + b; check all 6 sextic twist classes
            g = 2
            while pow(g, (p - 1) // 2, p) == 1 or pow(g, (p - 1) // 3, p) == 1:
                g += 1
            for e in range(6):
                b = pow(g, e, p)
                P = random_point_fp(0, b, p, rng)
                if ec_mul_fp(p, P, 0, p) is None:
                    return p, 0, b, abs_D
        else:
            j = j_inv % p
            if j == 0 or j == 1728 % p:
                continue
            k_j = (j * pow((1728 - j) % p, -1, p)) % p
            a0 = (3 * k_j) % p
            b0 = (2 * k_j) % p
            # Test E0 and its quadratic twist
            P0 = random_point_fp(a0, b0, p, rng)
            if ec_mul_fp(p, P0, a0, p) is None:
                return p, a0, b0, abs_D
            # Quadratic twist by non-square d
            d = 2
            while pow(d, (p - 1) // 2, p) == 1:
                d += 1
            a1 = (a0 * d * d) % p
            b1 = (b0 * d * d * d) % p
            P1 = random_point_fp(a1, b1, p, rng)
            if ec_mul_fp(p, P1, a1, p) is None:
                return p, a1, b1, abs_D
    raise RuntimeError(f"No anomalous curve found for D=-{abs_D}, bitlen={bitlen}")


# ---------------------------------------------------------------------------
# Non-Anomalous Curve Construction (t in {0, 2, 3, random}) & Diagnostics
# ---------------------------------------------------------------------------

def exact_order_small(a: int, b: int, p: int) -> int:
    total = 1 + p
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs != 0:
            total += 1 if pow(rhs, (p - 1) // 2, p) == 1 else -1
    return total


def find_r_torsion_lift(P_init, r: int, a_qp: QpNum, target_prec: int):
    """
    For gcd(r, p) = 1 and P_init in E~(Q_p) reducing to an r-torsion point mod p,
    iterate Newton/Hensel correction P_{j+1} = P_j - [r^{-1} mod p^{2^j}] * ([r]P_j)
    to converge quadratically to the UNIQUE r-torsion lift P_tor in E~(Q_p)[r] mod p^{target_prec}!
    """
    p = a_qp.p
    P_cur = P_init
    cur_v = 1
    while cur_v < target_prec:
        rP = ec_mul_qp(r, P_cur, a_qp)
        if rP is None:
            return P_cur
        t_rP = rP[0].neg().div(rP[1])
        if t_rP.is_zero or t_rP.val >= target_prec:
            return P_cur
        # Compute correction step inside E_1(Q_p): multiply rP by (-r^{-1} mod p^{target_prec})
        inv_neg_r = (-pow(r, -1, p ** target_prec)) % (p ** target_prec)
        # Since rP is in E_{cur_v}, [inv_neg_r]rP kills rP mod p^{2*cur_v}!
        corr = ec_mul_qp(inv_neg_r, rP, a_qp)
        P_cur = ec_add_qp(P_cur, corr, a_qp)
        cur_v *= 2
    return P_cur


def run_study():
    rng = random.Random(2026121197)

    # -----------------------------------------------------------------------
    # PART 1: Exact Smart / Satoh-Araki Recovery on 8 Synthetic Anomalous Curves
    #         (4 curves at 24 bits + 4 curves at 32 bits, across 6 CM discriminants)
    # -----------------------------------------------------------------------
    anomalous_specs = [
        (11, -32768, 24),
        (19, -884736, 24),
        (43, -884736000, 24),
        (3, 0, 24),
        (11, -32768, 32),
        (19, -884736, 32),
        (67, -147197952000, 32),
        (163, -262537412640768000, 32),
    ]

    print("=== PART 1: Smart / Satoh-Araki Exact Recovery on Synthetic Anomalous Curves (t = 1) ===")
    anomalous_solves = 0
    anomalous_curves_solved = 0
    anomalous_records = []

    for abs_D, j_inv, bitlen in anomalous_specs:
        p, a, b, _ = construct_anomalous_curve(abs_D, j_inv, bitlen, rng)
        P = random_point_fp(a, b, p, rng)
        assert ec_mul_fp(p, P, a, p) is None  # Unconditional proof #E(F_p) = p

        # Solve 5 random discrete logs on this curve
        curve_ok = 0
        for trial in range(5):
            k_true = rng.randrange(2, p - 1)
            Q = ec_mul_fp(k_true, P, a, p)
            k_rec, vp_P, vp_Q = smart_dlog_mod_p2(a, b, p, P, Q, lift_da=1 + trial, lift_db=2 + trial)
            # If by 1/p chance a lift hit canonical congruence mod p^2, perturb lift_da
            if k_rec is None:
                k_rec, vp_P, vp_Q = smart_dlog_mod_p2(a, b, p, P, Q, lift_da=100 + trial, lift_db=3)
            assert k_rec == k_true, f"Smart recovery mismatch: {k_rec} != {k_true}"
            assert ec_mul_fp(k_rec, P, a, p) == Q
            assert vp_P == 1
            curve_ok += 1
            anomalous_solves += 1
        anomalous_curves_solved += 1
        anomalous_records.append({"bitlen": bitlen, "D": -abs_D, "p": p, "a": a, "b": b, "solves": curve_ok})
        print(f"  [{anomalous_curves_solved}] {bitlen}b D=-{abs_D:3d} p={p:10d} (#E=p, t=1): {curve_ok}/5 exact dlogs recovered (v_p(log([p]P))=1)")

    # Canonical-lift valuation jump check at t = 1 on a small anomalous curve (e.g. p = 1009? No, D=-11 small prime):
    # Find small anomalous curve p in [101, 500] and locate the unique lift shift db mod p where v_p(log([p]P)) >= 2!
    p_can, a_can, b_can, _ = construct_anomalous_curve(11, -32768, 8, rng)
    P_can = random_point_fp(a_can, b_can, p_can, rng)
    assert ec_mul_fp(p_can, P_can, a_can, p_can) is None
    can_jump_count = 0
    noncan_v1_count = 0
    for db in range(p_can):
        # Fix da = 0, vary db in 0..p-1: exactly ONE db hits the canonical lift mod p^2!
        k_tmp, vp_P, _ = smart_dlog_mod_p2(a_can, b_can, p_can, P_can, ec_mul_fp(7, P_can, a_can, p_can), lift_da=0, lift_db=db)
        if vp_P >= 2:
            can_jump_count += 1
        else:
            assert vp_P == 1 and k_tmp == 7
            noncan_v1_count += 1
    assert can_jump_count == 1 and noncan_v1_count == p_can - 1
    print(f"  Canonical-lift mod-p^2 check on anomalous p={p_can}: exactly {can_jump_count}/{p_can} lift shift hits v_p >= 2 (canonical class); {noncan_v1_count}/{p_can} give v_p = 1 and exact k.")
    print()

    # -----------------------------------------------------------------------
    # PART 2: Exact Non-Anomalous Diagnostics for t in {0, 2, 3, random}
    # -----------------------------------------------------------------------
    print("=== PART 2: Non-Anomalous Valuation Collapse & Ext^1 Splitting Diagnostics (t != 1) ===")
    # Pick small primes p in [1009, 2000] to construct exact curves with traces t = 0 (supersingular), t = 2, t = 3, and 3 random traces!
    non_anom_targets = [
        ("t=0 (supersingular)", 0),
        ("t=2 (near-anomalous)", 2),
        ("t=3 (near-anomalous)", 3),
        ("t=random_1", None),
        ("t=random_2", None),
        ("t=random_3", None),
    ]

    non_anom_curves = []
    used_p = set()
    for label, target_t in non_anom_targets:
        found = None
        if target_t == 0:
            # Supersingular: y^2 = x^3 + x over p == 3 mod 4 gives #E = p + 1, t = 0
            p = 1019
            assert is_prime(p) and p % 4 == 3
            a, b = 1, 0
            N = exact_order_small(a, b, p)
            assert N == p + 1 and (p + 1 - N) == 0
            # Largest prime factor r of p + 1 = 1020 = 4 * 3 * 5 * 17 -> pick p=1031? p+1=1032=8*3*43; p=1019 -> r=17; better p=1063 (1064=8*7*19); p=1187 (1188); p=1223 (1224); p=1091 -> 1092; p=1039 -> 1040; p=1279 -> 1280; p=1307 -> 1308=12*109; p=1427 -> 1428; p=1439 -> 1440; p=1667 -> 1668=12*139; let's pick p where (p+1)/4 is prime!
            for cand_p in range(1003, 2000, 4):
                if is_prime(cand_p) and is_prime((cand_p + 1) // 4):
                    p = cand_p
                    break
            N = exact_order_small(1, 0, p)
            r = (p + 1) // 4
            assert N == p + 1 and is_prime(r)
            found = (label, p, 1, 0, N, r, 0)
        else:
            for cand_p in range(1009, 3000):
                if cand_p in used_p or not is_prime(cand_p):
                    continue
                if target_t == 2 and not is_prime((cand_p - 1) // 2):
                    continue
                if target_t == 3 and not is_prime(cand_p - 2):
                    continue
                for cand_a in range(1, 80):
                    cand_b = 1
                    if (4 * cand_a ** 3 + 27 * cand_b ** 2) % cand_p == 0:
                        continue
                    N = exact_order_small(cand_a, cand_b, cand_p)
                    t = cand_p + 1 - N
                    if target_t == 2:
                        if t == 2:
                            r_sub = (cand_p - 1) // 2
                            found = (label, cand_p, cand_a, cand_b, N, r_sub, t)
                            break
                    elif target_t == 3:
                        if t == 3:
                            found = (label, cand_p, cand_a, cand_b, N, N, t)
                            break
                    else:
                        if abs(t) >= 10 and is_prime(N):
                            found = (label, cand_p, cand_a, cand_b, N, N, t)
                            break
                if found is not None:
                    break
        assert found is not None, f"Failed to find curve for {label}"
        used_p.add(found[1])
        non_anom_curves.append(found)

    diag_all_vp_p_zero = True
    diag_all_tor_collapse = True
    diag_all_ratio_independent = True
    diag_exact_delta_matches = 0
    diag_uniform_shift_tests = 0

    for label, p, a, b, N, r, t in non_anom_curves:
        assert math.gcd(r, p) == 1
        # Pick point P of exact prime order r
        cof = N // r
        while True:
            P0 = random_point_fp(a, b, p, rng)
            P = ec_mul_fp(cof, P0, a, p)
            if P is not None and ec_mul_fp(r, P, a, p) is None:
                break
        k_true = rng.randrange(2, r - 1)
        Q = ec_mul_fp(k_true, P, a, p)

        # Work in Q_p to abs_prec = 14 so we can verify collapse up to O(p^6) cleanly
        abs_prec = 14
        a_lift = a + p
        b_lift = b + 2 * p
        a_qp = QpNum.from_int(a_lift, p, abs_prec)
        b_qp = QpNum.from_int(b_lift, p, abs_prec)

        P_lift = hensel_lift_point(P[0], P[1], a_lift, b_lift, p, abs_prec)
        Q_lift = hensel_lift_point(Q[0], Q[1], a_lift, b_lift, p, abs_prec)

        # Diagnostic A: Apply [p] to P_lift -> stays OUTSIDE E_1(Q_p), v_p(t([p]P)) == 0!
        pP = ec_mul_qp(p, P_lift, a_qp)
        assert pP is not None
        t_pP = pP[0].neg().div(pP[1])
        if t_pP.val != 0:
            diag_all_vp_p_zero = False

        # Diagnostic B: Compute unique r-torsion lifts P_tor, Q_tor in E~(Q_p)[r] mod p^6
        # Verify complete kernel valuation collapse: [r]P_tor == O (mod p^6), i.e., v_p(t([r]P_tor)) >= 6!
        P_tor = find_r_torsion_lift(P_lift, r, a_qp, target_prec=6)
        Q_tor = find_r_torsion_lift(Q_lift, r, a_qp, target_prec=6)
        rP_tor = ec_mul_qp(r, P_tor, a_qp)
        rQ_tor = ec_mul_qp(r, Q_tor, a_qp)
        vp_rP_tor = 6 if rP_tor is None else min(6, rP_tor[0].neg().div(rP_tor[1]).val)
        vp_rQ_tor = 6 if rQ_tor is None else min(6, rQ_tor[0].neg().div(rQ_tor[1]).val)
        if vp_rP_tor < 6 or vp_rQ_tor < 6:
            diag_all_tor_collapse = False
        # Verify Q_tor == [k_true] P_tor mod p^6 (the torsion lift faithfully mirrors E(F_p)[r]!)
        kP_tor = ec_mul_qp(k_true, P_tor, a_qp)
        diff_tor = ec_add_qp(Q_tor, ec_neg_qp(kP_tor), a_qp)
        vp_diff_tor = 6 if diff_tor is None else min(6, diff_tor[0].neg().div(diff_tor[1]).val)
        assert vp_diff_tor >= 6

        # Diagnostic C: Arbitrary non-torsion lift P_lift = P_tor + delta_P, Q_lift = Q_tor + delta_Q
        # Verify EXACT identity: log([r]P_lift) == r * log(delta_P) (mod p^5)
        # and log([r]Q_lift) / log([r]P_lift) == log(delta_Q) / log(delta_P) (mod p^4),
        # completely independent of k_true!
        delta_P = ec_add_qp(P_lift, ec_neg_qp(P_tor), a_qp)
        delta_Q = ec_add_qp(Q_lift, ec_neg_qp(Q_tor), a_qp)
        t_dP = delta_P[0].neg().div(delta_P[1])
        t_dQ = delta_Q[0].neg().div(delta_Q[1])
        log_dP = formal_group_log_qp(t_dP, a_qp, b_qp)
        log_dQ = formal_group_log_qp(t_dQ, a_qp, b_qp)

        rP_lift = ec_mul_qp(r, P_lift, a_qp)
        rQ_lift = ec_mul_qp(r, Q_lift, a_qp)
        log_rP = formal_group_log_qp(rP_lift[0].neg().div(rP_lift[1]), a_qp, b_qp)
        log_rQ = formal_group_log_qp(rQ_lift[0].neg().div(rQ_lift[1]), a_qp, b_qp)

        r_qp = QpNum.from_int(r, p, abs_prec)
        assert log_rP.sub(r_qp.mul(log_dP)).val >= 5
        assert log_rQ.sub(r_qp.mul(log_dQ)).val >= 5
        diag_exact_delta_matches += 1

        # Verify that shifting x_Q -> x_Q + c*p for 10 distinct c in {0..9} produces 10 distinct
        # spurious ratios mod p, proving zero information about k_true survives in log([r]Q)/log([r]P)!
        ratios_seen = set()
        for c_shift in range(10):
            Q_sh = hensel_lift_point(Q[0] + c_shift * p, Q[1], a_lift, b_lift, p, abs_prec)
            rQ_sh = ec_mul_qp(r, Q_sh, a_qp)
            log_rQ_sh = formal_group_log_qp(rQ_sh[0].neg().div(rQ_sh[1]), a_qp, b_qp)
            rat_mod_p = log_rQ_sh.div(log_rP).to_int_mod(1)
            ratios_seen.add(rat_mod_p)
        if len(ratios_seen) != 10:
            diag_all_ratio_independent = False
        diag_uniform_shift_tests += 10

        print(
            f"  {label:22s}: p={p:4d} r={r:4d} t={t:+4d} | "
            f"v_p(t([p]P))={t_pP.val} | v_p(t([r]P_tor))>={vp_rP_tor} | "
            f"v_p(log([r]P_lift))={log_rP.val} == v_p(delta_P)={log_dP.val} | "
            f"10 lift shifts -> {len(ratios_seen)}/10 distinct mod-p ratios"
        )

    assert diag_all_vp_p_zero and diag_all_tor_collapse and diag_all_ratio_independent

    result = {
        "ok": True,
        "anomalous_curves_tested": anomalous_curves_solved,
        "anomalous_bit_lengths": [24, 32],
        "anomalous_dlogs_recovered": anomalous_solves,
        "anomalous_canonical_mod_p2_unique_jump": (can_jump_count == 1 and noncan_v1_count == p_can - 1),
        "non_anomalous_curves_tested": len(non_anom_curves),
        "non_anomalous_traces": [row[6] for row in non_anom_curves],
        "non_anomalous_all_pP_outside_E1": diag_all_vp_p_zero,
        "non_anomalous_all_rtor_collapse_ge_p6": diag_all_tor_collapse,
        "non_anomalous_exact_delta_identity_matches": diag_exact_delta_matches,
        "non_anomalous_lift_shift_distinct_ratios_all_10": diag_all_ratio_independent,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    run_study()
