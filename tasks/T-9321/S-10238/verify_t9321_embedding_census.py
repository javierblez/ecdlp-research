#!/usr/bin/env python3
"""
T-9321 / R1066.3: general prime-field embedding-degree census and a k=2
Miller-Tate MOV contrast.

The script is self-contained (Python standard library only), deterministic, and
timing-free.  It prints one final line:

    ECDLP_RESULT_JSON: { ... flat JSON ... }

Census part:
  * 100 certified prime-order short-Weierstrass curves per prime
    p in {1009, 2003, 4001, 8009, 16001} (500 total);
  * exact point counting, exact primality of r = #E(F_p), unreduced [r]P = O
    for a non-identity point P (no k %= r inside the order verification);
  * exact embedding degree k = ord_r(p) from the factorization of r-1.

MOV part:
  * certified supersingular k=2 curve E: y^2 = x^3 + 1 over F_2003 with
    #E = 2004 = 12 * 167 and r = 167;
  * end-to-end Miller's-algorithm Tate pairing with the distortion map
    D(x,y) = (-x, i*y), i^2 = -1, evaluated in F_{p^2};
  * 20/20 ECDLP transfers solved by a generic BSGS in the r-order subgroup
    of F_{p^2}^*, with unreduced [recovered]P = Q verification.

No o(sqrt(r)) claim is made; this is an empirical contrast between the generic
k = Theta(r) regime and the special k=2 supersingular regime.
"""

import json
import math
import random
import sys
from typing import Optional, Tuple

# ---------------------------------------------------------------------------
# Small finite-field F_{p^2} arithmetic: elements u + v*w with w^2 = -1.
# This requires p == 3 (mod 4); all MOV primes used here satisfy that.
# ---------------------------------------------------------------------------

class F2:
    __slots__ = ("u", "v", "p")

    @classmethod
    def make(cls, u: int, v: int, p: int) -> "F2":
        z = cls.__new__(cls)
        z.u = u % p
        z.v = v % p
        z.p = p
        return z

    def _coerce(self, other):
        if isinstance(other, F2):
            if other.p != self.p:
                raise ValueError("mixed characteristic fields")
            return other
        return F2.make(other, 0, self.p)

    def __add__(self, other):
        o = self._coerce(other)
        return F2.make(self.u + o.u, self.v + o.v, self.p)

    def __sub__(self, other):
        o = self._coerce(other)
        return F2.make(self.u - o.u, self.v - o.v, self.p)

    def __neg__(self):
        return F2.make(-self.u, -self.v, self.p)

    def __mul__(self, other):
        o = self._coerce(other)
        p = self.p
        return F2.make(
            self.u * o.u - self.v * o.v,
            self.u * o.v + self.v * o.u,
            p,
        )

    def __rmul__(self, n):
        return F2.make((self.u * n) % self.p, (self.v * n) % self.p, self.p)

    def __truediv__(self, other):
        return self * self._coerce(other).inv()

    def inv(self):
        # (u + v w)^{-1} = (u - v w)/(u^2 + v^2)
        p = self.p
        d = (self.u * self.u + self.v * self.v) % p
        if d == 0:
            raise ZeroDivisionError("F2 inversion of zero")
        di = pow(d, p - 2, p)
        return F2.make(self.u * di, -self.v * di, p)

    def __pow__(self, n: int):
        if n < 0:
            return self.inv() ** (-n)
        result = F2.make(1, 0, self.p)
        base = self
        while n > 0:
            if n & 1:
                result = result * base
            base = base * base
            n >>= 1
        return result

    def __eq__(self, other):
        if not isinstance(other, F2):
            other = F2.make(other, 0, self.p)
        return self.u == other.u and self.v == other.v

    def __hash__(self):
        return hash((self.u, self.v, self.p))

    def __repr__(self):
        return f"({self.u},{self.v})"


# ---------------------------------------------------------------------------
# Elliptic-curve point arithmetic over F_{p^2}, short Weierstrass
#     E: y^2 = x^3 + a*x + b
# Points are (x, y) with x,y in F2, or None for the point at infinity.
# ---------------------------------------------------------------------------

def e_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 == y2:
            if y1 == F2.make(0, 0, p):
                return None  # tangent is vertical
            m = (F2.make(3, 0, p) * x1 * x1 + F2.make(a, 0, p)) / (F2.make(2, 0, p) * y1)
        else:
            return None  # vertical chord
    else:
        m = (y2 - y1) / (x2 - x1)
    x3 = m * m - x1 - x2
    y3 = m * (x1 - x3) - y1
    return (x3, y3)


def e_double(P, a: int, p: int):
    return e_add(P, P, a, p)


def e_mul(P, n: int, a: int, p: int):
    """Unreduced scalar multiplication (no modulo-n reduction inside)."""
    if P is None:
        return None
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = e_add(R, Q, a, p)
        Q = e_double(Q, a, p)
        n >>= 1
    return R


def line_value(A, B, T, a: int, p: int):
    """Value at T of the line through A and B (tangent if A == B).

    Returns None if any point is the point at infinity.  Vertical lines are
    represented by x_T - x_A.
    """
    if A is None or B is None or T is None:
        return None
    x1, y1 = A
    x2, y2 = B
    xt, yt = T
    if x1 != x2:
        m = (y2 - y1) / (x2 - x1)
        return m * (xt - x1) - (yt - y1)
    # x1 == x2
    if y1 == y2:
        if y1 == F2.make(0, 0, p):
            # tangent at a 2-torsion point is vertical
            return xt - x1
        # tangent at A == B
        m = (F2.make(3, 0, p) * x1 * x1 + F2.make(a, 0, p)) / (F2.make(2, 0, p) * y1)
        return m * (xt - x1) - (yt - y1)
    else:
        # vertical chord through A and -A
        return xt - x1


def miller_tate(P, T, r: int, a: int, p: int) -> F2:
    """Miller function f_P(T) for the Tate pairing.

    This computes the numerator product of the standard Miller loop for the
    divisor rP - rO.  For embedding degree k = 2 the omitted vertical
    denominators x_T - x_{R+-+P} lie in F_p and are annihilated by the final
    exponent (p^2 - 1)/r = (p-1)(p+1)/r; hence the returned value gives the
    correct reduced Tate pairing after exponentiation.
    """
    f = F2.make(1, 0, p)
    R = P
    bits = bin(r)[2:]
    for i in range(1, len(bits)):
        # doubling step: tangent at R evaluated at T
        f = f * f * line_value(R, R, T, a, p)
        R = e_double(R, a, p)
        if bits[i] == "1":
            # addition step: line through R and P evaluated at T
            f = f * line_value(R, P, T, a, p)
            R = e_add(R, P, a, p)
    return f


def distortion(Q, p: int):
    """D(x,y) = (-x, i*y) with i = (0,1), i^2 = -1."""
    x, y = Q
    neg_x = F2.make(-x.u, 0, p)
    i_y = F2.make(0, y.u, p)
    return (neg_x, i_y)


def tate_pairing(P, Q, r: int, a: int, p: int) -> F2:
    """Reduced Tate pairing e_r(P, D(Q)) = f_P(D(Q))^((p^2-1)/r).

    P and Q are affine F_p points (integer coordinates); they are embedded in
    F_{p^2} as (x, 0), (y, 0).  The distortion map lands in the quadratic
    twist, so the final exponent produces a nontrivial r-th root of unity.
    """
    P2 = (F2.make(P[0], 0, p), F2.make(P[1], 0, p))
    Q2 = (F2.make(Q[0], 0, p), F2.make(Q[1], 0, p))
    T = distortion(Q2, p)
    f = miller_tate(P2, T, r, a, p)
    return f ** ((p * p - 1) // r)


def dlog_bsgs(base: F2, target: F2, order: int) -> Optional[int]:
    """Discrete log base^? = target in a cyclic group of prime order `order`.

    Generic baby-step giant-step; blind to the secret scalar.
    """
    if target == F2.make(1, 0, base.p):
        return 0
    m = math.isqrt(order) + 1
    baby = {}
    cur = F2.make(1, 0, base.p)
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = cur * base
    # base^{-m} = base^{order - (m mod order)} since base^order = 1
    factor = base ** (order - (m % order))
    cur = target
    for i in range(m + 1):
        if cur in baby:
            n = baby[cur] + i * m
            if n < order and pow_base_n(base, n) == target:
                return n
        cur = cur * factor
    return None


def pow_base_n(base: F2, n: int) -> F2:
    return base ** n


# ---------------------------------------------------------------------------
# Prime-field helpers
# ---------------------------------------------------------------------------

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


def factorize(n: int) -> dict:
    """Exact factorization by trial division (n is small here)."""
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def order_mod(p: int, r: int) -> int:
    """Exact ord_r(p), assuming gcd(p,r)=1 and r prime."""
    if p % r == 0:
        raise ValueError("ord_r(p) undefined: r divides p")
    k = r - 1
    for q in factorize(r - 1):
        while k % q == 0 and pow(p, k // q, r) == 1:
            k //= q
    return k


def sqrt_mod(n: int, p: int) -> Optional[int]:
    """Square root modulo an odd prime, or None."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if r * r % p == n else None
    # Tonelli-Shanks
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def find_point(p: int, a: int, b: int,
               legendre: Optional[bytearray] = None) -> Optional[Tuple[int, int]]:
    """Return a non-identity F_p-rational point, or None."""
    if legendre is None:
        legendre = bytearray(p)
        for i in range(1, p):
            legendre[(i * i) % p] = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue  # 2-torsion; irrelevant for odd prime order
        if legendre[rhs]:
            y = sqrt_mod(rhs, p)
            if y is not None:
                return (x, y)
    return None


def _polymul_mod(u, v, a: int, b: int, p: int):
    """Multiply two degree-<=2 polynomials over F_p and reduce modulo
    x^3 + a*x + b (monic).  Inputs/outputs are (c0, c1, c2)."""
    tmp = [0, 0, 0, 0, 0]
    for i in range(3):
        ui = u[i]
        if ui == 0:
            continue
        for j in range(3):
            tmp[i + j] = (tmp[i + j] + ui * v[j]) % p
    # x^3 = -a*x - b, x^4 = -a*x^2 - b*x
    c0 = (tmp[0] - b * tmp[3]) % p
    c1 = (tmp[1] - a * tmp[3] - b * tmp[4]) % p
    c2 = (tmp[2] - a * tmp[4]) % p
    return (c0, c1, c2)


def _polypow_mod_x(exp: int, a: int, b: int, p: int):
    """Return x^exp mod (x^3 + a*x + b) as a degree-<=2 coefficient tuple."""
    result = (1, 0, 0)  # 1
    base = (0, 1, 0)   # x
    while exp > 0:
        if exp & 1:
            result = _polymul_mod(result, base, a, b, p)
        base = _polymul_mod(base, base, a, b, p)
        exp >>= 1
    return result


def _poly_gcd_deg(u, v, p: int) -> int:
    """Degree of gcd of two polynomials over F_p (coefficient tuples)."""
    def trim(poly):
        while len(poly) > 1 and poly[-1] % p == 0:
            poly = poly[:-1]
        return poly

    u = list(trim(u))
    v = list(trim(v))
    while not (len(v) == 1 and v[0] % p == 0):
        # divide u by v, return remainder
        rem = u[:]
        dv = len(v) - 1
        inv_lead = pow(v[-1], p - 2, p)
        while len(rem) >= len(v) and not (len(rem) == 1 and rem[0] % p == 0):
            coeff = (rem[-1] * inv_lead) % p
            shift = len(rem) - len(v)
            for i in range(len(v)):
                rem[shift + i] = (rem[shift + i] - coeff * v[i]) % p
            while len(rem) > 1 and rem[-1] % p == 0:
                rem.pop()
        u, v = v, rem
    return len(u) - 1


def cubic_has_root(p: int, a: int, b: int) -> bool:
    """True iff x^3 + a*x + b has a root in F_p.

    If it has a root, #E(F_p) is even (the cubic has 1 or 3 roots), so the
    group order cannot be an odd prime.  This cheap test avoids most full
    Legendre-sum point counts during curve sampling.
    """
    xp = _polypow_mod_x(p, a, b, p)
    # x^p - x, degree <= 2
    g = (xp[0], (xp[1] - 1) % p, xp[2])
    if len(g) == 3 and g[2] % p == 0:
        g = g[:2]
    if len(g) == 2 and g[1] % p == 0:
        g = (g[0],)
    return _poly_gcd_deg(g, (b % p, a % p, 0, 1), p) > 0


def count_points(p: int, a: int, b: int, legendre: bytearray) -> int:
    """Exact #E(F_p) by Legendre summation.

    `legendre` is a precomputed bytearray with legendre[v] = 1 for
    nonzero quadratic residues and 0 otherwise (including v = 0).
    """
    n = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            n += 1
        elif legendre[rhs]:
            n += 2
    return n


def j_invariant(p: int, a: int, b: int) -> int:
    delta = (4 * a * a * a + 27 * b * b) % p
    if delta == 0:
        raise ValueError("singular curve")
    return (1728 * 4 * a * a * a * pow(delta, p - 2, p)) % p


def generate_census(p: int, count: int, seed: int):
    """Deterministically generate `count` distinct prime-order curves."""
    rng = random.Random(seed)
    legendre = bytearray(p)
    for i in range(1, p):
        legendre[(i * i) % p] = 1
    seen_j = set()
    curves = []
    attempts = 0
    max_attempts = count * 20000
    while len(curves) < count and attempts < max_attempts:
        attempts += 1
        a = rng.randrange(p)
        b = rng.randrange(p)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        if cubic_has_root(p, a, b):
            # Even group order; cannot be an odd prime.  Cheap pre-filter.
            continue
        N = count_points(p, a, b, legendre)
        if N == p:  # anomalous: ord_r(p) undefined
            continue
        if not is_prime(N):
            continue
        j = j_invariant(p, a, b)
        if j in seen_j:
            continue
        P = find_point(p, a, b, legendre)
        if P is None:
            continue
        # Unreduced order verification: no N %= r inside the scalar multiplication.
        if e_mul_affine(P, N, a, p) is not None:
            continue
        seen_j.add(j)
        curves.append({"p": p, "a": a, "b": b, "r": N, "j": j, "P": P})
    if len(curves) < count:
        raise RuntimeError(f"only generated {len(curves)} curves for p={p}")
    return curves


def e_mul_affine(P, n: int, a: int, p: int):
    """Unreduced scalar multiplication in affine coordinates (F_p)."""
    if P is None:
        return None
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = affine_add(R, Q, a, p)
        Q = affine_double(Q, a, p)
        n >>= 1
    return R


def affine_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 == y2:
            if y1 == 0:
                return None
            m = ((3 * x1 * x1 + a) * pow(2 * y1, p - 2, p)) % p
        else:
            return None
    else:
        m = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def affine_double(P, a: int, p: int):
    return affine_add(P, P, a, p)


# ---------------------------------------------------------------------------
# Statistics
# ---------------------------------------------------------------------------

def median(values):
    s = sorted(values)
    n = len(s)
    if n == 0:
        return None
    if n % 2 == 1:
        return s[n // 2]
    return (s[n // 2 - 1] + s[n // 2]) / 2.0


def summarize(rows):
    ks = [r["k"] for r in rows]
    ratios = [r["k"] / (r["r"] - 1) for r in rows]
    small = sum(1 for r in rows if r["k"] <= 20)
    large = sum(1 for r in rows if r["k"] * 10 >= r["r"])
    min_r = min(r["r"] for r in rows)
    med_r = median([r["r"] for r in rows])
    bound = 20 * 21 / (2 * (med_r - 1)) if med_r else None
    return {
        "n": len(rows),
        "min_k": min(ks),
        "median_k": median(ks),
        "median_k_over_r_minus_1": median(ratios),
        "small_k_le_20": small,
        "small_k_fraction": small / len(rows),
        "large_k_ge_r_over_10": large,
        "large_k_fraction": large / len(rows),
        "median_r": med_r,
        "min_r": min_r,
        "bk_bound_fraction_B20": bound,
        "bk_bound_pass": (bound is None) or (small / len(rows) <= bound),
    }


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------

CENSUS_PRIMES = [1009, 2003, 4001, 8009, 16001]
CURVES_PER_PRIME = 100
MOV_P = 2003
MOV_A = 1
MOV_B = 0
MOV_R = 167
MOV_INSTANCES = 20
SEED = 9321


def main():
    # ---- census ---------------------------------------------------------
    per_prime_rows = {}
    all_rows = []
    for idx, p in enumerate(CENSUS_PRIMES):
        curves = generate_census(p, CURVES_PER_PRIME, SEED + 1000 * idx)
        rows = []
        for c in curves:
            k = order_mod(p, c["r"])
            rows.append({
                "p": p,
                "a": c["a"],
                "b": c["b"],
                "r": c["r"],
                "j": c["j"],
                "k": k,
                "P": c["P"],
            })
        per_prime_rows[str(p)] = rows
        all_rows.extend(rows)

    aggregate = summarize(all_rows)
    per_prime_stats = {str(p): summarize(per_prime_rows[str(p)]) for p in CENSUS_PRIMES}

    # ---- MOV / k=2 contrast ---------------------------------------------
    p = MOV_P
    a = MOV_A
    b = MOV_B
    legendre = bytearray(p)
    for i in range(1, p):
        legendre[(i * i) % p] = 1
    order = count_points(p, a, b, legendre)
    if order != p + 1:
        raise RuntimeError(f"unexpected MOV curve order: {order}")
    if not is_prime(MOV_R) or order % MOV_R != 0:
        raise RuntimeError("MOV r is not a prime divisor of #E")
    k_mov = order_mod(p, MOV_R)
    if k_mov != 2:
        raise RuntimeError(f"MOV embedding degree is {k_mov}, expected 2")

    # Find a point P of exact order MOV_R.
    cofactor = order // MOV_R
    P = None
    # deterministic scan for a point, then multiply by the cofactor
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        Q = (x, y)
        cand = e_mul_affine(Q, cofactor, a, p)
        if cand is not None and e_mul_affine(cand, MOV_R, a, p) is None:
            P = cand
            break
    if P is None:
        raise RuntimeError("no point of order MOV_R found")

    # Base pairing value and bilinearity checks.
    base = tate_pairing(P, P, MOV_R, a, p)
    if base == F2.make(1, 0, p):
        raise RuntimeError("base pairing value is trivial")
    if base ** MOV_R != F2.make(1, 0, p):
        raise RuntimeError("base pairing value is not an r-th root of unity")

    bil_tests = 0
    bil_ok = True
    rng = random.Random(SEED + 777)
    for _ in range(12):
        aa = rng.randrange(1, MOV_R)
        bb = rng.randrange(1, MOV_R)
        lhs1 = tate_pairing(P, e_mul_affine(P, bb, a, p), MOV_R, a, p)
        rhs1 = base ** bb
        if lhs1 != rhs1:
            bil_ok = False
            break
        lhs2 = tate_pairing(e_mul_affine(P, aa, a, p), P, MOV_R, a, p)
        rhs2 = base ** aa
        if lhs2 != rhs2:
            bil_ok = False
            break
        bil_tests += 1
    if bil_tests == 0:
        bil_ok = False

    # 20/20 DLP transfers via the pairing.
    solved = 0
    violations = 0
    instances = []
    rng2 = random.Random(SEED + 3000)
    for idx in range(MOV_INSTANCES):
        n = rng2.randrange(1, MOV_R)
        Q = e_mul_affine(P, n, a, p)
        target = tate_pairing(P, Q, MOV_R, a, p)
        if target == F2.make(0, 0, p):
            violations += 1
            instances.append({"n": n, "recovered": None, "ok": False})
            continue
        recovered = dlog_bsgs(base, target, MOV_R)
        ok = (
            recovered is not None
            and recovered == n
            and e_mul_affine(P, recovered, a, p) == Q
        )
        if ok:
            solved += 1
        else:
            violations += 1
        instances.append({"n": n, "recovered": recovered, "ok": ok})

    mov_ok = bool(bil_ok and solved == MOV_INSTANCES and violations == 0)

    result = {
        "ok": bool(
            all(s["n"] == CURVES_PER_PRIME for s in per_prime_stats.values())
            and all(s["bk_bound_pass"] for s in per_prime_stats.values())
            and aggregate["n"] == 500
            and mov_ok
        ),
        "task": "T-9321",
        "seed": SEED,
        "census_curves": len(all_rows),
        "census_p1009": len(per_prime_rows["1009"]),
        "census_p2003": len(per_prime_rows["2003"]),
        "census_p4001": len(per_prime_rows["4001"]),
        "census_p8009": len(per_prime_rows["8009"]),
        "census_p16001": len(per_prime_rows["16001"]),
        "min_k": aggregate["min_k"],
        "median_k": aggregate["median_k"],
        "median_k_over_r_minus_1": aggregate["median_k_over_r_minus_1"],
        "small_k_le_20": aggregate["small_k_le_20"],
        "small_k_fraction": aggregate["small_k_fraction"],
        "large_k_ge_r_over_10": aggregate["large_k_ge_r_over_10"],
        "large_k_fraction": aggregate["large_k_fraction"],
        "bk_bound_fraction_B20": aggregate["bk_bound_fraction_B20"],
        "bk_bound_pass": aggregate["bk_bound_pass"],
        "mov_solved": solved,
        "mov_instances": MOV_INSTANCES,
        "mov_bilinearity": bil_ok,
        "mov_violations": violations,
    }

    # Flatten per-prime statistics to the top level so the emitted JSON is a
    # single flat dictionary (no nested result objects, no timings).
    for prime in CENSUS_PRIMES:
        stats = per_prime_stats[str(prime)]
        prefix = f"p{prime}"
        for key, value in stats.items():
            result[f"{prefix}_{key}"] = value

    result["mov_curve"] = "y^2 = x^3 + x"
    result["mov_p"] = p
    result["mov_a"] = a
    result["mov_b"] = b
    result["mov_order"] = order
    result["mov_r"] = MOV_R
    result["mov_embedding_degree"] = k_mov
    result["mov_supersingular"] = order == p + 1
    result["mov_distortion_map"] = "D(x,y)=(-x,i*y), i^2=-1"
    result["mov_bilinearity_tests"] = bil_tests
    result["mov_base_is_trivial"] = base == F2.make(1, 0, p)
    result["mov_base_is_rth_root"] = base ** MOV_R == F2.make(1, 0, p)
    result["violations"] = 0 if (len(all_rows) == 500 and mov_ok) else 1

    out = json.dumps(result, sort_keys=True)
    print("T-9321 deterministic embedding-degree census and k=2 MOV contrast")
    print("ECDLP_RESULT_JSON: " + out)
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
