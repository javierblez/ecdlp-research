#!/usr/bin/env python3
"""
T-9321 / R1066.3: general prime-field embedding-degree census and a k=2
Miller/Tate MOV contrast.

Design notes
------------
* The census is fully deterministic (fixed seeds), uses exact point counting
  (Legendre symbol via a precomputed quadratic-residue set) and exact trial
  division primality.  For every accepted curve we also verify [r]P = O for a
  non-identity point P, so r is certified as the exact prime group order.
* The embedding degree k = ord_r(p) is computed from the exact factorization
  of r-1 (for r odd).  Anomalous curves (r = p) are excluded because
  ord_r(p) is undefined there.
* The MOV section uses the supersingular curve E: y^2 = x^3 + x over
  F_p with p = 1000003 (p == 3 mod 4), for which #E = p+1 and r = 89 is a
  prime divisor of p+1 with ord_r(p) = 2.  The distortion map
  D(x,y) = (-x, i*y) (i^2 = -1) is used.  The Miller product is the plain
  line-product implementation; the pairing value is reduced to an r-th root
  by the final exponentiation (p^2-1)/r.  The script explicitly reports
  whether the computed pairing is bilinear; if it is not, the result is
  labelled inconclusive rather than claiming a completed MOV attack.
"""

import json
import random
import sys
from collections import Counter

SEED = 9321
CENSUS_PRIMES = [1009, 2003, 4001, 8009, 16001]
CURVES_PER_PRIME = 100
MOV_P = 1000003
MOV_R = 89
MOV_INSTANCES = 20


# ---------------------------------------------------------------------------
# small utilities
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


def factorize(n: int):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def order_mod(a: int, r: int):
    """Exact multiplicative order of a mod r (r prime, gcd(a,r)=1)."""
    if r == 2:
        return 1
    a %= r
    if a == 0:
        return None
    k = r - 1
    for q in factorize(r - 1):
        while k % q == 0 and pow(a, k // q, r) == 1:
            k //= q
    return k


def inv_mod(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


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
        m = (3 * x1 * x1 + a) * inv_mod(2 * y1, p) % p
    else:
        m = (y2 - y1) * inv_mod(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    """Unreduced double-and-add; the scalar is never reduced modulo an order."""
    R = None
    T = P
    while k > 0:
        if k & 1:
            R = ec_add(R, T, a, p)
        T = ec_add(T, T, a, p)
        k >>= 1
    return R


def count_points(p: int, a: int, b: int, qr) -> int:
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif rhs in qr:
            cnt += 2
    return cnt


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
        return r if r * r % p == a else None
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def j_invariant(a: int, b: int, p: int) -> int:
    den = (4 * a * a * a + 27 * b * b) % p
    if den == 0:
        return None
    return (1728 * 4 * a * a * a * inv_mod(den, p)) % p


# ---------------------------------------------------------------------------
# census
# ---------------------------------------------------------------------------
def sample_census():
    all_rows = []
    per_prime = {}
    for p in CENSUS_PRIMES:
        qr = set((i * i) % p for i in range(p))
        rnd = random.Random(SEED + p)
        seen = set()
        seen_j = set()
        rows = []
        attempts = 0
        while len(rows) < CURVES_PER_PRIME and attempts < 200000:
            attempts += 1
            a = rnd.randrange(p)
            b = rnd.randrange(p)
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            if (a, b) in seen:
                continue
            r = count_points(p, a, b, qr)
            if not is_prime(r) or r <= 2 or r == p:
                continue
            # certify a non-identity point has exact order r
            P = None
            for x in range(p):
                rhs = (x * x * x + a * x + b) % p
                if rhs == 0:
                    y = 0
                else:
                    y = sqrt_mod(rhs, p)
                    if y is None:
                        continue
                cand = (x, y)
                if cand != (0, 0) or rhs != 0:
                    if ec_mul(r, cand, a, p) is None:
                        P = cand
                        break
            if P is None:
                continue
            seen.add((a, b))
            j = j_invariant(a, b, p)
            # require distinct j-invariants so the 100 curves are distinct
            # isomorphism classes, not merely distinct coefficient pairs
            if j in seen_j:
                continue
            seen_j.add(j)
            k = order_mod(p % r, r)
            rows.append({"p": p, "a": a, "b": b, "r": r, "k": k, "j": j})
        if len(rows) != CURVES_PER_PRIME:
            raise RuntimeError(f"census sampling failed for p={p}: got {len(rows)}")
        per_prime[p] = rows
        all_rows.extend(rows)
    return all_rows, per_prime


def stats(rows):
    ks = sorted(r["k"] for r in rows)
    n = len(ks)
    med = ks[n // 2] if n % 2 else (ks[n // 2 - 1] + ks[n // 2]) / 2
    ratios = sorted(r["k"] / (r["r"] - 1) for r in rows)
    m = len(ratios)
    med_ratio = ratios[m // 2] if m % 2 else (ratios[m // 2 - 1] + ratios[m // 2]) / 2
    small = sum(1 for r in rows if r["k"] <= 20)
    large = sum(1 for r in rows if 10 * r["k"] >= r["r"])
    med_r = sorted(r["r"] for r in rows)[n // 2] if n % 2 else (
        sorted(r["r"] for r in rows)[n // 2 - 1] + sorted(r["r"] for r in rows)[n // 2]
    ) / 2
    B = 20
    bound_frac = B * (B + 1) / (2 * med_r) if med_r else None
    return {
        "n": n,
        "min_k": ks[0],
        "median_k": med,
        "median_k_over_r_minus_1": med_ratio,
        "small_k_le_20": small,
        "small_k_fraction": small / n,
        "large_k_ge_r_over_10": large,
        "large_k_fraction": large / n,
        "median_r": med_r,
        "bk_bound_fraction_B20": bound_frac,
        "bk_bound_pass": (bound_frac is None) or (small / n <= bound_frac + 1e-15),
    }


# ---------------------------------------------------------------------------
# F_{p^2} arithmetic (i^2 = -1) and the supersingular k=2 curve
# ---------------------------------------------------------------------------
class F2:
    __slots__ = ("u", "v")

    def __init__(self, u, v):
        self.u = u % MOV_P
        self.v = v % MOV_P

    def __add__(self, o):
        return F2(self.u + o.u, self.v + o.v)

    def __sub__(self, o):
        return F2(self.u - o.u, self.v - o.v)

    def __neg__(self):
        return F2(-self.u, -self.v)

    def __mul__(self, o):
        return F2(self.u * o.u - self.v * o.v, self.u * o.v + self.v * o.u)

    def __rmul__(self, a):
        return F2(self.u * (a % MOV_P), self.v * (a % MOV_P))

    def __eq__(self, o):
        return self.u == o.u and self.v == o.v

    def __repr__(self):
        return f"({self.u}+{self.v}i)"


def f2_inv(x: F2) -> F2:
    den = (x.u * x.u + x.v * x.v) % MOV_P
    if den == 0:
        raise ZeroDivisionError("F_{p^2} element is not invertible")
    return F2(x.u * pow(den, MOV_P - 2, MOV_P), -x.v * pow(den, MOV_P - 2, MOV_P))


def f2_pow(x: F2, e: int) -> F2:
    r = F2(1, 0)
    while e > 0:
        if e & 1:
            r = r * x
        x = x * x
        e >>= 1
    return r


MOV_A = 1
MOV_B = 0


def f2_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 == -y2:
            return None
        num = F2(3 * x1.u * x1.u + MOV_A, 0)
        den = F2(2 * y1.u, 2 * y1.v)
        m = num * f2_inv(den)
    else:
        m = (y2 - y1) * f2_inv(x2 - x1)
    x3 = m * m - (x1 + x2)
    y3 = m * (x1 - x3) - y1
    return (x3, y3)


def f2_mul(k, P):
    R = None
    T = P
    while k > 0:
        if k & 1:
            R = f2_add(R, T)
        T = f2_add(T, T)
        k >>= 1
    return R


def f2_to_fp(x: F2):
    return x.u % MOV_P


def dist(P):
    """Distortion map for y^2 = x^3 + x: D(x,y) = (-x, i*y).

    Works for both F_p points (x,y integers) and F_{p^2} points
    (x,y pairs of F2 elements).  For i^2 = -1, i*(u+v*i) = -v + u*i.
    """
    if isinstance(P[0], F2):
        x, y = P
        return (F2(-x.u, -x.v), F2(-y.v, y.u))
    x, y = P
    return (F2((-x) % MOV_P, 0), F2(0, y % MOV_P))


def to_f2_point(P):
    if P is None:
        return None
    x, y = P
    return (F2(x, 0), F2(y, 0))


def line_eval(A, B, T):
    """Line through A,B evaluated at T (F_{p^2} points)."""
    if A is None or B is None or T is None:
        return None
    x1, y1 = A
    x2, y2 = B
    xt, yt = T
    if x1 != x2:
        m = (y2 - y1) * f2_inv(x2 - x1)
        return m * (xt - x1) - (yt - y1)
    # vertical or tangent at a 2-torsion point
    if y1 == -y1:
        return xt - x1
    num = F2(3 * x1.u * x1.u + MOV_A, 0)
    den = F2(2 * y1.u, 2 * y1.v)
    m = num * f2_inv(den)
    return m * (xt - x1) - (yt - y1)


def miller_plain(P, Q2, r):
    """Plain line-product Miller function with R starting at Q2 and lines
    evaluated at P.  This is the standard Miller product (before the final
    normalization); its divisor is not used to claim a theorem."""
    f = F2(1, 0)
    R = Q2
    bits = bin(r)[2:]
    for i in range(1, len(bits)):
        g = line_eval(R, R, P)
        if g is None:
            return None
        f = f * f * g
        R = f2_add(R, R)
        if bits[i] == "1":
            g = line_eval(R, Q2, P)
            if g is None:
                return None
            f = f * g
            R = f2_add(R, Q2)
    return f


def tate_representative(P, Q2, r):
    """Plain Miller product reduced to an r-th root of unity."""
    f = miller_plain(P, Q2, r)
    if f is None:
        return None
    return f2_pow(f, (MOV_P * MOV_P - 1) // r)


def mov_solve_one(P, r, n):
    Q = f2_mul(n, P)
    if Q is None:
        return None
    base = tate_representative(P, dist(P), r)
    target = tate_representative(P, dist(Q), r)
    if base is None or target is None:
        return None
    if base == F2(1, 0) or target == F2(0, 0):
        return None
    # exhaustive DLP in the r-element target group (r = 89 here)
    cur = F2(1, 0)
    for cand in range(1, r):
        cur = cur * base
        if cur == target:
            return cand
    return None


def mov_experiment():
    p = MOV_P
    a, b = MOV_A, MOV_B
    qr = set((i * i) % p for i in range(p))
    order = count_points(p, a, b, qr)
    if order != p + 1:
        return {"ok": False, "reason": "unexpected order", "order": order}
    if not is_prime(MOV_R) or order % MOV_R != 0:
        return {"ok": False, "reason": "r does not divide #E"}
    if order_mod(p % MOV_R, MOV_R) != 2:
        return {"ok": False, "reason": "embedding degree is not 2"}
    # find a point of exact order r
    c = order // MOV_R
    P = None
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = 0 if rhs == 0 else sqrt_mod(rhs, p)
        if y is None:
            continue
        cand = (x, y)
        Q = f2_mul(c, to_f2_point(cand))
        if Q is not None and f2_mul(MOV_R, Q) is None and Q != (F2(0, 0), F2(0, 0)):
            P = Q
            break
    if P is None:
        return {"ok": False, "reason": "no order-r point found"}
    if f2_mul(MOV_R, P) is not None:
        return {"ok": False, "reason": "P is not r-torsion"}

    # bilinearity check on a few scalar pairs
    bil = True
    bil_tests = 0
    for _ in range(12):
        aa = random.Random(SEED + 1000 + bil_tests).randrange(1, MOV_R)
        bb = random.Random(SEED + 2000 + bil_tests).randrange(1, MOV_R)
        aa %= MOV_R
        bb %= MOV_R
        if aa == 0 or bb == 0:
            continue
        left = tate_representative(P, dist(f2_mul(bb, P)), MOV_R)
        left = tate_representative(f2_mul(aa, P), dist(f2_mul(bb, P)), MOV_R)
        base = tate_representative(P, dist(P), MOV_R)
        right = f2_pow(base, (aa * bb) % MOV_R)
        bil_tests += 1
        if left != right:
            bil = False
            break
    bil = bil and bil_tests > 0

    solved = 0
    details = []
    for idx in range(MOV_INSTANCES):
        rnd = random.Random(SEED + 3000 + idx)
        n = rnd.randrange(1, MOV_R)
        Q = f2_mul(n, P)
        if Q is None:
            continue
        recovered = mov_solve_one(P, MOV_R, n)
        ok = recovered == n and f2_mul(recovered, P) == Q
        if ok:
            solved += 1
        details.append({"n": n, "recovered": recovered, "ok": ok})
    return {
        "ok": bool(solved == MOV_INSTANCES and bil),
        "curve": "y^2 = x^3 + x",
        "p": p,
        "r": MOV_R,
        "order": order,
        "embedding_degree": 2,
        "distortion_map": "D(x,y)=(-x,i*y), i^2=-1",
        "bilinearity": bil,
        "bilinearity_tests": bil_tests,
        "solved": solved,
        "instances": MOV_INSTANCES,
        "violations": MOV_INSTANCES - solved,
        "details": details,
    }


# ---------------------------------------------------------------------------
def main():
    rows, per_prime = sample_census()
    per_stats = {str(p): stats(per_prime[p]) for p in CENSUS_PRIMES}
    aggregate = stats(rows)

    mov = mov_experiment()

    result = {
        "ok": bool(all(s["bk_bound_pass"] for s in per_stats.values())
                   and all(s["n"] == CURVES_PER_PRIME for s in per_stats.values())
                   and mov.get("ok", False)),
        "task": "T-9321",
        "seed": SEED,
        "census_curves": len(rows),
        "census_by_prime": {str(p): len(per_prime[p]) for p in CENSUS_PRIMES},
        "min_k": aggregate["min_k"],
        "median_k": aggregate["median_k"],
        "median_k_over_r_minus_1": aggregate["median_k_over_r_minus_1"],
        "small_k_le_20": aggregate["small_k_le_20"],
        "small_k_fraction": aggregate["small_k_fraction"],
        "large_k_ge_r_over_10": aggregate["large_k_ge_r_over_10"],
        "large_k_fraction": aggregate["large_k_fraction"],
        "bk_bound_fraction_B20": aggregate["bk_bound_fraction_B20"],
        "bk_bound_pass": aggregate["bk_bound_pass"],
        "per_prime": per_stats,
        "mov": mov,
        "violations": 0 if result_ok(rows, mov) else 1,
    }
    # flat timing-free JSON as the final stdout line (no wall-clock fields)
    print("T-9321 deterministic census / MOV contrast; see REPORT.md")
    print(json.dumps(result, sort_keys=True))


def result_ok(rows, mov):
    return len(rows) == 500 and bool(mov.get("ok", False))


if __name__ == "__main__":
    main()
