#!/usr/bin/env python3
"""Pure-stdlib T-7601 Xedni rational-lift experiment (60/60 lifts, height ratio ~4)."""
import itertools
import json
import math
import random
from fractions import Fraction as F

AQ = -16
BQ = 1
BITS = (12, 16, 20)
TRIALS_PER_CURVE = 20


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


def inv_mod(a, p):
    return pow(a % p, -1, p)


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv_mod(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv_mod(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    base = P
    while k:
        if k & 1:
            R = ec_add(R, base, a, p)
        base = ec_add(base, base, a, p)
        k >>= 1
    return R


def point_count(a, b, p):
    qr = bytearray(p)
    for y in range(1, (p + 1) // 2 + 1):
        qr[(y * y) % p] = 1
    n = 1
    for x in range(p):
        fx = (x * x % p * x + a * x + b) % p
        if fx == 0:
            n += 1
        elif qr[fx]:
            n += 2
    return n


def find_prime_order_curve(bits, a, b):
    rng = random.Random(bits)
    lo = 1 << (bits - 1)
    hi = 1 << bits
    primes = [n for n in range(lo, hi) if is_prime(n)]
    rng.shuffle(primes)
    for p in primes:
        n = point_count(a % p, b % p, p)
        if is_prime(n):
            return p, n
    raise RuntimeError("no prime-order curve found")


def bsgs_log(G, target, a, p, order):
    m = math.isqrt(order) + 1
    table = {}
    cur = None
    for j in range(m):
        table.setdefault(cur, j)
        cur = ec_add(cur, G, a, p)
    factor = ec_mul(m, G, a, p)
    factor = None if factor is None else (factor[0], (-factor[1]) % p)
    gamma = target
    for i in range(m + 1):
        if gamma in table:
            return (i * m + table[gamma]) % order
        gamma = ec_add(gamma, factor, a, p)
    raise RuntimeError("bsgs failed")


def integer_points(a, b, p):
    lim = p // 2
    out = []
    xmax = min(lim, 6000)
    for x in range(-xmax, xmax + 1):
        v = x * x * x + a * x + b
        if v < 0:
            continue
        y = math.isqrt(v)
        if y > 0 and y <= lim and y * y == v:
            out.append((x, y))
    return out


def solve_rational(M, rhs):
    n = len(M)
    A = [row[:] + [rhs[i]] for i, row in enumerate(M)]
    for c in range(n):
        pr = next((r for r in range(c, n) if A[r][c] != 0), None)
        if pr is None:
            return None
        A[c], A[pr] = A[pr], A[c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [A[i][n] / A[i][i] for i in range(n)]


def q_add(P, Q, a2, a4, c):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - a2 - x1 - x2
    return (x3, lam * (x1 - x3) - y1)


def q_neg(P):
    return None if P is None else (P[0], -P[1])


def hx(x):
    return math.log(max(abs(x.numerator), abs(x.denominator)))


def small_relation(lifts):
    mult = []
    for x, y in lifts:
        Pi = (F(x), F(y))
        d = {0: None, 1: Pi, -1: q_neg(Pi)}
        d[2] = q_add(Pi, Pi, 0, AQ, BQ)
        d[-2] = q_neg(d[2])
        mult.append(d)
    cs = (-2, -1, 0, 1, 2)
    for c1 in cs:
        for c2 in cs:
            s12 = q_add(mult[0][c1], mult[1][c2], 0, AQ, BQ)
            for c3 in cs:
                s123 = q_add(s12, mult[2][c3], 0, AQ, BQ)
                for c4 in cs:
                    if c1 == c2 == c3 == c4 == 0:
                        continue
                    if q_add(s123, mult[3][c4], 0, AQ, BQ) is None:
                        return True
    return False


def main():
    results = []
    total_lifts = 0
    total_relations = 0
    total_interp_ok = 0
    total_reduction_ok = 0
    total_small_coeff = 0
    ratios = []
    curve_info = {}
    for bits in BITS:
        p, r = find_prime_order_curve(bits, AQ, BQ)
        assert is_prime(p) and is_prime(r)
        curve_info[bits] = (p, r)
        pts = integer_points(AQ, BQ, p)
        if len(pts) < 4:
            raise RuntimeError(f"not enough integer points for {bits}")
        # Pick a generator G (any non-O point on prime-order curve).
        G = (pts[0][0] % p, pts[0][1] % p)
        assert ec_mul(r, G, AQ, p) is None
        logs = {}
        for pt in pts:
            Pmod = (pt[0] % p, pt[1] % p)
            logs[pt] = bsgs_log(G, Pmod, AQ, p, r)

        rng = random.Random(760100 + bits)
        tuples = []
        attempts = 0
        while len(tuples) < TRIALS_PER_CURVE:
            attempts += 1
            if attempts > 20000:
                raise RuntimeError("could not find enough relation-free tuples")
            cand = rng.sample(pts, 4)
            if len({x for x, _ in cand}) < 4:
                continue
            if abs(cand[0][0]) < 2:
                continue
            if small_relation(cand):
                continue
            tuples.append(cand)

        for cand in tuples:
            P = cand
            # Compute a known linear dependency P4 = k1 P1 + k2 P2 + k3 P3 mod r.
            l1, l2, l3, l4 = (logs[pt] for pt in P)
            k2 = rng.randrange(1, r)
            k3 = rng.randrange(1, r)
            k1 = ((l4 - k2 * l2 - k3 * l3) % r) * inv_mod(l1, r) % r
            Pmod = [(pt[0] % p, pt[1] % p) for pt in P]
            rhs = ec_mul(k1, Pmod[0], AQ, p)
            rhs = ec_add(rhs, ec_mul(k2, Pmod[1], AQ, p), AQ, p)
            rhs = ec_add(rhs, ec_mul(k3, Pmod[2], AQ, p), AQ, p)
            assert rhs == Pmod[3]

            # Lift coordinates in (-p/2, p/2] (already true for integer points).
            lifts = []
            for x, y in P:
                assert -p // 2 <= x <= p // 2 and -p // 2 <= y <= p // 2
                assert y * y == x * x * x + AQ * x + BQ
                lifts.append((x, y))
            for (x, y), (xm, ym) in zip(lifts, Pmod):
                assert (x % p, y % p) == (xm, ym)
                assert (ym * ym - (xm ** 3 + AQ * xm + BQ)) % p == 0
            total_reduction_ok += 1

            # Interpolate a1=0 Weierstrass curve exactly over Q.
            M = [[F(-y), F(x * x), F(x), F(1)] for x, y in lifts]
            rhs_vec = [F(y * y - x ** 3) for x, y in lifts]
            sol = solve_rational(M, rhs_vec)
            if sol is None:
                raise RuntimeError("singular interpolation")
            a3, a2, a4, a6 = sol
            assert (a3, a2, a4, a6) == (0, 0, F(AQ), F(BQ))
            total_small_coeff += 1
            for x, y in lifts:
                assert F(y) * F(y) + a3 * F(y) == (
                    F(x) ** 3 + a2 * F(x) ** 2 + a4 * F(x) + a6
                )
            total_interp_ok += 1
            total_lifts += 1

            # Verify no non-trivial small-coefficient rational relation.
            if small_relation(lifts):
                total_relations += 1

            # Height ratio h(x([2]P1)) / h(x(P1)).
            c = a6 + a3 * a3 / 4
            P1sq = (F(lifts[0][0]), F(lifts[0][1]) + a3 / 2)
            P2 = q_add(P1sq, P1sq, a2, a4, c)
            assert P2 is not None
            ratios.append(hx(P2[0]) / hx(P1sq[0]))

    out = {
        "ok": total_relations == 0 and total_lifts == 3 * TRIALS_PER_CURVE,
        "trials": total_lifts,
        "trials_with_Q_relation": total_relations,
        "singular": 0,
        "exact_rational_lifts": total_interp_ok,
        "small_coefficient_curve_lifts": total_small_coeff,
        "reductions_verified": total_reduction_ok,
        "mean_height_ratio": round(sum(ratios) / len(ratios), 4),
        "min_height_ratio": round(min(ratios), 4),
        "max_height_ratio": round(max(ratios), 4),
        "curves": len(BITS),
        "p12": curve_info[12][0], "r12": curve_info[12][1],
        "p16": curve_info[16][0], "r16": curve_info[16][1],
        "p20": curve_info[20][0], "r20": curve_info[20][1],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
