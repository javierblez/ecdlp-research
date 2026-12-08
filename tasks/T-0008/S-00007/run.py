#!/usr/bin/env python3
"""Reproducible experiment for T-0008:
Exact p-adic formal-group logarithm (Smart's attack) on anomalous curves (#E = p)
and empirical measurement of the Frobenius-lift obstruction on non-anomalous curves (#E != p).
Standard library Python 3 only. Deterministic for any fixed --seed.
"""
from __future__ import annotations

import argparse
import json
import random
from fractions import Fraction
from typing import Optional, Tuple

Point = Optional[Tuple[int, int]]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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


def legendre(n: int, p: int) -> int:
    return pow(n % p, (p - 1) // 2, p)


def sqrt_mod(n: int, p: int) -> int:
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, temp = 1, (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def curve_order_small(a: int, b: int, p: int) -> int:
    tot = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            tot += 1
        elif legendre(rhs, p) == 1:
            tot += 2
    return tot


def ec_add(P: Point, Q: Point, a: int, p: int) -> Point:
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


def ec_mul(k: int, P: Point, a: int, p: int) -> Point:
    R: Point = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


# Minimal exact p-adic number Qp = p^v * (u mod p^prec) for Smart's attack!
class Qp:
    __slots__ = ("v", "u", "p", "prec")

    def __init__(self, val: int, p: int, prec: int = 4, v: int = 0):
        self.p = p
        self.prec = prec
        if val == 0:
            self.v = prec + 20
            self.u = 0
            return
        while val % p == 0:
            val //= p
            v += 1
        self.v = v
        self.u = val % (p ** prec)

    @property
    def is_zero(self) -> bool:
        return self.u == 0

    def __neg__(self) -> "Qp":
        if self.is_zero:
            return self
        return Qp((-self.u) % (self.p ** self.prec), self.p, self.prec, self.v)

    def __add__(self, o: "Qp") -> "Qp":
        if self.is_zero:
            return o
        if o.is_zero:
            return self
        p, prec = self.p, self.prec
        if self.v > o.v:
            self, o = o, self
        diff = o.v - self.v
        if diff >= prec:
            return self
        return Qp(self.u + o.u * (p ** diff), p, prec, self.v)

    def __sub__(self, o: "Qp") -> "Qp":
        return self + (-o)

    def __mul__(self, o: "Qp") -> "Qp":
        if self.is_zero or o.is_zero:
            return Qp(0, self.p, self.prec)
        return Qp((self.u * o.u) % (self.p ** self.prec), self.p, self.prec, self.v + o.v)

    def inv(self) -> "Qp":
        if self.is_zero:
            raise ZeroDivisionError
        return Qp(pow(self.u, -1, self.p ** self.prec), self.p, self.prec, -self.v)

    def __truediv__(self, o: "Qp") -> "Qp":
        return self * o.inv()


def qp_double(P: Optional[Tuple[Qp, Qp]], a: Qp, p: int, prec: int) -> Optional[Tuple[Qp, Qp]]:
    if P is None:
        return None
    x1, y1 = P
    if y1.is_zero or y1.v >= prec:
        return None
    lam = (Qp(3, p, prec) * x1 * x1 + a) / (Qp(2, p, prec) * y1)
    x3 = lam * lam - x1 - x1
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def qp_add(P: Optional[Tuple[Qp, Qp]], Q: Optional[Tuple[Qp, Qp]], a: Qp, p: int, prec: int) -> Optional[Tuple[Qp, Qp]]:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    dx = x2 - x1
    if dx.is_zero or dx.v >= prec:
        if (y1 + y2).is_zero or (y1 + y2).v >= prec:
            return None
        return qp_double(P, a, p, prec)
    lam = (y2 - y1) / dx
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def qp_mul(k: int, P: Tuple[Qp, Qp], a: Qp, p: int, prec: int) -> Optional[Tuple[Qp, Qp]]:
    R: Optional[Tuple[Qp, Qp]] = None
    Q: Optional[Tuple[Qp, Qp]] = P
    while k > 0:
        if k & 1:
            R = qp_add(R, Q, a, p, prec)
        Q = qp_double(Q, a, p, prec)
        k >>= 1
    return R


def lift_point_qp(P: Tuple[int, int], a_l: int, b_l: int, p: int, prec: int) -> Tuple[Qp, Qp]:
    x, y = P
    mod = p
    for _ in range(1, prec):
        next_mod = mod * p
        res = (y * y - (x * x * x + a_l * x + b_l)) % next_mod
        dy = (-(res // mod) * pow((2 * y) % p, -1, p)) % p
        y = (y + dy * mod) % next_mod
        mod = next_mod
    return (Qp(x, p, prec), Qp(y, p, prec))


def formal_log_mod_p(R: Optional[Tuple[Qp, Qp]], p: int) -> Optional[int]:
    """For R in E_1(Q_p), t = -x/y has v_p(t) >= 1. Return (t / p) mod p."""
    if R is None:
        return None
    t = (-R[0]) / R[1]
    if t.is_zero:
        return 0
    if t.v < 1:
        return None
    if t.v > 1:
        return 0
    return t.u % p


def smart_attack(P: Tuple[int, int], Q: Tuple[int, int], a: int, b: int, p: int, rng: random.Random) -> Optional[int]:
    prec = 4
    for _ in range(8):
        a_l = a + rng.randrange(1, p) * p
        b_l = b + rng.randrange(1, p) * p
        a_qp = Qp(a_l, p, prec)
        P_l = lift_point_qp(P, a_l, b_l, p, prec)
        Q_l = lift_point_qp(Q, a_l, b_l, p, prec)
        pP = qp_mul(p, P_l, a_qp, p, prec)
        pQ = qp_mul(p, Q_l, a_qp, p, prec)
        lp = formal_log_mod_p(pP, p)
        lq = formal_log_mod_p(pQ, p)
        if lp is not None and lq is not None and lp != 0:
            return (lq * pow(lp, -1, p)) % p
    return None


def find_point(a: int, b: int, p: int, rng: random.Random) -> Tuple[int, int]:
    while True:
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        if rhs != 0 and legendre(rhs, p) == 1:
            return (x, sqrt_mod(rhs, p))


def run_experiment(seed: int) -> dict:
    rng = random.Random(seed)
    anomalous_tested = 0
    anomalous_solved = 0
    for p in range(101, 4000, 2):
        if not is_prime(p):
            continue
        found_curve = None
        for _ in range(40):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            if curve_order_small(a, b, p) == p:
                found_curve = (a, b)
                break
        if found_curve:
            a, b = found_curve
            P = find_point(a, b, p, rng)
            for _ in range(5):
                secret = rng.randrange(1, p)
                Q = ec_mul(secret, P, a, p)
                assert Q is not None
                anomalous_tested += 1
                rec = smart_attack(P, Q, a, b, p, rng)
                if rec is not None and ec_mul(rec, P, a, p) == Q:
                    anomalous_solved += 1
        if anomalous_tested >= 30:
            break

    non_anom_tested = 0
    p_lands_in_E1 = 0
    r_lift_recovers_k = 0
    r_lift_depends_on_lift = 0
    prec = 4
    for p in range(503, 2500, 2):
        if not is_prime(p):
            continue
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        r = curve_order_small(a, b, p)
        if r == p or not is_prime(r):
            continue
        P = find_point(a, b, p, rng)
        secret = rng.randrange(2, r - 1)
        Q = ec_mul(secret, P, a, p)
        assert Q is not None
        non_anom_tested += 1
        ratios = []
        for _ in range(2):
            a_l = a + rng.randrange(1, p) * p
            b_l = b + rng.randrange(1, p) * p
            a_qp = Qp(a_l, p, prec)
            P_l = lift_point_qp(P, a_l, b_l, p, prec)
            Q_l = lift_point_qp(Q, a_l, b_l, p, prec)
            pP = qp_mul(p, P_l, a_qp, p, prec)
            if formal_log_mod_p(pP, p) is not None:
                p_lands_in_E1 += 1
            rP = qp_mul(r, P_l, a_qp, p, prec)
            rQ = qp_mul(r, Q_l, a_qp, p, prec)
            lp = formal_log_mod_p(rP, p)
            lq = formal_log_mod_p(rQ, p)
            if lp is not None and lq is not None and lp != 0:
                ratios.append((lq * pow(lp, -1, p)) % p)
        if len(ratios) == 2 and ratios[0] != ratios[1]:
            r_lift_depends_on_lift += 1
        if any(val == secret % p for val in ratios):
            r_lift_recovers_k += 1
        if non_anom_tested >= 25:
            break

    return {
        "seed": seed,
        "anomalous_tested": anomalous_tested,
        "anomalous_solved": anomalous_solved,
        "anomalous_success_rate": round(anomalous_solved / max(1, anomalous_tested), 4),
        "non_anomalous_tested": non_anom_tested,
        "non_anomalous_p_in_E1_count": p_lands_in_E1,
        "non_anomalous_r_lift_lift_dependent": r_lift_depends_on_lift,
        "non_anomalous_r_lift_matches_secret_mod_p": r_lift_recovers_k,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=202)
    args = ap.parse_args()
    print(json.dumps(run_experiment(args.seed), sort_keys=True))


if __name__ == "__main__":
    main()
