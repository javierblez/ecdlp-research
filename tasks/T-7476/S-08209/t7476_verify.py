#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7476 (Deuring impossibility and MOV k=2).

Confirms no integer solutions of 4p = t^2 + 3u^2 for 25 primes p = 2 mod 3,
and runs a genuine Miller-loop Tate pairing over F_{p^2} with distortion map
psi(x,y) = (omega*x, y), omega^2 + omega + 1 = 0, to solve 10 exact
supersingular j=0 ECDLP instances via MOV transfer.
"""
from __future__ import annotations

import json
import math
import random
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factorint(n: int):
    d = {}
    q = 2
    while q * q <= n:
        while n % q == 0:
            d[q] = d.get(q, 0) + 1
            n //= q
        q += 1 if q == 2 else 2
    if n > 1:
        d[n] = d.get(n, 0) + 1
    return d


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b0 = pow(c, 1 << (m - i - 1), p)
        r, t, c, m = r * b0 % p, t * b0 * b0 % p, b0 * b0 % p, i
    return r


# ----------------------------- F_p (short Weierstrass) -----------------------------
def eadd_fp(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def emul_fp(k: int, P, p: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = eadd_fp(R, Q, p)
        Q = eadd_fp(Q, Q, p)
        k >>= 1
    return R


# ----------------------------- F_{p^2} = F_p[w]/(w^2+w+1) -----------------------------
class Fp2:
    def __init__(self, p: int):
        self.p = p

    def add(self, x, y):
        p = self.p
        return (x[0] + y[0]) % p, (x[1] + y[1]) % p

    def sub(self, x, y):
        p = self.p
        return (x[0] - y[0]) % p, (x[1] - y[1]) % p

    def neg(self, x):
        p = self.p
        return (-x[0]) % p, (-x[1]) % p

    def mul(self, x, y):
        p = self.p
        a, b = x
        c, d = y
        return (a * c - b * d) % p, (a * d + b * c - b * d) % p

    def inv(self, x):
        p = self.p
        a, b = x
        norm = (a * a - a * b + b * b) % p
        assert norm != 0
        ni = pow(norm, -1, p)
        return (a - b) * ni % p, (-b) * ni % p

    def div(self, x, y):
        return self.mul(x, self.inv(y))

    def eq(self, x, y):
        p = self.p
        return x[0] % p == y[0] % p and x[1] % p == y[1] % p

    def pow(self, x, e: int):
        R = (1, 0)
        while e:
            if e & 1:
                R = self.mul(R, x)
            x = self.mul(x, x)
            e >>= 1
        return R


class CurveFp2:
    def __init__(self, p: int, b: int):
        self.p = p
        self.F = Fp2(p)
        self.b = (b % p, 0)
        self.zero = (0, 0)
        self.one = (1, 0)

    def eadd(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        F = self.F
        x1, y1 = P
        x2, y2 = Q
        if F.eq(x1, x2):
            if F.eq(F.add(y1, y2), self.zero):
                return None
            lam = F.div(F.mul((3, 0), F.mul(x1, x1)), F.mul((2, 0), y1))
        else:
            lam = F.div(F.sub(y2, y1), F.sub(x2, x1))
        x3 = F.sub(F.sub(F.mul(lam, lam), x1), x2)
        y3 = F.sub(F.mul(lam, F.sub(x1, x3)), y1)
        return x3, y3

    def emul(self, k: int, P):
        R = None
        Q = P
        while k:
            if k & 1:
                R = self.eadd(R, Q)
            Q = self.eadd(Q, Q)
            k >>= 1
        return R

    def oncurve(self, P):
        if P is None:
            return True
        F = self.F
        x, y = P
        return F.eq(F.mul(y, y), F.add(F.mul(F.mul(x, x), x), self.b))

    def psi(self, P):
        F = self.F
        x, y = P
        return F.mul((0, 1), x), y

    def line(self, U, V, Q):
        F = self.F
        if U is None or V is None:
            return self.one
        xU, yU = U
        xV, yV = V
        xQ, yQ = Q
        if F.eq(xU, xV):
            if F.eq(F.add(yU, yV), self.zero):
                return F.sub(xQ, xU)
            lam = F.div(F.mul((3, 0), F.mul(xU, xU)), F.mul((2, 0), yU))
        else:
            lam = F.div(F.sub(yV, yU), F.sub(xV, xU))
        return F.sub(F.sub(yQ, yU), F.mul(lam, F.sub(xQ, xU)))

    def gfunc(self, U, V, Q):
        F = self.F
        W = self.eadd(U, V)
        l = self.line(U, V, Q)
        if W is None:
            return l
        v = F.sub(Q[0], W[0])
        return F.div(l, v)

    def miller(self, P, Q, r: int):
        F = self.F
        f = self.one
        T = P
        for bit in bin(r)[3:]:
            f = F.mul(F.mul(f, f), self.gfunc(T, T, Q))
            T = self.eadd(T, T)
            if bit == "1":
                f = F.mul(f, self.gfunc(T, P, Q))
                T = self.eadd(T, P)
        return f

    def tate(self, P, Q, r: int):
        f = self.miller(P, Q, r)
        return self.F.pow(f, (self.p * self.p - 1) // r)


INSTANCES = [
    (101, 1, 17, (75, 91)),
    (113, 1, 19, (43, 71)),
    (131, 1, 11, (98, 73)),
    (137, 1, 23, (72, 46)),
    (173, 1, 29, (37, 151)),
    (197, 1, 11, (135, 162)),
    (227, 1, 19, (108, 35)),
    (233, 1, 13, (12, 104)),
    (257, 1, 43, (196, 112)),
    (263, 1, 11, (63, 143)),
]


def main() -> None:
    t0 = time.time()
    # Part 1: 25 primes p = 2 mod 3; no (t,u) solves 4p=t^2+3u^2.
    all_primes = [p for p in range(5, 501) if p % 3 == 2 and is_prime(p)]
    idxs = sorted(set(i * len(all_primes) // 25 for i in range(25)))
    while len(idxs) < 25:
        for j in range(len(all_primes)):
            if j not in idxs:
                idxs.append(j)
                break
        idxs.sort()
    impossibility_primes = [all_primes[i] for i in idxs[:25]]
    for p in impossibility_primes:
        bound_t = 2 * math.isqrt(p) + 2
        bound_u = math.isqrt(4 * p // 3) + 2
        found = False
        for t in range(-bound_t, bound_t + 1):
            rem = 4 * p - t * t
            if rem < 0 or rem % 3 != 0:
                continue
            u2 = rem // 3
            u = math.isqrt(u2)
            if u * u == u2 and abs(u) <= bound_u:
                found = True
                break
        assert not found
        assert (4 * p) % 3 == 2  # congruent obstruction t^2 != 2 mod 3

    # Part 2: genuine Miller-loop Tate pairing MOV recovery on 10 instances.
    solved = 0
    pairing_checks = 0
    for ci, (p, b, r, P_fp) in enumerate(INSTANCES):
        assert p % 3 == 2 and is_prime(p) and is_prime(r)
        assert (p + 1) % r == 0
        assert emul_fp(r, P_fp, p) is None and P_fp is not None
        E = CurveFp2(p, b)
        P = ((P_fp[0], 0), (P_fp[1], 0))
        assert E.oncurve(P) and E.psi(P) is not None and E.oncurve(E.psi(P))
        g = E.tate(P, E.psi(P), r)
        assert not E.F.eq(g, (1, 0)) and E.F.eq(E.F.pow(g, r), (1, 0))

        rng = random.Random(7476 + ci)
        k_true = rng.randrange(1, r)
        Q_fp = emul_fp(k_true, P_fp, p)
        Q = ((Q_fp[0], 0), (Q_fp[1], 0))
        h = E.tate(P, E.psi(Q), r)
        # Discrete log in the order-r subgroup of F_{p^2}^*.
        cur = (1, 0)
        k_rec = None
        for d in range(r):
            if E.F.eq(cur, h):
                k_rec = d
                break
            cur = E.F.mul(cur, g)
        assert k_rec == k_true
        assert emul_fp(k_rec, P_fp, p) == Q_fp
        solved += 1
        pairing_checks += 1

    assert solved == 10 and pairing_checks == 10
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "impossibility_primes_checked": len(impossibility_primes),
        "no_integer_norm_solutions": True,
        "mov_instances": len(INSTANCES),
        "mov_exact_recoveries": solved,
        "miller_tate_pairing_checks": pairing_checks,
        "distortion_map_used": True,
        "all_kP_eq_Q": True,
        "instance_primes": [row[0] for row in INSTANCES],
        "instance_prime_orders": [row[2] for row in INSTANCES],
        "known_mov_k2_demonstration": True,
        "no_general_attack_claim": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
