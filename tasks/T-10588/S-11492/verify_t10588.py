#!/usr/bin/env python3
"""Deterministic pure-Python benchmark for T-10588 (ECDLP.R1111.H3).

Contrasts:
  * low-Hamming-weight meet-in-the-middle (MITM) for scalar weight 2w in {2,4};
  * full-range baby-step giant-step (BSGS) on uniform scalars,
on certified prime-order curves E/F_p: y^2 = x^3 + a*x + b for
p in {10007, 65537, 262147}.  All group operations are affine and counted.
The final stdout line is a compact JSON object; success requires ok=true.
"""
import json
import math
import random

SEED = 10588
CURVES = [(10007, 1, 28), (65537, 1, 154), (262147, 1, 6)]


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod_p(n, p):
    """Tonelli-Shanks square root for prime p (n a quadratic residue)."""
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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


class Curve:
    def __init__(self, p, a, b):
        self.p, self.a, self.b = p, a, b
        self.count = False
        self.adds = 0
        self.doubles = 0

    def reset(self):
        self.count = True
        self.adds = 0
        self.doubles = 0

    def stop(self):
        self.count = False
        return self.adds + self.doubles

    def on_curve(self, P):
        if P is None:
            return True
        x, y = P
        p = self.p
        return (y * y - (x * x % p * x + self.a * x + self.b)) % p == 0

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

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
            if y1 == 0:
                return None
            if self.count:
                self.doubles += 1
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1, p - 2, p) % p
        else:
            if self.count:
                self.adds += 1
            lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def sub(self, P, Q):
        return self.add(P, self.neg(Q))

    def mul(self, k, P):
        if k < 0:
            k = -k
            P = self.neg(P)
        R = None
        A = P
        while k:
            if k & 1:
                R = self.add(R, A)
            k >>= 1
            if k:
                A = self.add(A, A)
        return R


def point_count(p, a, b):
    qr = bytearray(p)
    for i in range(1, (p + 1) // 2):
        qr[(i * i) % p] = 1
    total = p + 1
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs != 0:
            total += 1 if qr[rhs] else -1
    return total, qr


def certify_curve(p, a, b):
    r, qr = point_count(p, a, b)
    assert is_prime(r), (p, a, b, r, "order not prime")
    curve = Curve(p, a, b)
    P = None
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs != 0 and qr[rhs]:
            P = (x, sqrt_mod_p(rhs, p))
            assert curve.on_curve(P)
            break
    assert P is not None and curve.mul(r, P) is None
    return curve, r, P


def bsgs(curve, P, Q, r):
    """Full-range BSGS; returns (scalar, group_ops) or (None, group_ops)."""
    m = math.isqrt(r) + 1
    curve.reset()
    table = {None: 0}
    cur = None
    for j in range(1, m):
        cur = curve.add(cur, P)
        table[cur] = j
    cur = curve.add(cur, P)  # cur = [m]P
    neg_mP = curve.neg(cur)
    gamma = Q
    found = None
    for i in range(m + 1):
        j = table.get(gamma)
        if j is not None:
            found = (i * m + j) % r
            break
        gamma = curve.add(gamma, neg_mP)
    ops = curve.stop()
    return found, ops


def mitm_low_weight(curve, P, Q, r, w):
    """Meet-in-the-middle for scalars of Hamming weight 2w, each side weight w.

    Enumerates all w-subsets of bit positions of [0, r) as half-space sums.
    Returns (scalar_mod_r, group_ops) or (None, group_ops).
    """
    L = r.bit_length()
    curve.reset()
    powers = [P]
    for _ in range(1, L):
        powers.append(curve.add(powers[-1], powers[-1]))
    combos = []
    if w == 1:
        for i in range(L):
            n = 1 << i
            if n < r:
                combos.append((n, powers[i]))
    elif w == 2:
        for i in range(L):
            for j in range(i + 1, L):
                n = (1 << i) + (1 << j)
                if n < r:
                    combos.append((n, curve.add(powers[i], powers[j])))
    else:
        raise ValueError("unsupported half-weight")
    table = {pt: n for n, pt in combos}
    found = None
    for n2, pt2 in combos:
        gamma = curve.add(Q, curve.neg(pt2))
        n1 = table.get(gamma)
        if n1 is not None:
            found = (n1 + n2) % r
            break
    ops = curve.stop()
    return found, ops


def sample_low_weight(rng, r, L, weight):
    while True:
        bits = rng.sample(range(L), weight)
        n = sum(1 << b for b in bits)
        if 0 < n < r:
            return n


def main():
    rng = random.Random(SEED)
    report_curves = []
    total = 0
    recovered = 0
    for (p, a, b) in CURVES:
        curve, r, P = certify_curve(p, a, b)
        L = r.bit_length()
        sqrt_r = math.sqrt(r)
        rec = {
            "p": p, "a": a, "b": b, "r": r, "r_prime": True,
            "P": [P[0], P[1]], "rP_is_infinity": True, "bit_length": L,
        }
        # Full-range BSGS on uniform scalars.
        n_inst = 8
        bsgs_ops = []
        ok_bsgs = 0
        for _ in range(n_inst):
            n = rng.randrange(1, r)
            Q = curve.mul(n, P)
            found, ops = bsgs(curve, P, Q, r)
            if found == n and curve.mul(found, P) == Q:
                ok_bsgs += 1
            bsgs_ops.append(ops)
            total += 1
            recovered += 1 if (found == n and curve.mul(found, P) == Q) else 0
        rec["bsgs_uniform"] = {
            "instances": n_inst, "recovered": ok_bsgs,
            "mean_group_ops": round(sum(bsgs_ops) / n_inst, 2),
            "ops_over_sqrt_r": round((sum(bsgs_ops) / n_inst) / sqrt_r, 4),
        }
        # Low-weight MITM for weight 2 and weight 4.
        for weight_total, w in ((2, 1), (4, 2)):
            mitm_ops = []
            ok_mitm = 0
            for _ in range(n_inst):
                n = sample_low_weight(rng, r, L, weight_total)
                Q = curve.mul(n, P)
                found, ops = mitm_low_weight(curve, P, Q, r, w)
                good = (found == n and curve.mul(found, P) == Q)
                if good:
                    ok_mitm += 1
                mitm_ops.append(ops)
                total += 1
                recovered += 1 if good else 0
            rec["mitm_weight%d" % weight_total] = {
                "half_weight": w, "instances": n_inst, "recovered": ok_mitm,
                "mean_group_ops": round(sum(mitm_ops) / n_inst, 2),
                "ops_over_sqrt_r": round((sum(mitm_ops) / n_inst) / sqrt_r, 4),
            }
        report_curves.append(rec)

    out = {
        "ok": recovered == total and total == len(CURVES) * 8 * 3,
        "seed": SEED,
        "curves": report_curves,
        "total_instances": total,
        "total_recovered": recovered,
        "recovery_rate": recovered / total,
        "all_recovered": recovered == total,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
