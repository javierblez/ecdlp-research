#!/usr/bin/env python3
# T-9779 reproduce script: exact sumset sizes of smallest-x negation-symmetric
# subsets vs 50 seeded random negation-symmetric subsets, on the four
# specified prime-order short Weierstrass curves.
# Pure Python 3 standard library only.
import json
import math
import random
import sys

CURVES = [
    (4001, 27, 4019),
    (8009, 77, 7919),
    (12007, 28, 12043),
    (16001, 26, 15859),
]
TRIALS = 50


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


def sqrt_mod(v, p):
    """Square root of v modulo odd prime p, or None if v is a non-residue."""
    if v == 0:
        return 0
    if pow(v, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(v, (p + 1) // 4, p)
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
    t = pow(v, q, p)
    r = pow(v, (q + 1) // 2, p)
    while t != 1:
        i = 0
        t2 = t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p, a):
    R = None
    while n > 0:
        if n & 1:
            R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a)
        n >>= 1
    return R


def curve_setup(p, a, b, r):
    """Enumerate E(F_p) and build the exact discrete-log bijection n -> n*G."""
    pts = set()
    qr_xs = []
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v == 0:
            pts.add((x, 0))
        else:
            y = sqrt_mod(v, p)
            if y is not None:
                pts.add((x, y))
                pts.add((x, (p - y) % p))
                qr_xs.append(x)
    if len(pts) + 1 != r:
        raise AssertionError("point count %d != r %d" % (len(pts) + 1, r))
    G = next(iter(pts))
    idx = {None: 0}
    by_index = {0: None}
    cur = None
    for n in range(1, r):
        cur = ec_add(cur, G, p, a)
        if cur in idx:
            raise AssertionError("collision in dlog table")
        idx[cur] = n
        by_index[n] = cur
    if len(idx) != r:
        raise AssertionError("dlog table incomplete")
    # independent cross-check of the dlog: [n]G equals the point of index n
    for n in range(r):
        if idx[ec_mul(n, G, p, a)] != n:
            raise AssertionError("dlog mismatch at n=%d" % n)
    return pts, qr_xs, idx, by_index


def sumset_indices(idxs, r):
    s = set()
    for i in idxs:
        for j in idxs:
            s.add((i + j) % r)
    return s


def sumset_points(points, p, a):
    s = set()
    for P in points:
        for Q in points:
            s.add(ec_add(P, Q, p, a))
    return s


def main():
    out = {"ok": True, "task": "T-9779", "curves": []}
    verdict_hits = 0
    for ci, (p, b, r) in enumerate(CURVES, start=1):
        a = 1
        if not is_prime(r):
            raise AssertionError("r=%d not prime" % r)
        pts, qr_xs, idx, by_index = curve_setup(p, a, b, r)
        # k_i = floor(sqrt(r/2)); A_i = first k_i x with nonzero QR, both signs
        k = math.isqrt(r // 2)
        A_idx = set()
        for x in qr_xs[:k]:
            y = sqrt_mod((x * x * x + a * x + b) % p, p)
            A_idx.add(idx[(x, y)])
            A_idx.add(idx[(x, (p - y) % p)])
        if len(A_idx) != 2 * k:
            raise AssertionError("|A|=%d != 2k=%d" % (len(A_idx), 2 * k))
        for n in A_idx:
            if (r - n) % r not in A_idx:
                raise AssertionError("A not negation-symmetric")
        S = len(sumset_indices(A_idx, r))
        # cross-check S with point addition
        A_point_set = {by_index[n] for n in A_idx}
        S_pt = len(sumset_points(A_point_set, p, a))
        if S != S_pt:
            raise AssertionError("S index %d != S points %d" % (S, S_pt))
        # 50 seeded random negation-symmetric subsets
        rng = random.Random(202600 + ci)
        Ss = []
        for t in range(1, TRIALS + 1):
            D = rng.sample(list(range(1, (r - 1) // 2 + 1)), k)
            R_idx = set()
            for d in D:
                R_idx.add(d)
                R_idx.add((r - d) % r)
            if len(R_idx) != 2 * k:
                raise AssertionError("random subset size %d" % len(R_idx))
            for n in R_idx:
                if (r - n) % r not in R_idx:
                    raise AssertionError("random subset not negation-symmetric")
            Ss.append(len(sumset_indices(R_idx, r)))
        mu = sum(Ss) / len(Ss)
        sigma = math.sqrt(sum((s - mu) ** 2 for s in Ss) / (len(Ss) - 1))
        z = (S - mu) / sigma
        hit = abs(z) > 3
        if hit:
            verdict_hits += 1
        out["curves"].append({
            "i": r,
            "p": p,
            "r": r,
            "k": k,
            "points": r,
            "A_size": len(A_idx),
            "S": S,
            "S_over_r": S / r,
            "ratio_S_over_A": S / (2 * k),
            "mu": mu,
            "sigma": sigma,
            "z": z,
            "abs_z_gt_3": hit,
        })
    confirmed = verdict_hits >= 3
    out["count_abs_z_gt_3"] = verdict_hits
    out["threshold"] = "at least 3 of 4 curves with |z_i| > 3"
    out["verdict"] = "supports" if confirmed else "refutes"
    print(json.dumps(out, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
