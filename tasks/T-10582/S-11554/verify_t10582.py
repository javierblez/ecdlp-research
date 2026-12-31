#!/usr/bin/env python3
"""Independent fresh verification of ECDLP T-10582 (D-09).

Cayley-graph spectral radius and fourth-moment energy pseudorandomness of
low-x symmetric generating sets on prime-order E(F_p), for
p in {503, 601, 701, 809, 907, 1009}, a = 1, minimal b >= 1 with
4 + 27 b^2 != 0 (mod p) and r = |E_p(F_p)| prime, r != p.

Pure Python 3 stdlib only. Runtime well under 90s.
Prints a compact JSON object on the final line.
"""
import json
import math
import random
from collections import Counter

PRIMES = [503, 601, 701, 809, 907, 1009]
A = 1
SEED_BASE = 20261231
C = 60
TOL = 1e-6


# ---------------- elliptic curve arithmetic over F_p ----------------

def legendre(x, p):
    return pow(x, (p - 1) // 2, p)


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


def ec_add(P, Q, p):
    """Elliptic-curve addition on y^2 = x^3 + x + b over F_p. O is None."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + A) * pow(2 * y1 % p, p - 2, p) % p
    else:
        m = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p):
    R = None
    Q = P
    while n:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def is_on_curve(P, p, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + A * x + b)) % p == 0


# ---------------- per-curve computation ----------------

def analyze_curve(p):
    b = 1
    while True:
        if (4 * A * A * A + 27 * b * b) % p == 0:
            b += 1
            continue
        # count points: r = 1 + sum_x (1 + legendre(rhs))
        total = 1
        for x in range(p):
            rhs = (x * x * x + A * x + b) % p
            lr = legendre(rhs, p)
            if lr == p - 1:
                lr = -1
            total += 1 + lr
        r = total
        if is_prime(r) and r != p:
            break
        b += 1

    # square table: rhs -> minimal y with y^2 = rhs
    sq = {}
    for y in range(p):
        rhs = (y * y) % p
        if rhs not in sq:
            sq[rhs] = y

    # affine points in (x, y) lexicographic order; P = first one (generator,
    # since r is prime and P != O)
    pts = []
    for x in range(p):
        rhs = (x * x * x + A * x + b) % p
        if rhs in sq:
            pts.append((x, sq[rhs]))
    P = pts[0]
    assert is_on_curve(P, p, b) and P is not None

    # group-law certification: [r] P = O (order divides r; r prime => order r)
    assert ec_mul(r, P, p) is None

    # discrete log table: point -> n for [n] P, n in 0..r-1
    dlog = {}
    R = None
    for n in range(r):
        dlog[R] = n
        R = ec_add(R, P, p)

    k = int(math.isqrt(r)) // 2  # floor(sqrt(r)/2)
    assert k >= 1

    # k smallest x that are x-coordinates of affine points -> the k pairs
    xs = [x for x, _ in pts[:k]]
    assert len(xs) == k and xs == sorted(xs)

    n_js = []
    for x in xs:
        y = sq[(x * x * x + A * x + b) % p]
        Q = (x, y)
        assert is_on_curve(Q, p, b)
        n = dlog[Q]
        assert 1 <= n <= r - 1
        nj = min(n, r - n)  # in 1..(r-1)/2 since r is an odd prime
        assert 1 <= nj <= (r - 1) // 2
        # pair check: Q = [nj]P or Q = [-nj]P
        neg = (Q[0], (p - Q[1]) % p)
        assert ec_mul(nj, P, p) in (Q, neg)
        n_js.append(nj)
    n_js = sorted(set(n_js))
    assert len(n_js) == k

    # A = dlog(S_k) = {+- n_j} subset of Z/rZ, |A| = 2k
    Aset = []
    for nj in n_js:
        Aset.append(nj)
        Aset.append(r - nj)
    Aset = sorted(set(Aset))
    assert len(Aset) == 2 * k

    # exact eigenvalues lambda_t = 2 * sum_j cos(2 pi t n_j / r), t = 0..r-1
    lam = []
    two_pi = 2.0 * math.pi
    for t in range(r):
        s = 0.0
        for nj in n_js:
            s += math.cos(two_pi * t * nj / r)
        lam.append(2.0 * s)

    # exact additive energy E(A) over Z/rZ: quadruples a1+a2 = a3+a4
    c = Counter((a + bb) % r for a in Aset for bb in Aset)
    E = sum(v * v for v in c.values())

    lam0 = lam[0]
    sym_err = max(abs(lam[(r - t) % r] - lam[t]) for t in range(r))
    m2 = sum(v * v for v in lam) / r
    m4 = sum(v ** 4 for v in lam) / r
    radius = max(abs(v) for v in lam[1:])
    lower = math.sqrt(2 * k * (r - 2 * k) / (r - 1))

    checks = {
        "lambda0_eq_2k": abs(lam0 - 2 * k) <= TOL,
        "symmetry": sym_err <= TOL,
        "parseval_second": abs(m2 - 2 * k) <= TOL,
        "fourth_moment_eq_energy": abs(m4 - E) <= TOL,
        "radius_bounds": lower < radius < 2 * k,
    }

    # matched random controls: one rng per curve, 60 sequential samples
    rng = random.Random(SEED_BASE + p)
    half = (r - 1) // 2
    ctrl = []
    for _ in range(C):
        sample = rng.sample(range(1, half + 1), k)
        best = 0.0
        for t in range(1, r):
            s = 0.0
            for n in sample:
                s += math.cos(two_pi * t * n / r)
            best = max(best, abs(2.0 * s))
        ctrl.append(best)
    mu = sum(ctrl) / C
    var = sum((v - mu) ** 2 for v in ctrl) / C  # population std (ddof=0)
    sigma = math.sqrt(var)
    z = (radius - mu) / sigma if sigma > 0 else float("nan")

    return {
        "p": p,
        "b": b,
        "r": r,
        "k": k,
        "generator_P": [int(P[0]), int(P[1])],
        "n_js": [int(v) for v in n_js],
        "A": [int(v) for v in Aset],
        "lambda_0": float(lam0),
        "lambda_symmetry_max_err": float(sym_err),
        "second_moment": float(m2),
        "fourth_moment": float(m4),
        "additive_energy": int(E),
        "spectral_radius": float(radius),
        "radius_lower_bound": float(lower),
        "controls": [float(v) for v in ctrl],
        "control_mean": float(mu),
        "control_std": float(sigma),
        "z_p": float(z),
        "checks": checks,
        "all_checks_pass": bool(all(checks.values())),
    }


def main():
    results = []
    for p in PRIMES:
        res = analyze_curve(p)
        results.append(res)
        if not res["all_checks_pass"]:
            print(json.dumps({"ok": False, "failed_curve": p}, separators=(",", ":")))
            return

    zvals = [r["z_p"] for r in results]
    z_pool = sum(zvals) / math.sqrt(len(PRIMES))
    max_abs_z = max(abs(v) for v in zvals)
    verdict = "SUPPORTS" if (max_abs_z <= 3.0 and abs(z_pool) <= 2.5) else "REFUTES"
    out = {
        "ok": True,
        "verdict": verdict,
        "curves": results,
        "z_p": [float(v) for v in zvals],
        "max_abs_z": float(max_abs_z),
        "Z_pool": float(z_pool),
        "threshold_z": 3.0,
        "threshold_Z": 2.5,
        "curves_passed": len(results),
    }
    # Final stdout line: one complete, compact JSON object (machine-readable).
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
