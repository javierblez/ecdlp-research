#!/usr/bin/env python3
"""T-8628 reproducible experiment artifact (R1034 torsion-visibility dataset).

Generates 50 random prime-order subgroups on elliptic curves over F_p
(default p=1009) with a fixed random seed.  For each subgroup:
  - run Pollard's rho on 100 deterministic random targets, recording
    step counts and success/failure (capped at 60*sqrt(r)+100 steps);
  - classify the parent curve by whether it has rational torsion of
    order n <= 7 (equivalently whether |E(F_p)| is divisible by one of
    the primes 2, 3, 5, 7);
  - write columns r, has_torsion, mean_steps, success_rate to
    output/results.csv.

Pure Python stdlib only; deterministic output given the same --seed.
Usage: python3 generate_and_run.py [--p 1009] [--seed 1034]
"""
import argparse
import csv
import json
import math
import random
from pathlib import Path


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


def factorize(n):
    fac = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac.append(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac.append(n)
    return fac


def sqrt_mod_p(a, p):
    """Tonelli-Shanks square root mod odd prime p."""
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


class Curve:
    def __init__(self, p, a, b):
        self.p = p
        self.a = a
        self.b = b
        self.leg = [-1] * p
        self.leg[0] = 0
        for i in range(1, (p + 1) // 2):
            self.leg[(i * i) % p] = 1

    def rhs(self, x):
        return (x * x * x + self.a * x + self.b) % self.p

    def order(self):
        s = 0
        for x in range(self.p):
            s += self.leg[self.rhs(x)]
        return self.p + 1 + s

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def add(self, P, Q):
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * pow((2 * y1) % p, -1, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k, P):
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R

    def random_point(self, rng):
        while True:
            x = rng.randrange(self.p)
            y = sqrt_mod_p(self.rhs(x), self.p)
            if y is not None:
                if rng.getrandbits(1) and y != 0:
                    y = self.p - y
                return (x, y)


def rho_walk(curve, P, Q, r, a0, b0, k_true, step_cap):
    """One Pollard rho attempt from X = a0*P + b0*Q."""
    X = curve.add(curve.mul(a0, P), curve.mul(b0, Q))
    ca, cb = a0 % r, b0 % r
    seen = {X: (ca, cb)}
    t = 0
    while t < step_cap:
        t += 1
        x = 0 if X is None else X[0]
        branch = x % 3
        if branch == 0:
            X = curve.add(X, P)
            ca = (ca + 1) % r
        elif branch == 1:
            X = curve.add(X, X)
            ca = (2 * ca) % r
            cb = (2 * cb) % r
        else:
            X = curve.add(X, Q)
            cb = (cb + 1) % r
        if X in seen:
            a_prev, b_prev = seen[X]
            db = (cb - b_prev) % r
            if db != 0:
                k_rec = ((a_prev - ca) * pow(db, -1, r)) % r
                if k_rec == k_true and curve.mul(k_rec, P) == Q:
                    return t, True, None
            return t, False, "degenerate"
        seen[X] = (ca, cb)
    return t, False, "cap"


def solve_target(curve, P, r, k_true, target_rng, total_cap):
    Q = curve.mul(k_true, P)
    total = 0
    while total < total_cap:
        a0 = target_rng.randrange(1, r)
        b0 = target_rng.randrange(1, r)
        remaining = total_cap - total
        t, ok, _ = rho_walk(curve, P, Q, r, a0, b0, k_true, remaining)
        total += t
        if ok:
            return total, True
    return total, False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--p", type=int, default=1009)
    parser.add_argument("--seed", type=int, default=1034)
    args = parser.parse_args()
    p = args.p
    seed = args.seed
    if not is_prime(p):
        raise SystemExit(f"p={p} is not prime")
    rng = random.Random(seed)
    rows = []
    seen_subgroups = set()
    while len(rows) < 50:
        a = rng.randrange(0, p)
        b = rng.randrange(1, p)
        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
        if disc == 0:
            continue
        curve = Curve(p, a, b)
        N = curve.order()
        primes = sorted(set(factorize(N)))
        large_primes = [q for q in primes if q >= 17]
        if not large_primes:
            continue
        r = max(large_primes)
        if (a, b, r) in seen_subgroups:
            continue
        P = None
        while P is None:
            Qpt = curve.random_point(rng)
            P = curve.mul(N // r, Qpt)
        seen_subgroups.add((a, b, r))

        # Rational torsion of order n <= 7 exists iff |E(F_p)| is
        # divisible by one of the primes 2, 3, 5, 7.
        has_torsion = int(any(N % q == 0 for q in (2, 3, 5, 7)))

        n_targets = 100
        target_cap = 60 * math.isqrt(r) + 100
        steps = []
        successes = 0
        for _ in range(n_targets):
            k_true = rng.randrange(1, r)
            target_rng = random.Random(seed * 1000003 + len(rows) * 1009 + len(steps))
            st, ok = solve_target(curve, P, r, k_true, target_rng, target_cap)
            steps.append(st)
            if ok:
                successes += 1
        mean_steps = sum(steps) / len(steps)
        success_rate = successes / len(steps)
        rows.append((r, has_torsion, round(mean_steps, 4), round(success_rate, 4)))

    out_dir = Path("output")
    out_dir.mkdir(parents=True, exist_ok=True)
    out_file = out_dir / "results.csv"
    with out_file.open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["r", "has_torsion", "mean_steps", "success_rate"])
        for row in rows:
            writer.writerow(row)
    print(json.dumps({"p": p, "seed": seed, "rows": len(rows), "output": str(out_file)}))


if __name__ == "__main__":
    main()
