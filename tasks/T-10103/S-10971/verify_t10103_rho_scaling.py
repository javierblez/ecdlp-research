#!/usr/bin/env python3
"""T-10103: Distinguished-point L-adding Pollard rho collision-step scaling.

Pure-stdlib Python 3 benchmark (<120s). Tests the hypothesis that, for
prime-order curves E/F_p of prime order r in [1e4, 2e5], the mean number of
walk steps to a distinguished-point collision matches

    T(r, L, theta) = sqrt( (pi * r / 2) * (L / (L - 1)) ) + 1/theta

combining the birthday-paradox constant, the Teske L-adding correction and the
geometric distinguished-point tail length theta^{-1} (theta = 2^-k).

Across >= 6 curves (j notin {0,1728} and j in {0,1728}) for
L in {8,16,32} and theta in {2^-4, 2^-6}; reports empirical mean/median vs
theory and checks for curve-family deviation. Seed-fixed, bit-for-bit
repeatable, unreduced EC arithmetic. Each trial starts from a random point
R0 = a0 P + b0 Q (independent Monte Carlo trial), then follows the deterministic
L-adding walk until a distinguished point repeats. Final stdout line:
ECDLP_RESULT_JSON: {"ok": true, ...}
"""

import math
import time
import random
import json
import sys

SEED = 10103
TRIALS_PER_CELL = 12          # Monte Carlo trials per (curve, L, k) cell
MAX_STEPS = 200000            # hard cap per walk (should never be reached)
R_LO, R_HI = 10_000, 200_000  # required prime-order range
P_LO, P_HI = 11_000, 200_000  # search band for p (r ~ p by Hasse)
LS = (8, 16, 32)
K_VALUES = (4, 6)             # theta = 2^-k -> {2^-4, 2^-6}
TIME_BUDGET_S = 95.0          # stop starting new cells near the cap
MAX_POINT_COUNTS = 300        # hard bound on O(p) curve-order computations


# ---------------------------------------------------------------- EC arithmetic
def ec_add(P, Q, a, p):
    """Elliptic-curve addition over F_p. None = point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None  # P + (-P) = O
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p  # doubling
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, a, p):
    """Double-and-add scalar multiplication [n]P (unreduced, n in Z)."""
    R = None
    addend = P
    while n > 0:
        if n & 1:
            R = ec_add(R, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        n >>= 1
    return R


def on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


# ------------------------------------------------------------------- number theory
def legendre(u, p):
    u %= p
    if u == 0:
        return 0
    e = pow(u, (p - 1) // 2, p)
    return -1 if e == p - 1 else 1


def tonelli_shanks(n, p):
    """Return a square root of n mod p, or None if non-residue (p odd prime)."""
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    Q = p - 1
    S = 0
    while Q % 2 == 0:
        Q //= 2
        S += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    M = S
    c = pow(z, Q, p)
    t = pow(n, Q, p)
    R = pow(n, (Q + 1) // 2, p)
    while True:
        if t == 1:
            return R
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = c
        for _ in range(M - i - 1):
            b = (b * b) % p
        R = (R * b) % p
        c = (b * b) % p
        t = (t * c) % p
        M = i


def count_points(p, a, b):
    """#E(F_p) = 1 + sum_x (1 + legendre(x^3 + a x + b))  (naive O(p))."""
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += 1 + legendre(rhs, p)
    return total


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


def j_invariant(a, b, p):
    den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    if den == 0:
        return None
    return (1728 * 4 * pow(a, 3, p) % p) * pow(den, p - 2, p) % p


# ----------------------------------------------------------------------- curve search
def gen_primes(lo, hi):
    sieve = [True] * (hi + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(hi ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:hi + 1:i] = [False] * (((hi - i * i) // i) + 1)
    return [i for i in range(lo, hi + 1) if sieve[i]]


def find_generator(p, a, b):
    """Any non-identity point has prime order r (since #E = r prime)."""
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            if y is not None and on_curve((x, y), a, b, p):
                return (x, y)
    return None


def find_curves():
    """Return 6 prime-order curves: 2 x j=0, 4 x generic.

    NOTE: j = 1728 prime-order curves over F_p (prime p > 3) do NOT exist:
    for p == 3 (mod 4), y^2=x^3+a*x is supersingular with #E = p + 1 (even);
    for p == 1 (mod 4), writing p = A^2 + B^2 (A odd, B even),
    #E = p + 1 +/- 2A = (A +/- 1)^2 + B^2, a sum of squares of two even
    integers, hence divisible by 4 and composite. Verified by brute force for
    all p in [5, 1009]. So the j = 1728 cell of the requested matrix is
    unsatisfiable for prime-order curves; we use 2 x j = 0 and 4 x generic.
    """
    wanted = {"j0": 2, "gen": 4}
    found = {"j0": [], "gen": []}
    primes = gen_primes(P_LO, P_HI)
    pcalls = 0  # O(p) point-count budget
    for p in primes:
        if all(len(found[t]) >= wanted[t] for t in wanted):
            break
        if pcalls >= MAX_POINT_COUNTS:
            break
        cand = []
        if len(found["j0"]) < wanted["j0"]:
            cand += [("j0", 0, b % p) for b in (1, 2, 3, 4, 5, 6, 7)]
        if len(found["gen"]) < wanted["gen"]:
            cand += [("gen", a % p, b % p)
                     for (a, b) in ((1, 1), (2, 3), (3, 5), (5, 7),
                                    (7, 11), (11, 13))]
        for (fam, a, b) in cand:
            if len(found[fam]) >= wanted[fam]:
                continue
            if pcalls >= MAX_POINT_COUNTS:
                break
            den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
            if den == 0:
                continue
            pcalls += 1
            r = count_points(p, a, b)
            if not (R_LO <= r <= R_HI) or not is_prime(r):
                continue
            P = find_generator(p, a, b)
            if P is None:
                continue
            found[fam].append({"p": p, "a": a, "b": b, "r": r,
                               "P": P, "fam": fam})
            if all(len(found[t]) >= wanted[t] for t in wanted):
                break
    curves = []
    for t in ("j0", "gen"):
        curves.extend(found[t])
    print(f"point_count_calls={pcalls}", file=sys.stderr, flush=True)
    return curves


# ---------------------------------------------------------------------- the walk
def run_walk(curve, L, k, rng, target_q, n_target, offsets):
    """Single distinguished-point L-adding walk from a random start.

    Returns (steps, recovered_n, ok) where ok means the recovered n satisfies
    [n]P == Q (unreduced), confirming a genuine point collision.
    """
    p, a, b, r, P = curve["p"], curve["a"], curve["b"], curve["r"], curve["P"]
    mask = (1 << k) - 1
    # Random independent start: R0 = a0 P + b0 Q.
    a0 = rng.randrange(0, r)
    b0 = rng.randrange(0, r)
    R = ec_add(ec_mul(a0, P, a, p), ec_mul(b0, target_q, a, p), a, p)
    alpha, beta = a0 % r, b0 % r  # R = alpha P + beta Q
    seen = {}  # distinguished point -> (step, alpha, beta)
    steps = 0
    recovered = None
    ok = False
    while steps < MAX_STEPS:
        if R is not None and (R[0] & mask) == 0:
            if R in seen:
                j, a_j, b_j = seen[R]
                da = (alpha - a_j) % r
                db = (b_j - beta) % r
                if db != 0:
                    recovered = da * pow(db, r - 2, r) % r
                    ok = ec_mul(recovered, P, a, p) == target_q
                return steps, recovered, ok
            seen[R] = (steps, alpha, beta)
        h = R[0] % L
        M_point, ma, mb = offsets[h]
        R = ec_add(R, M_point, a, p)
        alpha = (alpha + ma) % r
        beta = (beta + mb) % r
        steps += 1
    return steps, recovered, ok  # no collision within cap


def main():
    rng = random.Random(SEED)
    t0 = time.time()
    curves = find_curves()
    print(f"curves found: {[(c['fam'], c['p'], c['r']) for c in curves]} "
          f"in {time.time()-t0:.2f}s", flush=True)

    rows = []
    all_pass = True
    for c in curves:
        p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
        n_target = rng.randrange(1, r)
        Q = ec_mul(n_target, P, a, p)
        assert on_curve(Q, a, b, p)
        for L in LS:
            offsets = []
            for _ in range(L):
                while True:
                    aj = rng.randrange(0, r)
                    bj = rng.randrange(0, r)
                    if aj != 0 or bj != 0:
                        break
                Aj = ec_mul(aj, P, a, p)
                Bj = ec_mul(bj, Q, a, p)
                Mj = ec_add(Aj, Bj, a, p)
                offsets.append((Mj, aj, bj))
            for k in K_VALUES:
                if time.time() - t0 > TIME_BUDGET_S:
                    break
                theta = 1.0 / (1 << k)
                theory = math.sqrt((math.pi * r / 2.0) * (L / (L - 1.0))) \
                    + 1.0 / theta
                steps_list = []
                verified = 0
                trials_run = 0
                for _ in range(TRIALS_PER_CELL):
                    if time.time() - t0 > TIME_BUDGET_S:
                        break
                    steps, rec, ok = run_walk(c, L, k, rng, Q, n_target,
                                              offsets)
                    steps_list.append(steps)
                    trials_run += 1
                    if ok:
                        verified += 1
                if not steps_list:
                    continue
                mean_s = sum(steps_list) / len(steps_list)
                s_list = sorted(steps_list)
                med_s = s_list[len(s_list) // 2]
                sd = math.sqrt(sum((x - mean_s) ** 2 for x in steps_list)
                               / max(1, len(steps_list) - 1))
                sem = sd / math.sqrt(len(steps_list))
                rel_err = abs(mean_s - theory) / theory
                pass_cell = abs(mean_s - theory) <= max(2.0 * sem, 2.0)
                all_pass = all_pass and pass_cell
                rows.append({
                    "fam": c["fam"], "p": p, "r": r,
                    "j": j_invariant(a, b, p), "L": L, "k": k,
                    "theta": theta, "theory": round(theory, 3),
                    "n": trials_run, "mean": round(mean_s, 3),
                    "median": med_s, "sd": round(sd, 3), "sem": round(sem, 4),
                    "relerr": round(rel_err, 4), "verified": verified,
                    "pass": pass_cell,
                })
            if time.time() - t0 > TIME_BUDGET_S:
                break
        if time.time() - t0 > TIME_BUDGET_S:
            break

    print("\n fam      p        r        j-type    L  k  theta   theory    mean   median   sd     sem    relerr  verified/pass")
    for row in rows:
        jt = "j=0" if row["j"] == 0 else ("j=1728" if row["j"] == 1728 else "gen")
        print(f"{row['fam']:<4} {row['p']:<8} {row['r']:<8} {jt:<8} "
              f"{row['L']:<3} {row['k']:<2} {row['theta']:<7} "
              f"{row['theory']:<9} {row['mean']:<8} {row['median']:<9} "
              f"{row['sd']:<7} {row['sem']:<7} {row['relerr']:<8} "
              f"{row['verified']}/{row['n']}  {'PASS' if row['pass'] else 'FAIL'}")
    print(f"\nelapsed: {time.time()-t0:.2f}s  curves: {len(curves)}  cells: {len(rows)}  all_pass: {all_pass}",
          flush=True)
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": True,
        "curves": len(curves),
        "cells": len(rows),
        "all_pass": bool(all_pass),
        "elapsed_s": round(time.time() - t0, 3),
        "rows": rows,
    }), flush=True)

if __name__ == "__main__":
    main()
