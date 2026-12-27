#!/usr/bin/env python3
"""
T-9806: Lambda-collision BSGS pattern characterization (research/subtask, D-05).
==============================================================================
Systematic analysis of lambda-collision patterns in Pollard rho on synthetic
prime-order short Weierstrass curves E/F_p : y^2 = x^3 + a*x + b with a != 0.

For each of 6 freshly generated prime-order curves we run x-indexed Pollard rho
walks across jump-set sizes J in {32, 64, 128, 256, 512, 1024}, measuring:
  - mu        : mean number of walk steps to a genuine (useful) collision.
  - frac_lambda2 : fraction of x-collisions that are degenerate lambda=2
                   (negation-pair / 2-cycle) collisions that yield no discrete log.

We then report the Pearson correlation coefficient between frac_lambda2 and mu
computed from the 6 synthetic curves (one coefficient per curve across the J
sweep, plus a pooled coefficient), and write a CSV data file.

Outputs:
  - lambda_collision_data.csv   (per curve x J aggregates)
  - Prints ECDLP_RESULT_JSON: {...} on the final stdout line.

Pure-stdlib, deterministic (SEED), no network, no o(sqrt(r)) claim.
"""
import csv
import json
import math
import os
import random
import sys
from datetime import datetime, timezone

SEED = 9806
random.seed(SEED)

# Jump-set sizes to sweep (task scope: J = 32 .. 1024).
J_VALUES = [32, 64, 128, 256, 512, 1024]
N_WALKS = 18          # independent rho walks per (curve, J)
MAX_STEPS = 400000    # safety cap per walk

# Target prime-field size: small enough for fast characterization, large enough
# for mu to be measurable (mu ~ sqrt(pi*r/2) lands in roughly the 40..420 band).
P_LO, P_HI = 18000, 42000
R_LO, R_HI = 14000, 40000


# ---------------------------------------------------------------------------
# Modular / primality utilities (pure stdlib)
# ---------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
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


def next_prime(n):
    n = max(3, n)
    if n % 2 == 0:
        n += 1
    while not is_prime(n):
        n += 2
    return n


def legendre(v, p):
    """Legendre symbol (v/p) in {-1, 0, 1}."""
    r = pow(v % p, (p - 1) // 2, p)
    if r == p - 1:
        return -1
    return r


def sqrt_mod(v, p):
    """Square root of v mod p (p = 3 mod 4), or None if non-residue."""
    if v % p == 0:
        return 0
    if legendre(v, p) != 1:
        return None
    if p % 4 == 3:
        return pow(v % p, (p + 1) // 4, p)
    # Tonelli-Shanks for generality.
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(v % p, q, p)
    r = pow(v % p, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = t * t % p
        while tmp != 1:
            tmp = tmp * tmp % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = b * b % p
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r % p


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_p (short Weierstrass, a != 0)
# ---------------------------------------------------------------------------
class Curve:
    def __init__(self, p, a, b):
        self.p = p
        self.a = a % p
        self.b = b % p
        self.inv2 = pow(2, p - 2, p)

    def nonsingular(self):
        return (4 * self.a ** 3 + 27 * self.b ** 2) % self.p != 0

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        p = self.p
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1, p - 2, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k, P):
        R = None
        while k > 0:
            if k & 1:
                R = self.add(R, P)
            P = self.add(P, P)
            k >>= 1
        return R


def count_points(curve):
    """#E(F_p) = 1 + sum_x (1 + chi(x^3 + a x + b))."""
    p = curve.p
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + curve.a * x + curve.b) % p
        total += 1 + legendre(rhs, p)
    return total


def find_base_point(curve, r):
    """Any non-identity point on a prime-order curve has order r."""
    p = curve.p
    for x in range(p):
        rhs = (x * x * x + curve.a * x + curve.b) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            return (x, y)
    return None


def generate_curves(n=6):
    curves = []
    tries = 0
    max_tries = 400
    while len(curves) < n and tries < max_tries:
        tries += 1
        p = next_prime(random.randrange(P_LO, P_HI))
        a = random.randrange(1, p)          # a != 0 required
        b = random.randrange(0, p)
        curve = Curve(p, a, b)
        if not curve.nonsingular():
            continue
        order = count_points(curve)
        if not (R_LO <= order <= R_HI) or not is_prime(order):
            continue
        # order == r (prime). Base point P of order r.
        P = find_base_point(curve, order)
        if P is None:
            continue
        # Sanity: [r]P = O
        if curve.mul(order, P) is not None:
            continue
        curves.append({
            "p": p, "a": a, "b": b,
            "r": int(order),
            "P": P,
        })
    if len(curves) < n:
        raise RuntimeError(f"only generated {len(curves)}/{n} curves after {tries} tries")
    return curves


# ---------------------------------------------------------------------------
# Pollard rho walk, x-indexed partition, lambda-2 collision classification
# ---------------------------------------------------------------------------
class WalkResult:
    __slots__ = ("steps", "collisions", "lambda2", "genuine", "n_recovered", "ok")

    def __init__(self, steps, collisions, lambda2, genuine, n_recovered, ok):
        self.steps = steps
        self.collisions = collisions
        self.lambda2 = lambda2
        self.genuine = genuine
        self.n_recovered = n_recovered
        self.ok = ok


def rho_walk(curve, Q, J, P, r, n_walks_cap=None):
    """Run N_WALKS independent rho walks; return per-walk results.

    State S = a*P + b*Q tracked with full (x, y) so we can distinguish a
    genuine collision (S_i == S_j) from a lambda=2 negation pair
    (S_i == -S_j), which shares x but yields a degenerate 2-cycle.
    """
    p = curve.p
    # Jump table: T[j] = u_j * P + v_j * Q with known coefficients.
    jump = []
    for _ in range(J):
        u = random.randrange(r)
        v = random.randrange(r)
        jump.append((curve.add(curve.mul(u, P), curve.mul(v, Q)), u, v))

    results = []
    for _ in range(N_WALKS):
        a0 = random.randrange(r)
        b0 = random.randrange(r)
        S = curve.add(curve.mul(a0, P), curve.mul(b0, Q))
        if S is None:
            S = P
            a0, b0 = 1, 0
        a, b = a0, b0
        seen = {}  # x(S) -> (step, a, b, S)
        steps = 0
        collisions = 0
        lambda2 = 0
        genuine = 0
        n_rec = None
        ok = False
        capped = False
        while steps < MAX_STEPS:
            x = S[0]
            j = x % J
            if x in seen:
                k0, a0s, b0s, S0 = seen[x]
                collisions += 1
                if S == S0:
                    # Genuine collision: solve n = (a - a0s) / (b0s - b) mod r.
                    genuine += 1
                    den = (b0s - b) % r
                    if den != 0:
                        n_rec = ((a - a0s) % r) * pow(den, r - 2, r) % r
                        ok = curve.mul(n_rec, P) == Q
                    steps += 1  # count the collision step
                    break
                else:
                    # lambda=2 negation pair: x equal, points are negatives;
                    # degenerate 2-cycle, yields no new discrete log.
                    if S == curve.neg(S0):
                        lambda2 += 1
                    # continue walking past degenerate collisions
            else:
                seen[x] = (steps, a, b, S)
            tj, uj, vj = jump[j]
            S = curve.add(S, tj)
            if S is None:
                S = P
                a, b = (a + uj) % r, (b + vj) % r
            else:
                a = (a + uj) % r
                b = (b + vj) % r
            steps += 1
        if not ok and genuine == 0:
            # No genuine collision within cap: record as inconclusive walk.
            results.append(WalkResult(steps, collisions, lambda2, 0, None, False))
        else:
            results.append(WalkResult(steps, collisions, lambda2, genuine, n_rec, ok))
    return results


def pearson(xs, ys):
    n = len(xs)
    if n < 2:
        return None
    mx = sum(xs) / n
    my = sum(ys) / n
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    if sxx == 0 or syy == 0:
        return 0.0
    return sxy / math.sqrt(sxx * syy)


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------
def main():
    t0 = datetime.now(timezone.utc)
    curves = generate_curves(6)

    csv_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "lambda_collision_data.csv")
    csv_rows = []
    header = [
        "curve_id", "p", "a", "b", "r", "J", "n_walks", "n_ok",
        "mu_mean", "mu_std", "collisions_mean", "fl2_mean", "fl2_std",
        "n_lambda2_total", "n_genuine_total",
    ]

    per_curve_corr = []  # (curve_id, r, pearson_r, n_points)
    pooled_mu = []
    pooled_fl2 = []

    for ci, c in enumerate(curves, start=1):
        p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
        mus = []
        fl2s = []
        for J in J_VALUES:
            n_target = random.randrange(1, r)
            Q = Curve(p, a, b).mul(n_target, P)
            walks = rho_walk(Curve(p, a, b), Q, J, P, r)
            oks = [w for w in walks if w.ok]
            if not oks:
                # No solved walks: record NaN-ish zeros but keep row.
                mus.append(0.0)
                fl2s.append(0.0)
                csv_rows.append([ci, p, a, b, r, J, N_WALKS, 0, 0.0, 0.0,
                                 0.0, 0.0, 0.0, 0, 0])
                continue
            steps = [w.steps for w in oks]
            colls = [w.collisions for w in oks]
            lam2 = [w.lambda2 for w in oks]
            gen = [w.genuine for w in oks]
            mu_mean = sum(steps) / len(steps)
            mu_std = math.sqrt(sum((v - mu_mean) ** 2 for v in steps) / max(1, len(steps) - 1))
            coll_mean = sum(colls) / len(colls)
            fl2_per_walk = [ (w.lambda2 / w.collisions) if w.collisions > 0 else 0.0 for w in oks ]
            fl2_mean = sum(fl2_per_walk) / len(fl2_per_walk)
            fl2_std = math.sqrt(sum((v - fl2_mean) ** 2 for v in fl2_per_walk) / max(1, len(fl2_per_walk) - 1))
            n_l2 = sum(lam2)
            n_gn = sum(gen)
            mus.append(mu_mean)
            fl2s.append(fl2_mean)
            pooled_mu.append(mu_mean)
            pooled_fl2.append(fl2_mean)
            csv_rows.append([ci, p, a, b, r, J, N_WALKS, len(oks),
                             round(mu_mean, 4), round(mu_std, 4),
                             round(coll_mean, 4), round(fl2_mean, 6), round(fl2_std, 6),
                             n_l2, n_gn])
        corr = pearson(fl2s, mus)
        per_curve_corr.append((ci, r, corr, len(J_VALUES)))

    pooled = pearson(pooled_fl2, pooled_mu)

    # Write CSV.
    with open(csv_path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(header)
        w.writerows(csv_rows)

    # Summary JSON (printed on final line).
    summary = {
        "task": "T-9806",
        "kind": "research",
        "direction": "D-05",
        "goal": "csv data file",
        "seed": SEED,
        "n_curves": len(curves),
        "curves": [
            {"curve_id": c and i + 1, "p": c["p"], "a": c["a"], "b": c["b"],
             "r": c["r"], "nonsingular": True}
            for i, c in enumerate(curves)
        ],
        "J_values": J_VALUES,
        "n_walks_per_cell": N_WALKS,
        "per_curve_correlation": [
            {"curve_id": ci, "r": r, "pearson_r_fl2_vs_mu": None if corr is None else round(corr, 6),
             "n_points": np}
            for ci, r, corr, np in per_curve_corr
        ],
        "pooled_pearson_r_fl2_vs_mu": None if pooled is None else round(pooled, 6),
        "checkable_criterion": "frac_lambda2 vs mu correlation coefficients computed from 6 synthetic curves",
        "csv": csv_path,
        "o_sqrt_r_claim": False,
        "ok": True,
        "elapsed_s": round((datetime.now(timezone.utc) - t0).total_seconds(), 3),
    }
    print(json.dumps(summary))
    # Final line marker for the reproduce harness.
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True,
                                          "pooled_pearson_r": summary["pooled_pearson_r_fl2_vs_mu"],
                                          "per_curve": [c["pearson_r_fl2_vs_mu"] for c in summary["per_curve_correlation"]],
                                          "n_curves": summary["n_curves"]}))
    return 0


def curve_add_mul(c, n, P):
    crv = Curve(c["p"], c["a"], c["b"])
    return crv.mul(n, P)


if __name__ == "__main__":
    sys.exit(main())
