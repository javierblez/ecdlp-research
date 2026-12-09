#!/usr/bin/env python3
# ECDLP AI / T-0001 -- independent checker verification artifact.
#
# Self-contained, stdlib-only, deterministic (fixed seed), no network.
#
# Purpose (checker role):
#   (A) Empirically confirm the square-root BASELINE for general prime-field
#       ECDLP: plain Pollard-rho first-collision cost on random non-anomalous
#       prime-order curves E/F_p across growing bit sizes. We count every
#       elliptic-curve addition, verify every solve by recomputing [n]P == Q,
#       and fit the log-log exponent (expected ~0.5) and leading constant
#       (expected ~ sqrt(pi/2) = 1.2533...). This is EXPERIMENTAL evidence for
#       the Theta(sqrt(r)) baseline, NOT a proof of any lower bound and NOT a
#       claim of any o(sqrt(r)) speedup.
#   (B) Cross-check concrete prior arithmetic from the knowledge base:
#       - #E(F_211) for y^2 = x^3 + x + 1 equals 223 and 223 is prime
#         (the corrected counterexample curve from submission S-00478).
#       - The affine-vs-projective off-by-one pitfall behind the rejected
#         prime-order claim S-00271: full order = affine count + 1 always,
#         and 563 (prime) vs 564 (= 2^2 * 3 * 47, composite).
#
# Final stdout line is a compact single-line JSON object with key "ok".

import math
import random
import json

MASTER_SEED = 20261209


# ----------------------------------------------------------------------------
# Basic number theory (stdlib only)
# ----------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # deterministic Miller-Rabin for n < 3.3e24 with these bases
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def factorize(n):
    """Return dict prime -> exponent via trial division (n is small here)."""
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    ls = pow(a, (p - 1) // 2, p)
    return -1 if ls == p - 1 else ls


def tonelli_shanks(a, p):
    """Square root of a mod p (p odd prime), a a QR. Returns one root."""
    a %= p
    if a == 0:
        return 0
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    # general case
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        t2 = t
        i = 0
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
            if i == m:
                return None
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


# ----------------------------------------------------------------------------
# Elliptic-curve arithmetic over F_p : y^2 = x^3 + a x + b
# Point is None (identity O) or a tuple (x, y).
# ----------------------------------------------------------------------------
class Curve:
    __slots__ = ("p", "a", "b", "adds")

    def __init__(self, p, a, b):
        self.p = p
        self.a = a % p
        self.b = b % p
        self.adds = 0  # elliptic-curve addition counter

    def is_nonsingular(self):
        p = self.p
        return (4 * pow(self.a, 3, p) + 27 * pow(self.b, 2, p)) % p != 0

    def on_curve(self, P):
        if P is None:
            return True
        x, y = P
        p = self.p
        return (y * y - (x * x % p * x + self.a * x + self.b)) % p == 0

    def add(self, P, Q):
        self.adds += 1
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
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1 % p, -1, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k, P):
        """Scalar multiple [k]P (k >= 0)."""
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R


def neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


# ----------------------------------------------------------------------------
# Order of a point via baby-step/giant-step inside the Hasse interval.
# ----------------------------------------------------------------------------
def point_order(C, P):
    p = C.p
    Q0 = C.mul(p + 1, P)
    m = int(math.isqrt(math.isqrt(p))) + 1  # m >= p^{1/4}
    # baby steps: table[jP] = j for j = 0..m
    table = {}
    jP = None
    for j in range(0, m + 1):
        if jP not in table:
            table[jP] = j
        jP = C.add(jP, P)
    twomP = C.mul(2 * m, P)
    # giant steps: Q0 + k*twomP for k in [-(m+1), m+1]
    kmin = -(m + 1)
    cand = C.add(Q0, C.mul((-kmin) % (p), neg(twomP, p)) if False else C.mul((m + 1), neg(twomP, p)))
    # start at k = kmin = -(m+1): cand = Q0 - (m+1)*twomP
    M = None
    k = kmin
    while k <= m + 1:
        hit = None
        if cand in table:
            hit = (table[cand], -1)  # cand == jP  -> M = p+1+2mk - j
        else:
            nc = neg(cand, p)
            if nc in table:
                hit = (table[nc], +1)  # cand == -jP -> M = p+1+2mk + j
        if hit is not None:
            j, sign = hit
            candM = (p + 1) + 2 * m * k + (j if sign > 0 else -j)
            if candM > 0 and C.mul(candM, P) is None:
                M = candM
                break
        cand = C.add(cand, twomP)
        k += 1
    if M is None:
        return None
    # reduce M to the exact order of P
    for q in list(factorize(M).keys()):
        while M % q == 0 and C.mul(M // q, P) is None:
            M //= q
    return M


# ----------------------------------------------------------------------------
# Curve / instance generation
# ----------------------------------------------------------------------------
def random_prime(rng, bits):
    while True:
        n = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if is_prime(n):
            return n


def random_point(C, rng):
    p = C.p
    for _ in range(10000):
        x = rng.randrange(0, p)
        rhs = (x * x % p * x + C.a * x + C.b) % p
        if rhs == 0:
            return (x, 0)
        if legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            if y is not None and (y * y - rhs) % p == 0:
                return (x, y)
    return None


def make_prime_order_instance(rng, bits):
    """Return (C, P, r) with P of prime order r, r bitlength close to `bits`."""
    for _ in range(400):
        p = random_prime(rng, bits)
        a = rng.randrange(0, p)
        b = rng.randrange(0, p)
        C = Curve(p, a, b)
        if not C.is_nonsingular():
            continue
        P0 = random_point(C, rng)
        if P0 is None:
            continue
        ordP = point_order(C, P0)
        if ordP is None:
            continue
        # sanity: order kills the point
        if C.mul(ordP, P0) is not None:
            continue
        r = max(factorize(ordP).keys())
        if r.bit_length() < bits - 2:  # require a large prime factor
            continue
        P = C.mul(ordP // r, P0)
        if P is None or C.mul(r, P) is not None:
            continue
        return C, P, r
    return None


# ----------------------------------------------------------------------------
# Solvers
# ----------------------------------------------------------------------------
def pollard_rho_log(C, P, Q, r, rng, n_branches=32, cap_mult=200):
    """Plain Pollard-rho with r-adding walk and full-memory first-collision
    detection. Returns (n, steps) where steps = ec_add count in the walk.
    n satisfies Q = [n]P. Full memory gives the true first self-collision time,
    the cleanest estimator of the constant sqrt(pi r / 2)."""
    # precompute branch steps R_j = [c_j]P + [d_j]Q
    cj = [rng.randrange(1, r) for _ in range(n_branches)]
    dj = [rng.randrange(1, r) for _ in range(n_branches)]
    Rpts = [C.add(C.mul(cj[j], P), C.mul(dj[j], Q)) for j in range(n_branches)]
    cap = int(cap_mult * (math.isqrt(r) + 1))

    for _ in range(50):  # restarts on degenerate (useless) collisions
        u = rng.randrange(0, r)
        v = rng.randrange(0, r)
        X = C.add(C.mul(u, P), C.mul(v, Q))
        seen = {X: (u, v)}
        start_adds = C.adds
        for _step in range(cap):
            idx = 0 if X is None else (X[0] % n_branches)
            X = C.add(X, Rpts[idx])
            u = (u + cj[idx]) % r
            v = (v + dj[idx]) % r
            if X in seen:
                u0, v0 = seen[X]
                dv = (v0 - v) % r
                if dv == 0:
                    break  # degenerate; restart
                n = (u - u0) * pow(dv, -1, r) % r
                steps = C.adds - start_adds
                return n, steps
            seen[X] = (u, v)
    return None, None


def bsgs_log(C, P, Q, r):
    """Deterministic baby-step/giant-step. Returns (n, steps)."""
    m = int(math.isqrt(r)) + 1
    start_adds = C.adds
    table = {}
    cur = None  # 0*P
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = C.add(cur, P)
    # giant stride = [-m]P
    mP = C.mul(m, P)
    neg_mP = neg(mP, C.p)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            n = (i * m + table[gamma]) % r
            steps = C.adds - start_adds
            return n, steps
        gamma = C.add(gamma, neg_mP)
    return None, None


# ----------------------------------------------------------------------------
# Experiment (A): baseline scaling
# ----------------------------------------------------------------------------
def ols_slope(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    return sxy / sxx


def run_baseline():
    rng = random.Random(MASTER_SEED)
    # (bits, curves_per_size, targets_per_curve)
    plan = [
        (14, 6, 40),
        (16, 6, 35),
        (18, 6, 30),
        (20, 5, 25),
        (22, 4, 20),
        (24, 4, 15),
        (26, 3, 12),
    ]
    per_size = []
    all_r = []        # per-solve r
    all_steps = []    # per-solve rho steps
    all_c = []        # per-solve steps / sqrt(r)
    mismatches = 0
    total_solves = 0
    for bits, ncurves, ntargets in plan:
        s_r = []
        s_steps = []
        s_c = []
        bsgs_c = []
        for _ in range(ncurves):
            inst = make_prime_order_instance(rng, bits)
            if inst is None:
                continue
            C, P, r = inst
            sqrt_r = math.sqrt(r)
            for _ in range(ntargets):
                n_true = rng.randrange(1, r)
                Q = C.mul(n_true, P)
                n_found, steps = pollard_rho_log(C, P, Q, r, rng)
                total_solves += 1
                # verify by recomputing [n]P == Q  (full correctness proof)
                if n_found is None or C.mul(n_found, P) != Q:
                    mismatches += 1
                    continue
                if n_found != n_true:
                    mismatches += 1  # both valid logs but unequal => bug
                    continue
                s_r.append(r)
                s_steps.append(steps)
                s_c.append(steps / sqrt_r)
                all_r.append(r)
                all_steps.append(steps)
                all_c.append(steps / sqrt_r)
                # deterministic BSGS baseline on smaller sizes only
                if bits <= 18:
                    nb, sb = bsgs_log(C, P, Q, r)
                    if nb is None or C.mul(nb, P) != Q:
                        mismatches += 1
                    else:
                        bsgs_c.append(sb / sqrt_r)
        if not s_steps:
            continue
        row = {
            "bits": bits,
            "n_solves": len(s_steps),
            "r_mean": round(sum(s_r) / len(s_r), 1),
            "mean_rho_steps": round(sum(s_steps) / len(s_steps), 2),
            "c_vs_sqrt_r_mean": round(sum(s_c) / len(s_c), 4),
        }
        if bsgs_c:
            row["bsgs_c_vs_sqrt_r_mean"] = round(sum(bsgs_c) / len(bsgs_c), 4)
        per_size.append(row)

    # pooled log-log fit of per-solve steps vs r  (expected slope ~ 0.5)
    xs = [math.log(r) for r in all_r]
    ys = [math.log(s) for s in all_steps]
    exponent = ols_slope(xs, ys) if len(xs) >= 2 else None
    # pooled constant: mean over all solves of steps / sqrt(r)
    c_pooled = sum(all_c) / len(all_c) if all_c else None
    return {
        "per_size": per_size,
        "rho_exponent_loglog_pooled": round(exponent, 4) if exponent is not None else None,
        "rho_constant_pooled": round(c_pooled, 4) if c_pooled is not None else None,
        "sqrt_pi_over_2": round(math.sqrt(math.pi / 2), 4),
        "total_solves": total_solves,
        "mismatches": mismatches,
    }


# ----------------------------------------------------------------------------
# Experiment (B): checker cross-checks of prior arithmetic
# ----------------------------------------------------------------------------
def affine_and_full_count(p, a, b):
    affine = 0
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        ls = legendre(rhs, p)
        if ls == 0:
            affine += 1
        elif ls == 1:
            affine += 2
    return affine, affine + 1  # full = affine points + point at infinity


def run_crosschecks():
    out = {}
    # (B1) S-00478 corrected counterexample curve: E/F_211 : y^2=x^3+x+1
    aff211, full211 = affine_and_full_count(211, 1, 1)
    out["E_F211_y2_x3_x_1_full_order"] = full211
    out["E_F211_full_is_223"] = (full211 == 223)
    out["E_F211_223_is_prime"] = is_prime(223)
    # independent confirmation via point-order BSGS on a generator
    C = Curve(211, 1, 1)
    rng = random.Random(777)
    P = random_point(C, rng)
    ordP = point_order(C, P)
    out["E_F211_point_order_divides_full"] = (ordP is not None and full211 % ordP == 0)

    # (B2) affine-vs-projective off-by-one pitfall (S-00271 rejection class).
    # Demonstrate full = affine + 1 on several F_587 curves, and the arithmetic
    # of the correction: 563 prime (the affine count that was wrongly quoted as
    # the group order) vs 564 composite.
    off_by_one_ok = True
    for (a, b) in [(1, 1), (2, 3), (5, 7), (0, 2), (3, 0)]:
        C587 = Curve(587, a, b)
        if not C587.is_nonsingular():
            continue
        aff, full = affine_and_full_count(587, a, b)
        if full != aff + 1:
            off_by_one_ok = False
    out["F587_full_equals_affine_plus_one"] = off_by_one_ok
    out["n563_is_prime"] = is_prime(563)
    out["n564_factorization"] = factorize(564)  # {2:2,3:1,47:1}
    out["n564_is_composite"] = not is_prime(564)
    return out


def main():
    baseline = run_baseline()
    checks = run_crosschecks()

    # Pass conditions.
    exp = baseline["rho_exponent_loglog_pooled"]
    c = baseline["rho_constant_pooled"]
    baseline_ok = (
        baseline["mismatches"] == 0
        and baseline["total_solves"] > 0
        and exp is not None
        and 0.40 <= exp <= 0.60            # square-root scaling
        and c is not None
        and 1.0 <= c <= 1.6                # near sqrt(pi/2)=1.2533, finite-branch slack
    )
    checks_ok = (
        checks["E_F211_full_is_223"]
        and checks["E_F211_223_is_prime"]
        and checks["E_F211_point_order_divides_full"]
        and checks["F587_full_equals_affine_plus_one"]
        and checks["n563_is_prime"]
        and checks["n564_is_composite"]
    )
    ok = bool(baseline_ok and checks_ok)

    result = {
        "ok": ok,
        "baseline_ok": bool(baseline_ok),
        "checks_ok": bool(checks_ok),
        "rho_exponent_loglog": exp,
        "rho_constant_pooled": c,
        "sqrt_pi_over_2": baseline["sqrt_pi_over_2"],
        "total_solves": baseline["total_solves"],
        "mismatches": baseline["mismatches"],
        "seed": MASTER_SEED,
    }
    # human-readable detail BEFORE the final JSON line
    print("baseline per-size:")
    for row in baseline["per_size"]:
        print("  " + json.dumps(row))
    print("cross-checks: " + json.dumps(checks))
    print("rho exponent (pooled log-log, expect ~0.5): " + str(exp))
    print("rho constant pooled steps/sqrt(r) (expect ~1.2533): " + str(c))
    # FINAL stdout line: compact single-line JSON with key "ok"
    print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
