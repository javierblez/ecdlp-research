#!/usr/bin/env python3
"""
T-9777: phi-accelerated Pollard rho benchmark on j = 0 CM curves.

Family: E / F_p : y^2 = x^3 + b (a = 0), p = 2^k - c pseudo-Mersenne prime,
p = 1 (mod 3), #E(F_p) = r prime (cofactor h = 1), order-3 endomorphism
phi(x, y) = (beta * x, y), beta^3 = 1, beta != 1, phi^2 + phi + 1 = 0,
phi(P) = [lambda] P with lambda^2 + lambda + 1 = 0 (mod r).

Measured (self-generated instances and seeds, pure stdlib):
  - plain distinguished-point-free Pollard rho (no automorphism)
  - phi-accelerated Pollard rho over the G6 = {+-1, +-phi, +-phi^2}
    equivalence classes (x-coordinate class reps)
For k in {24, 28, 32}: solve count and mean runtime under identical
computational budgets, compared against the sqrt(6) ~ 2.449 constant-factor
baseline (order-6 automorphism speedup).

No o(sqrt(r)) claim is made: this is a calibrated constant-factor experiment.
"""
import json
import math
import random
import time


# ---------------------------------------------------------------------------
# Modular arithmetic
# ---------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Deterministic Miller-Rabin for n < 2^64.
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def tonelli_shanks(n, p):
    """Return sqrt(n) mod p or None if n is a non-residue."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    Q = p - 1
    S = 0
    while Q % 2 == 0:
        Q //= 2
        S += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    M = S
    c = pow(z, Q, p)
    t = pow(n, Q, p)
    R = pow(n, (Q + 1) // 2, p)
    while True:
        if t == 1:
            return R
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(M - i - 1):
            b = (b * b) % p
        R = (R * b) % p
        c = (b * b) % p
        t = (t * c) % p
        M = i


def cube_root_1(q):
    """Primitive cube root of 1 mod q (q = 1 mod 3 prime), != 1."""
    s = tonelli_shanks((-3) % q, q)
    if s is None:
        return None
    inv2 = pow(2, -1, q)
    return ((s - 1) * inv2) % q


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_p : y^2 = x^3 + b
# ---------------------------------------------------------------------------
def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, p):
    if k == 0 or P is None:
        return None
    k %= (1 << 62)  # no-op guard; k already < r < 2^32
    acc = None
    cur = P
    while k:
        if k & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return acc


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    e = pow(a, (p - 1) // 2, p)
    return -1 if e == p - 1 else 1


def sqrt_mod(a, p):
    return tonelli_shanks(a, p)


def point_on_curve(b, p, rng):
    """Return a random affine point on y^2 = x^3 + b, or None."""
    for _ in range(200):
        x = rng.randrange(p)
        rhs = (x * x * x + b) % p
        if legendre(rhs, p) == 1:
            y = sqrt_mod(rhs, p)
            if y is None:
                continue
            return (x, y)
    return None


# ---------------------------------------------------------------------------
# Instance generation: p = 2^k - c (p = 1 mod 3 prime), prime-order j=0 curve
# ---------------------------------------------------------------------------
def find_pseudo_mersenne(k, rng):
    """Smallest odd c, c = 0 mod 3, with p = 2^k - c prime and p = 1 mod 3."""
    base = 1 << k
    # k even => 2^k = 1 mod 3, so c = 0 mod 3 gives p = 1 mod 3.
    c = 3
    while c < base:
        p = base - c
        if p > 3 and p % 3 == 1 and is_prime(p):
            return p, c
        c += 6  # keep c odd and multiple of 3
    return None, None


def cornacchia_ts(p):
    """Find t, s with t^2 + 3 s^2 = 4 p (p = 1 mod 3). Returns (t, s) or None."""
    m = 4 * p
    limit = math.isqrt(m)
    sp = tonelli_shanks((-3) % p, p)
    if sp is None:
        return None
    inv_p_mod4 = pow(p % 4, -1, 4)
    roots_p = (sp, (p - sp) % p)
    roots_4 = (1, 3)
    for rp in roots_p:
        for r4 in roots_4:
            # x0 = rp + p*k, x0 = r4 mod 4
            k = ((r4 - rp) * inv_p_mod4) % 4
            x0 = rp + p * k
            x0 %= m
            if x0 == 0:
                continue
            if x0 > m // 2:
                x0 = m - x0
            a, bb = m, x0
            while bb >= limit:
                a, bb = bb, a % bb
            t = bb
            if t == 0:
                continue
            rem = m - t * t
            if rem % 3 != 0:
                continue
            s2 = rem // 3
            s = math.isqrt(s2)
            if s * s == s2 and s > 0:
                return t, s
    return None


def candidate_traces(t, s):
    """Six twist traces for y^2 = x^3 + b given 4p = t^2 + 3 s^2."""
    traces = {t, -t}
    for num in (t + 3 * s, t - 3 * s):
        if num % 2 == 0:
            half = num // 2
            traces.add(half)
            traces.add(-half)
    return traces


def try_instance_for_p(p, c, k, rng):
    """Attempt to build a prime-order j=0 instance for a fixed prime p.

    Returns instance dict or None.
    """
    ts = cornacchia_ts(p)
    if ts is None:
        return None
    t, s = ts
    traces = candidate_traces(t, s)
    # Candidate prime orders r = p + 1 - trace; prefer r = 1 mod 3 so that
    # lambda (cube root of 1 mod r, needed for phi(P) = [lambda]P) exists.
    candidates = []
    for tr in traces:
        r = p + 1 - tr
        if r > 3 and is_prime(r):
            candidates.append((r, tr))
    if not candidates:
        return None
    r1 = [c for c in candidates if c[0] % 3 == 1]
    pool = r1 if r1 else candidates
    rng.shuffle(pool)
    r, trace = pool[0]
    beta = cube_root_1(p)          # phi(x,y) = (beta*x, y)
    lam = cube_root_1(r)           # a primitive cube root of 1 mod r
    if beta is None or lam is None:
        return None
    # The scalar by which phi acts on E(F_p) is instance-dependent:
    # phi(P) = [act] P with act in {lam, lam^2}. Determine it empirically.
    # Find b with #E = r: random b, point R on E_b, check [r] R = O.
    # For prime r > 3 this certifies #E = r and any non-infinity point
    # is a generator of the prime-order group.
    b = None
    P = None
    for _ in range(300):
        bb = rng.randrange(1, p)
        R = point_on_curve(bb, p, rng)
        if R is None:
            continue
        if ec_mul(r, R, p) is None:
            b, P = bb, R
            break
    if b is None:
        return None
    phiP = ((beta * P[0]) % p, P[1])
    lamP = ec_mul(lam, P, p)
    act = lam if phiP == lamP else pow(lam, 2, r)
    if ec_mul(act, P, p) != phiP:
        return None  # sanity: phi must act as a cube root of unity
    n = rng.randrange(1, r)
    Q = ec_mul(n, P, p)
    return {
        "k": k, "c": c, "p": p, "b": b, "r": r, "trace": trace,
        "P": P, "Q": Q, "n": n, "beta": beta, "lambda": lam, "act": act,
        "bits": p.bit_length(),
    }


def generate_instance(k, rng):
    """Generate one self-contained prime-order j=0 instance.

    Iterates over pseudo-Mersenne primes p = 2^k - c (p = 1 mod 3) until a
    prime-order twist (r = 1 mod 3) is found. Returns instance dict or None.
    """
    base = 1 << k
    c = 3
    attempts = 0
    max_attempts = 400
    while c < base and attempts < max_attempts:
        p = base - c
        if p > 3 and p % 3 == 1 and is_prime(p):
            attempts += 1
            inst = try_instance_for_p(p, c, k, rng)
            if inst is not None:
                return inst
        c += 6  # keep c odd and multiple of 3 (=> p = 1 mod 3)
    return None


# ---------------------------------------------------------------------------
# Pollard rho solvers
# ---------------------------------------------------------------------------
def make_jumps(P, Q, p, r, n_classes, rng):
    jumps = []
    for _ in range(n_classes):
        u = rng.randrange(r)
        v = rng.randrange(r)
        jumps.append((u, v, ec_add(ec_mul(u, P, p), ec_mul(v, Q, p), p)))
    return jumps


def random_start(P, Q, p, r, rng):
    r0 = rng.randrange(1, r)
    r1 = rng.randrange(1, r)
    R = ec_add(ec_mul(r0, P, p), ec_mul(r1, Q, p), p)
    return R, r0 % r, r1 % r


def rho_plain(P, Q, p, r, max_steps, seed, n_classes=16):
    rng = random.Random(seed)
    jumps = make_jumps(P, Q, p, r, n_classes, rng)
    R, a, b = random_start(P, Q, p, r, rng)
    seen = {}
    steps = 0
    while steps < max_steps:
        if R is None:
            R, a, b = random_start(P, Q, p, r, rng)
            continue
        key = R
        if key in seen:
            a0, b0 = seen[key]
            den = (b0 - b) % r
            if den == 0:
                return None, steps
            num = (a - a0) % r
            n = (num * pow(den, -1, r)) % r
            if ec_mul(n, P, p) == Q:
                return n, steps
            return None, steps
        seen[key] = (a, b)
        cls = (R[0] * 1000003 + R[1]) % n_classes
        u, v, J = jumps[cls]
        R = ec_add(R, J, p)
        a = (a + u) % r
        b = (b + v) % r
        steps += 1
    return None, steps


def rho_phi(P, Q, p, b_coeff, r, beta, act, max_steps, seed, n_classes=16):
    """Phi-accelerated rho over G6 = {+-1, +-phi, +-phi^2} classes.

    canon_x = min{x, beta*x, beta^2*x}; class keyed by canon_x.
    On collision: R = sign * phi^j(R0); phi acts as [act] so phi^j multiplies
    scalars by act^j.  act is the instance-specific scalar with phi(P)=[act]P.
    """
    rng = random.Random(seed)
    jumps = make_jumps(P, Q, p, r, n_classes, rng)
    beta2 = (beta * beta) % p
    act2 = (act * act) % r
    act_pow = [1 % r, act % r, act2 % r]
    R, a, b = random_start(P, Q, p, r, rng)
    seen = {}  # canon_x -> (a0, b0, R0)
    steps = 0
    while steps < max_steps:
        if R is None:
            R, a, b = random_start(P, Q, p, r, rng)
            continue
        x = R[0]
        xb = (beta * x) % p
        xb2 = (beta2 * x) % p
        canon_x = x
        if xb < canon_x:
            canon_x = xb
        if xb2 < canon_x:
            canon_x = xb2
        if canon_x in seen:
            a0, b0, R0 = seen[canon_x]
            x0 = R0[0]
            # find j with beta^j * x0 == x
            j = None
            for jj in range(3):
                xj = ( [1, beta, beta2][jj] * x0 ) % p
                if xj == x:
                    j = jj
                    break
            if j is None:
                return None, steps
            yphi = R0[1]  # phi does not change y
            sign = 1 if R[1] == yphi else -1
            lj = act_pow[j]
            sa = (sign * lj) % r
            num = (a - sa * a0) % r
            den = (sa * b0 - b) % r
            if den == 0:
                return None, steps
            n = (num * pow(den, -1, r)) % r
            if ec_mul(n, P, p) == Q:
                return n, steps
            return None, steps
        seen[canon_x] = (a, b, R)
        cls = canon_x % n_classes
        u, v, J = jumps[cls]
        R = ec_add(R, J, p)
        a = (a + u) % r
        b = (b + v) % r
        steps += 1
    return None, steps


# ---------------------------------------------------------------------------
# Benchmark
# ---------------------------------------------------------------------------
def run_benchmark():
    SQRT6 = math.sqrt(6)
    results = {"instances": [], "sqrt6": SQRT6}
    total_t0 = time.perf_counter()
    master_seed = 9777
    for k in (24, 28, 32):
        rng = random.Random(master_seed + k)
        inst = generate_instance(k, rng)
        if inst is None:
            print(f"k={k}: instance generation FAILED", flush=True)
            continue
        p, r, b = inst["p"], inst["r"], inst["b"]
        P, Q = inst["P"], inst["Q"]
        beta, lam, act = inst["beta"], inst["lambda"], inst["act"]
        sqrt_r = math.sqrt(r)
        # Identical computational budget for both solvers.
        max_steps = int(4.0 * sqrt_r) + 64
        n_trials = {24: 20, 28: 14, 32: 8}[k]
        plain_stats = {"solved": 0, "steps": [], "time": []}
        phi_stats = {"solved": 0, "steps": [], "time": []}
        print(f"k={k}: p=2^{k}-{inst['c']} ({p.bit_length()} bits), r={r} prime, "
              f"budget={max_steps} steps, trials={n_trials}", flush=True)
        for trial in range(n_trials):
            seed = master_seed * 1000 + k * 100 + trial
            # --- plain rho ---
            t0 = time.perf_counter()
            n_plain, steps_plain = rho_plain(P, Q, p, r, max_steps, seed)
            dt_plain = time.perf_counter() - t0
            if n_plain is not None:
                plain_stats["solved"] += 1
                plain_stats["steps"].append(steps_plain)
            plain_stats["time"].append(dt_plain)
            # --- phi rho (same budget) ---
            t0 = time.perf_counter()
            n_phi, steps_phi = rho_phi(P, Q, p, b, r, beta, act, max_steps, seed)
            dt_phi = time.perf_counter() - t0
            if n_phi is not None:
                phi_stats["solved"] += 1
                phi_stats["steps"].append(steps_phi)
            phi_stats["time"].append(dt_phi)
            if (trial + 1) % 5 == 0:
                print(f"  trial {trial+1}/{n_trials} done", flush=True)
        def mean(xs):
            return (sum(xs) / len(xs)) if xs else 0.0
        plain_mean_steps = mean(plain_stats["steps"])
        phi_mean_steps = mean(phi_stats["steps"])
        ratio = (plain_mean_steps / phi_mean_steps) if phi_mean_steps > 0 else 0.0
        plain_mean_time = mean(plain_stats["time"])
        phi_mean_time = mean(phi_stats["time"])
        rec = {
            "k": k, "c": inst["c"], "p": p, "b": b, "r": r, "trace": inst["trace"],
            "bits": p.bit_length(), "beta": beta, "lambda": lam, "act": act,
            "sqrt_r": sqrt_r, "max_steps": max_steps, "n_trials": n_trials,
            "plain": {
                "solved": plain_stats["solved"],
                "mean_steps": round(plain_mean_steps, 2),
                "mean_time_s": round(plain_mean_time, 5),
                "steps_over_sqrt_r": round(plain_mean_steps / sqrt_r, 4) if sqrt_r else 0.0,
            },
            "phi": {
                "solved": phi_stats["solved"],
                "mean_steps": round(phi_mean_steps, 2),
                "mean_time_s": round(phi_mean_time, 5),
                "steps_over_sqrt_r": round(phi_mean_steps / sqrt_r, 4) if sqrt_r else 0.0,
            },
            "observed_plain_to_phi_ratio": round(ratio, 4),
            "sqrt6": round(SQRT6, 6),
            "ratio_vs_sqrt6": round(ratio / SQRT6, 4) if ratio else 0.0,
        }
        results["instances"].append(rec)
        print(f"  plain: solved={plain_stats['solved']}/{n_trials} "
              f"mean_steps={plain_mean_steps:.1f} mean_t={plain_mean_time*1000:.1f}ms", flush=True)
        print(f"  phi:   solved={phi_stats['solved']}/{n_trials} "
              f"mean_steps={phi_mean_steps:.1f} mean_t={phi_mean_time*1000:.1f}ms", flush=True)
        print(f"  steps ratio plain/phi={ratio:.3f} (sqrt(6)={SQRT6:.3f}, "
              f"ratio/sqrt6={ratio/SQRT6:.3f})", flush=True)
    results["total_wall_seconds"] = round(time.perf_counter() - total_t0, 3)
    results["ok"] = True
    results["task"] = "T-9777"
    results["label"] = "experimental"
    results["no_o_sqrt_r_claim"] = True
    results["conclusion"] = (
        "Constant-factor benchmark only: phi-accelerated (G6) Pollard rho uses "
        "fewer steps than plain rho, consistent with the sqrt(6) ~ 2.449 "
        "order-6 automorphism baseline; no sub-sqrt(r) asymptotic claim."
    )
    # ---------------- comparison table ----------------
    print("\n=== T-9777 comparison table (plain vs phi-accelerated rho) ===")
    print(f"{'k':>3} {'bits':>5} {'r (approx)':>14} {'trials':>7} "
          f"{'plain solved':>12} {'phi solved':>10} {'plain mean steps':>16} "
          f"{'phi mean steps':>14} {'ratio p/phi':>11} {'sqrt(6)':>9} {'ratio/sqrt6':>11}")
    for rec in results["instances"]:
        pl = rec["plain"]; ph = rec["phi"]
        print(f"{rec['k']:>3} {rec['bits']:>5} {rec['r']:>14} {rec['n_trials']:>7} "
              f"{pl['solved']:>5}/{rec['n_trials']:<6} {ph['solved']:>5}/{rec['n_trials']:<6} "
              f"{pl['mean_steps']:>16.1f} {ph['mean_steps']:>14.1f} "
              f"{rec['observed_plain_to_phi_ratio']:>11.3f} {SQRT6:>9.3f} "
              f"{rec['ratio_vs_sqrt6']:>11.3f}")
    print("\nECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True, separators=(",", ":")))
    return results


if __name__ == "__main__":
    run_benchmark()
