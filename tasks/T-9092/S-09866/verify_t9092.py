#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9092:
Pollard rho coefficient of variation CV(T) = sqrt((4-pi)/pi) ~= 0.5227
on Teske 16-adding walks vs Pollard's 3-branch walk (+P, x2, +Q).

Curve E/F_65521 : y^2 = x^3 + 17, prime order r = 65353 in [40000, 80000].
Runs 400 identical seeded ECDLP trials (same target k and same random
starting state a0 G + b0 Q per trial) for:
  - Teske 16-adding walk: 16-branch R-adding table M_j = u_j G + v_j Q,
    partition index x mod 16;
  - Pollard 3-branch walk: partition index x mod 3 with branches
    +P, x2, +Q.
Each walk records the exact first-collision step count T via a hash
table and verifies recovered k by k_rec == k_true and [k_rec]G = Q.

Computes mean, sample std, CV(T)=std/mean, mean/sqrt(r), std/sqrt(r),
and tests the Rayleigh-band and elevated 3-branch variance clauses.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite experiment only; no ECDLP complexity/security claim.
"""
import json
import math
import random
import statistics
import sys
import time

SEED = 9092
MOD = 65521
B_CURVE = 17
R_EXPECTED = 65353
N_TRIALS = 400
TESKE_BRANCHES = 16

THEORY_CV = math.sqrt((4.0 - math.pi) / math.pi)
THEORY_STD_OVER_SQRT_R = math.sqrt(2.0 - math.pi / 2.0)
THEORY_MEAN_OVER_SQRT_R = math.sqrt(math.pi / 2.0)


def is_prime_trial(n):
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
        return min(r, p - r)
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
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return min(r, p - r)


def ec_on_curve(P):
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, MOD) + B_CURVE)) % MOD == 0


def ec_neg(P):
    if P is None:
        return None
    return (P[0], (-P[1]) % MOD)


def ec_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % MOD == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % MOD, -1, MOD) % MOD
    else:
        lam = (y2 - y1) * pow((x2 - x1) % MOD, -1, MOD) % MOD
    x3 = (lam * lam - x1 - x2) % MOD
    y3 = (lam * (x1 - x3) - y1) % MOD
    return (x3, y3)


def ec_mul(k, P):
    """Strictly unreduced double-and-add scalar multiplication."""
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P)
        k = -k
    R = None
    Q = P
    m = k
    while m > 0:
        if m & 1:
            R = ec_add(R, Q)
        Q = ec_add(Q, Q)
        m >>= 1
    return R


def exact_curve_order(p, b):
    total = p + 1
    for x in range(p):
        total += legendre((pow(x, 3, p) + b) % p, p)
    return total


def find_generator(p, b):
    for x in range(1, p):
        y = sqrt_mod((pow(x, 3, p) + b) % p, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("no generator found")


def teske_trial(k_true, Q, G, r, rng):
    guide = []
    us = []
    vs = []
    for _ in range(TESKE_BRANCHES):
        while True:
            uj = rng.randrange(1, r)
            vj = rng.randrange(1, r)
            Mj = ec_add(ec_mul(uj, G), ec_mul(vj, Q))
            if Mj is not None:
                guide.append(Mj)
                us.append(uj)
                vs.append(vj)
                break
    a0 = rng.randrange(1, r)
    b0 = rng.randrange(1, r)
    X = ec_add(ec_mul(a0, G), ec_mul(b0, Q))
    a, b = a0, b0
    seen = {X: (0, a, b)}
    step = 0
    while True:
        idx = 0 if X is None else (X[0] & 15)
        X = ec_add(X, guide[idx])
        a = (a + us[idx]) % r
        b = (b + vs[idx]) % r
        step += 1
        if X in seen:
            _tp, ap, bp = seen[X]
            den = (b - bp) % r
            if den == 0:
                return step, False, (a0, b0)
            k_rec = ((ap - a) * pow(den, -1, r)) % r
            ok = (k_rec == k_true and ec_mul(k_rec, G) == Q)
            return step, ok, (a0, b0)
        seen[X] = (step, a, b)


def pollard3_trial(k_true, Q, G, r, a0, b0):
    X = ec_add(ec_mul(a0, G), ec_mul(b0, Q))
    a, b = a0, b0
    seen = {X: (0, a, b)}
    step = 0
    while True:
        idx = 0 if X is None else (X[0] % 3)
        if idx == 0:
            X = ec_add(X, G)
            a = (a + 1) % r
        elif idx == 1:
            X = ec_add(X, X)
            a = (2 * a) % r
            b = (2 * b) % r
        else:
            X = ec_add(X, Q)
            b = (b + 1) % r
        step += 1
        if X in seen:
            _tp, ap, bp = seen[X]
            den = (b - bp) % r
            if den == 0:
                return step, False
            k_rec = ((ap - a) * pow(den, -1, r)) % r
            ok = (k_rec == k_true and ec_mul(k_rec, G) == Q)
            return step, ok
        seen[X] = (step, a, b)


def main():
    t0 = time.perf_counter()
    violations = 0
    p = MOD
    p_prime = is_prime_trial(p)
    r_count = exact_curve_order(p, B_CURVE)
    r_prime = is_prime_trial(r_count)
    in_range = (40000 <= r_count <= 80000)
    r_matches = (r_count == R_EXPECTED)
    G = find_generator(p, B_CURVE)
    g_on = ec_on_curve(G)
    g_order_ok = (ec_mul(r_count, G) is None
                  and ec_mul(r_count - 1, G) == ec_neg(G))
    curve_ok = (p_prime and r_prime and in_range and r_matches and g_on
                and g_order_ok)
    if not curve_ok:
        violations += 1
    r = r_count

    rng = random.Random(SEED)
    teske_steps = []
    pollard_steps = []
    teske_ok = 0
    pollard_ok = 0
    for trial in range(N_TRIALS):
        k_true = rng.randrange(1, r)
        Q = ec_mul(k_true, G)
        if Q is None or not ec_on_curve(Q):
            violations += 1
            continue
        # Teske table and start coefficients are drawn from the seeded
        # stream; Pollard's 3-branch walk uses the same target and exact
        # same starting point X0 = a0 G + b0 Q for a paired trial.
        # We need a0,b0 before both; generate inside helper? Split by
        # pre-drawing from a separate deterministic function here.
        # Re-implement start draw externally by using a helper RNG state:
        # draw a0,b0 from rng after table? To keep both paired, generate
        # table and start via rng inside teske_trial and return a0,b0.
        t_steps, t_ok, start = teske_trial(k_true, Q, G, r, rng)
        a0, b0 = start
        p_steps, p_ok = pollard3_trial(k_true, Q, G, r, a0, b0)
        teske_steps.append(t_steps)
        pollard_steps.append(p_steps)
        if t_ok:
            teske_ok += 1
        else:
            violations += 1
        if p_ok:
            pollard_ok += 1
        else:
            violations += 1

    def stats(vals):
        n = len(vals)
        mean = sum(vals) / n
        std = statistics.stdev(vals) if n > 1 else 0.0
        cv = std / mean if mean else 0.0
        return (mean, std, cv, mean / math.sqrt(r), std / math.sqrt(r))

    tmean, tstd, tcv, tmean_n, tstd_n = stats(teske_steps)
    pmean, pstd, pcv, pmean_n, pstd_n = stats(pollard_steps)

    teske_cv_ok = (0.46 <= tcv <= 0.59)
    teske_std_ok = (0.58 <= tstd_n <= 0.73)
    pollard_mean_threshold = 1.15 * THEORY_MEAN_OVER_SQRT_R
    pollard_mean_ok = (pmean_n > pollard_mean_threshold)
    pollard_std_ok = (pstd_n > 0.74)
    all_solves_ok = (teske_ok == N_TRIALS and pollard_ok == N_TRIALS)
    hypothesis_ok = (
        violations == 0 and curve_ok and all_solves_ok
        and teske_cv_ok and teske_std_ok
        and pollard_mean_ok and pollard_std_ok
    )

    out = {
        "task": "T-9092",
        "seed": SEED,
        "p": p,
        "b": B_CURVE,
        "r": r,
        "r_prime_ok": r_prime,
        "r_in_40000_80000_ok": in_range,
        "g_x": G[0],
        "g_y": G[1],
        "curve_certified": curve_ok,
        "n_trials": N_TRIALS,
        "teske_branches": TESKE_BRANCHES,
        "teske_recoveries": teske_ok,
        "pollard3_recoveries": pollard_ok,
        "teske_mean_steps": round(tmean, 4),
        "teske_std_steps": round(tstd, 4),
        "teske_cv": round(tcv, 6),
        "teske_mean_over_sqrt_r": round(tmean_n, 6),
        "teske_std_over_sqrt_r": round(tstd_n, 6),
        "teske_cv_band_ok": teske_cv_ok,
        "teske_std_band_ok": teske_std_ok,
        "pollard3_mean_steps": round(pmean, 4),
        "pollard3_std_steps": round(pstd, 4),
        "pollard3_cv": round(pcv, 6),
        "pollard3_mean_over_sqrt_r": round(pmean_n, 6),
        "pollard3_std_over_sqrt_r": round(pstd_n, 6),
        "pollard3_mean_threshold_over_sqrt_r": round(
            pollard_mean_threshold, 6),
        "pollard3_mean_gt_1p15_rayleigh_ok": pollard_mean_ok,
        "pollard3_std_gt_0p74_ok": pollard_std_ok,
        "theory_cv_rayleigh": round(THEORY_CV, 6),
        "theory_std_over_sqrt_r": round(THEORY_STD_OVER_SQRT_R, 6),
        "theory_mean_over_sqrt_r": round(THEORY_MEAN_OVER_SQRT_R, 6),
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "computation_ok": violations == 0 and curve_ok and all_solves_ok,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "ok": hypothesis_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        "| walk | mean/sqrt(r) | std/sqrt(r) | CV(T) | recoveries |",
        file=sys.stderr)
    print("|---|---:|---:|---:|---:|", file=sys.stderr)
    print(
        f"| Teske 16-adding | {tmean_n:.6f} | {tstd_n:.6f} | "
        f"{tcv:.6f} | {teske_ok}/{N_TRIALS} |", file=sys.stderr)
    print(
        f"| Pollard 3-branch | {pmean_n:.6f} | {pstd_n:.6f} | "
        f"{pcv:.6f} | {pollard_ok}/{N_TRIALS} |", file=sys.stderr)
    print(
        f"Completed T-9092 in {elapsed:.3f}s; teske mean/sd/cv="
        f"{tmean_n:.4f}/{tstd_n:.4f}/{tcv:.4f} "
        f"(bands cv={teske_cv_ok}, std={teske_std_ok}); "
        f"pollard3 mean/sd/cv={pmean_n:.4f}/{pstd_n:.4f}/{pcv:.4f} "
        f"(mean>{pollard_mean_threshold:.4f}={pollard_mean_ok}, "
        f"std>0.74={pollard_std_ok}); "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if hypothesis_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
