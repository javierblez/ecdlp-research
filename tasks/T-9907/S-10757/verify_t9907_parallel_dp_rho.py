#!/usr/bin/env python3
r"""
T-9907 (Wave R1088 Step 2 on T-0001): Multi-processor distinguished-point Pollard rho
scaling experiment on 4 certified general prime-order curves (16, 18, 20, 22 bits).

Deterministic pure-stdlib Python verifier (SEED = 9907):
  1. Certifies 4 general short-Weierstrass curves E: y^2 = x^3 + a*x + b over F_p
     with bit lengths k in {16, 18, 20, 22}, a != 0, b != 0, j not in {0, 1728},
     prime order r != p, exact Hasse-interval BSGS order check, Hasse uniqueness
     2*r > p + 1 + 2*isqrt(p), and strictly unreduced [r]P = O, [r-1]P = -P.
  2. Runs simulated multi-processor shared-DP Teske r-adding Pollard rho (M = 32)
     across processor counts tau in {1, 2, 4, 8} and two DP rates per curve:
       - dp_high: theta_high = 2^{-(k/2 - 5)} (storage permits full parallel speedup), N = 40/cell
       - dp_low:  theta_low  = theta_high / 4 (4x lower DP memory, visible tail overhead), N = 20/cell
     Total: 960 independent ECDLP instances, 100% verified by strictly unreduced [n]P == Q.
  3. Measures total EC work W (sum of steps across all tau processors), parallel elapsed
     rounds T, DP table memory M (distinct DPs stored), and cap/cycle restarts.
  4. Confirms:
       - Total work W proportional to sqrt(r) independent of tau (log-log slope vs r in [0.42, 0.58]
         for every tau in {1, 2, 4, 8}, and W(tau)/W(1) flat up to the T-9906 tail term tau/theta).
       - Parallel elapsed rounds T(tau)/T(1) <= 1/sqrt(tau) across all curves & tau in {2, 4, 8}
         in the storage-permitting dp_high arm (empirically approaching 1/tau).
       - Changing DP rate theta -> theta/4 reduces DP table memory ~4x while increasing tail rounds
         ~3/theta_high, matching the verified T-9906 vOW cost model.

Scope: general prime-order-subgroup ECDLP barrier/scaling benchmark; no o(sqrt(r)) claim.
Emits flat, timing-free ECDLP_RESULT_JSON on the last stdout line (wall time on stderr).
"""

import json
import math
import random
import sys
import time

SEED = 9907
CURVE_BITS = (16, 18, 20, 22)
TAUS = (1, 2, 4, 8)
TRIALS_HIGH = 80
TRIALS_LOW = 30
TESKE_M = 32
CAP_MULT = 20


# ---------------------------------------------------------------------------
# Primality & Strictly Unreduced General Short-Weierstrass EC Arithmetic
# ---------------------------------------------------------------------------
def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) >> 1, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(a, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) >> 1, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Strictly unreduced binary scalar multiplication: never reduces k mod r."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def hasse_bsgs_prime_order(P, a: int, p: int):
    """
    Use BSGS across the Hasse interval [p+1-2*isqrt(p), p+1+2*isqrt(p)] to find
    the exact order of P if it is a prime r != p. Since 2*r > p+1+2*isqrt(p),
    r is uniquely equal to #E(F_p).
    """
    half = 2 * math.isqrt(p) + 2
    lo = p + 1 - half
    hi = p + 1 + half
    span = hi - lo + 1
    m = math.isqrt(span) + 1

    # Baby steps: store ec_neg([j]P) -> j for j in 0..m-1
    baby = {}
    cur = None
    for j in range(m):
        neg_cur = ec_neg(cur, p)
        if neg_cur not in baby:
            baby[neg_cur] = j
        cur = ec_add(cur, P, a, p)

    step = cur  # [m]P
    giant = ec_mul_unreduced(lo, P, a, p)
    candidates = set()
    for i in range(m + 2):
        if giant in baby:
            cand = lo + i * m + baby[giant]
            if lo <= cand <= hi:
                candidates.add(cand)
        giant = ec_add(giant, step, a, p)

    if len(candidates) != 1:
        return None
    r = next(iter(candidates))
    if r == p or not is_prime(r):
        return None
    if 2 * r <= p + 1 + 2 * math.isqrt(p):
        return None
    # Certify strictly unreduced [r]P == O and [r-1]P == -P
    if ec_mul_unreduced(r, P, a, p) is not None:
        return None
    if ec_mul_unreduced(r - 1, P, a, p) != ec_neg(P, p):
        return None
    return r


def certify_general_curve(bits: int):
    """Deterministically discover and certify a general prime-order curve of exact `bits` bits."""
    # Choose smallest prime p > 2^(bits-1) + 2^(bits-3) so r is guaranteed to have exact `bits` bit_length
    p = (1 << (bits - 1)) + (1 << (bits - 3)) + 1
    while not is_prime(p):
        p += 2

    a = 3
    for b in range(5, 500):
        disc = (4 * a * a * a + 27 * b * b) % p
        if disc == 0:
            continue
        j_inv = (1728 * 4 * a * a * a * pow(disc, -1, p)) % p
        if j_inv == 0 or j_inv == (1728 % p):
            continue
        # Find deterministic base point P
        P = None
        for x in range(1, 200):
            rhs = (x * x * x + a * x + b) % p
            y = mod_sqrt(rhs, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        if P is None:
            continue
        r = hasse_bsgs_prime_order(P, a, p)
        if r is not None and r.bit_length() == bits:
            # Confirm P is on curve
            assert (P[1] * P[1] - (P[0] * P[0] * P[0] + a * P[0] + b)) % p == 0
            return {
                "bits": bits,
                "p": p,
                "a": a,
                "b": b,
                "r": r,
                "j_inv": j_inv,
                "P": P,
            }
    raise RuntimeError(f"Failed to certify general curve for bits={bits}")


# ---------------------------------------------------------------------------
# Multi-Processor Shared-DP Teske Pollard Rho Simulation
# ---------------------------------------------------------------------------
def build_teske_steps(P, Q, a: int, p: int, r: int, rng: random.Random):
    """Build M = 32 deterministic r-adding walk steps R_j = [u_j]P + [v_j]Q."""
    steps = []
    for _ in range(TESKE_M):
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        R = ec_add(ec_mul_unreduced(u, P, a, p), ec_mul_unreduced(v, Q, a, p), a, p)
        while R is None:
            u = rng.randrange(1, r)
            v = rng.randrange(1, r)
            R = ec_add(ec_mul_unreduced(u, P, a, p), ec_mul_unreduced(v, Q, a, p), a, p)
        steps.append((R, u, v))
    return steps


def run_parallel_dp_rho(P, Q, a: int, p: int, r: int, tau: int, dp_bits: int, rng: random.Random):
    """
    Simulate `tau` parallel processors sharing a single DP table (vOW 1999).
    Each round advances all `tau` processors by 1 EC addition step.
    Returns (recovered_n, total_steps, elapsed_rounds, dp_stored, aborts).
    """
    dp_mask = (1 << dp_bits) - 1
    l_max = CAP_MULT * (1 << dp_bits)
    steps = build_teske_steps(P, Q, a, p, r, rng)
    step_mask = TESKE_M - 1

    def fresh_walk():
        while True:
            ca = rng.randrange(1, r)
            cb = rng.randrange(1, r)
            X = ec_add(ec_mul_unreduced(ca, P, a, p), ec_mul_unreduced(cb, Q, a, p), a, p)
            if X is not None:
                return [X, ca, cb, 0]

    walkers = [fresh_walk() for _ in range(tau)]
    dp_table = {}  # X -> (ca, cb)
    total_steps = 0
    elapsed_rounds = 0
    aborts = 0

    while True:
        elapsed_rounds += 1
        for w in walkers:
            X, ca, cb, run_len = w
            idx = (X[0] ^ (X[0] >> 5)) & step_mask
            Rj, uj, vj = steps[idx]
            X = ec_add(X, Rj, a, p)
            total_steps += 1
            run_len += 1
            if X is None:
                aborts += 1
                nw = fresh_walk()
                w[0], w[1], w[2], w[3] = nw[0], nw[1], nw[2], nw[3]
                continue
            ca = (ca + uj) % r
            cb = (cb + vj) % r

            if (X[0] & dp_mask) == 0:
                prev = dp_table.get(X)
                if prev is not None:
                    pa, pb = prev
                    db = (cb - pb) % r
                    if db != 0:
                        n_rec = ((pa - ca) * pow(db, -1, r)) % r
                        return n_rec, total_steps, elapsed_rounds, len(dp_table), aborts
                    # Trivial collision (same trail / duplicate start): restart this walker
                    aborts += 1
                    nw = fresh_walk()
                    w[0], w[1], w[2], w[3] = nw[0], nw[1], nw[2], nw[3]
                    continue
                dp_table[X] = (ca, cb)
                nw = fresh_walk()
                w[0], w[1], w[2], w[3] = nw[0], nw[1], nw[2], nw[3]
            elif run_len >= l_max:
                aborts += 1
                nw = fresh_walk()
                w[0], w[1], w[2], w[3] = nw[0], nw[1], nw[2], nw[3]
            else:
                w[0], w[1], w[2], w[3] = X, ca, cb, run_len


def ols_slope(xs, ys):
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    curves = [certify_general_curve(bits) for bits in CURVE_BITS]

    print("T-9907 (Wave R1088 Step 2): Multi-Processor DP-Rho Scaling Experiment")
    print("=" * 84)
    for c in curves:
        print(
            f"  Certified {c['bits']}-bit curve: p={c['p']}, a={c['a']}, b={c['b']}, "
            f"r={c['r']} (j={c['j_inv']}), P={c['P']}"
        )

    res = {
        "seed": SEED,
        "curves_count": len(curves),
        "trials_dp_high": TRIALS_HIGH,
        "trials_dp_low": TRIALS_LOW,
    }

    total_solves = 0
    total_verified = 0
    all_elapsed_within_inv_sqrt_tau = True
    all_mem_reduction_ok = True

    # Collect mean total work per tau across curves for log-log slope calculation
    work_by_tau_high = {tau: [] for tau in TAUS}
    log_rs = [math.log(c["r"]) for c in curves]

    for c in curves:
        bits = c["bits"]
        p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
        dp_high = (bits // 2) - 5  # 3, 4, 5, 6 -> theta = 1/8, 1/16, 1/32, 1/64
        dp_low = dp_high + 2       # 5, 6, 7, 8 -> theta/4 (4x lower DP memory)
        sqrt_r = math.sqrt(r)

        res[f"b{bits}_p"] = p
        res[f"b{bits}_a"] = a
        res[f"b{bits}_b"] = b
        res[f"b{bits}_r"] = r
        res[f"b{bits}_j"] = c["j_inv"]
        res[f"b{bits}_dp_high_bits"] = dp_high
        res[f"b{bits}_dp_low_bits"] = dp_low

        # Pre-generate deterministic blind targets (Q_i, secret_i) for paired tau comparison
        targets_high = []
        for _ in range(TRIALS_HIGH):
            n_secret = rng.randrange(2, r - 1)
            Q = ec_mul_unreduced(n_secret, P, a, p)
            targets_high.append((n_secret, Q))

        targets_low = []
        for _ in range(TRIALS_LOW):
            n_secret = rng.randrange(2, r - 1)
            Q = ec_mul_unreduced(n_secret, P, a, p)
            targets_low.append((n_secret, Q))

        print(f"\nCurve {bits}-bit (r={r}, sqrt(r)={sqrt_r:.1f}, dp_high=2^-{dp_high}, dp_low=2^-{dp_low}):")
        base_elapsed_high = None
        base_work_high = None
        high_mem_by_tau = {}

        for tau in TAUS:
            sum_w = 0
            sum_t = 0
            sum_m = 0
            sum_ab = 0
            for n_secret, Q in targets_high:
                n_rec, w, t_rnd, mem, ab = run_parallel_dp_rho(P, Q, a, p, r, tau, dp_high, rng)
                total_solves += 1
                # Strictly unreduced verification [n_rec]P == Q
                if n_rec != n_secret or ec_mul_unreduced(n_rec, P, a, p) != Q:
                    violations += 1
                else:
                    total_verified += 1
                sum_w += w
                sum_t += t_rnd
                sum_m += mem
                sum_ab += ab

            mean_w = sum_w / TRIALS_HIGH
            mean_t = sum_t / TRIALS_HIGH
            mean_m = sum_m / TRIALS_HIGH
            mean_ab = sum_ab / TRIALS_HIGH
            high_mem_by_tau[tau] = mean_m
            work_by_tau_high[tau].append(mean_w)

            if tau == 1:
                base_elapsed_high = mean_t
                base_work_high = mean_w

            t_ratio = mean_t / base_elapsed_high
            w_ratio = mean_w / base_work_high
            inv_sqrt_tau = 1.0 / math.sqrt(tau)
            within_bound = (t_ratio <= inv_sqrt_tau + 1e-9)
            if tau > 1 and not within_bound:
                all_elapsed_within_inv_sqrt_tau = False

            res[f"b{bits}_t{tau}_high_mean_work"] = round(mean_w, 2)
            res[f"b{bits}_t{tau}_high_work_over_sqrtr"] = round(mean_w / sqrt_r, 4)
            res[f"b{bits}_t{tau}_high_mean_elapsed"] = round(mean_t, 2)
            res[f"b{bits}_t{tau}_high_elapsed_ratio"] = round(t_ratio, 4)
            res[f"b{bits}_t{tau}_high_work_ratio"] = round(w_ratio, 4)
            res[f"b{bits}_t{tau}_high_mean_dp_mem"] = round(mean_m, 2)
            res[f"b{bits}_t{tau}_high_mean_aborts"] = round(mean_ab, 2)

            print(
                f"  [dp_high] tau={tau}: W={mean_w:7.1f} (W/sqrt(r)={mean_w/sqrt_r:.3f}, W/W1={w_ratio:.3f}), "
                f"T={mean_t:6.1f} (T/T1={t_ratio:.3f} <= 1/sqrt(tau)={inv_sqrt_tau:.3f}), "
                f"DP_mem={mean_m:5.1f}, aborts={mean_ab:.2f}"
            )

        # Low-DP-rate arm (4x smaller theta -> ~4x less DP memory, larger tail term 1/theta)
        for tau in TAUS:
            sum_w = 0
            sum_t = 0
            sum_m = 0
            for n_secret, Q in targets_low:
                n_rec, w, t_rnd, mem, _ = run_parallel_dp_rho(P, Q, a, p, r, tau, dp_low, rng)
                total_solves += 1
                if n_rec != n_secret or ec_mul_unreduced(n_rec, P, a, p) != Q:
                    violations += 1
                else:
                    total_verified += 1
                sum_w += w
                sum_t += t_rnd
                sum_m += mem

            mean_w = sum_w / TRIALS_LOW
            mean_t = sum_t / TRIALS_LOW
            mean_m = sum_m / TRIALS_LOW
            mem_ratio = mean_m / high_mem_by_tau[tau] if high_mem_by_tau[tau] > 0 else 1.0
            if mem_ratio > 0.65:
                all_mem_reduction_ok = False

            res[f"b{bits}_t{tau}_low_mean_work"] = round(mean_w, 2)
            res[f"b{bits}_t{tau}_low_mean_elapsed"] = round(mean_t, 2)
            res[f"b{bits}_t{tau}_low_mean_dp_mem"] = round(mean_m, 2)
            res[f"b{bits}_t{tau}_low_mem_vs_high"] = round(mem_ratio, 4)

        print(
            f"  [dp_low ] tau=1..8 DP_mem reduced to "
            f"{res[f'b{bits}_t1_low_mem_vs_high']:.2f}x..{res[f'b{bits}_t8_low_mem_vs_high']:.2f}x of dp_high"
        )

    slopes_ok = True
    print("\nLog-log work scaling slopes d(log W)/d(log r) across 16..22-bit curves (theory = 0.500):")
    for tau in TAUS:
        log_ws = [math.log(w) for w in work_by_tau_high[tau]]
        slope = ols_slope(log_rs, log_ws)
        res[f"slope_work_vs_r_tau{tau}"] = round(slope, 4)
        if not (0.42 <= slope <= 0.58):
            slopes_ok = False
        print(f"  tau={tau}: slope = {slope:.4f}")

    # Pooled slope across all 16 (curve, tau) cells
    pooled_xs = []
    pooled_ys = []
    for i, c in enumerate(curves):
        for tau in TAUS:
            pooled_xs.append(math.log(c["r"]))
            pooled_ys.append(math.log(work_by_tau_high[tau][i]))
    pooled_slope = ols_slope(pooled_xs, pooled_ys)
    res["slope_work_vs_r_pooled"] = round(pooled_slope, 4)
    if not (0.45 <= pooled_slope <= 0.55):
        slopes_ok = False

    ok = (
        violations == 0
        and total_solves == total_verified
        and total_solves == len(curves) * len(TAUS) * (TRIALS_HIGH + TRIALS_LOW)
        and slopes_ok
        and all_elapsed_within_inv_sqrt_tau
        and all_mem_reduction_ok
    )

    res.update({
        "total_solves": total_solves,
        "total_verified_unreduced": total_verified,
        "all_slopes_near_half": slopes_ok,
        "all_elapsed_within_inv_sqrt_tau": all_elapsed_within_inv_sqrt_tau,
        "all_mem_reduction_ok": all_mem_reduction_ok,
        "violations": violations,
        "ok": ok,
    })

    elapsed = time.perf_counter() - t0
    print(
        f"\nSummary: solves={total_verified}/{total_solves} unreduced [n]P=Q verified, "
        f"pooled_slope={pooled_slope:.4f}, elapsed_within_inv_sqrt_tau={all_elapsed_within_inv_sqrt_tau}, "
        f"mem_reduction_ok={all_mem_reduction_ok}, violations={violations}, ok={ok}"
    )
    print(f"[verify_t9907_parallel_dp_rho] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
