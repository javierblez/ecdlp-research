#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8954:
Parallel M-worker distinguished-point Pollard rho linear M x speedup
across M in {1, 2, 4, 8}.

Certifies 18-bit prime-order curve E/F_p : y^2 = x^3 + 2 with
  p = 261739, r = #E(F_p) = 261337 (prime, in [10^5, 4*10^5]), P = (5, 86795)
via exact O(p) Legendre point counting and unreduced [r]P = O, [r-1]P = -P.

Implements van Oorschot-Wiener M-worker lockstep distinguished-point Pollard rho
with DP density theta = 2^-4 (predicate (x & 15) == 0), disjoint R = 16 Teske
R-adding walk partition ((x >> 4) & 15), shared DP table, fresh-random trail
restart upon depositing a DP, and 20/theta = 320 step cycle-escape guard.

Runs 80 identical seeded ECDLP instances Q_i = [k_i]P for each M in {1, 2, 4, 8}
(320 solves total), verifying unreduced [k_rec]P == Q_i on 100% of solves, and
checks:
  - empirical mean per-worker steps in [0.85, 1.15] * (sqrt(pi*r/2)/M + 16)
    for every M in {1, 2, 4, 8};
  - M = 8 vs M = 1 per-worker step speedup >= 5.5x;
  - 100% exact Q = k*P verification (320/320).

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON to stdout; summary table
and wall-clock timing go to stderr only.
"""
import json
import math
import random
import sys
import time

SEED = 8954
P_MOD = 261739
CURVE_B = 2
EXPECTED_R = 261337
GEN_P = (5, 86795)
R_PARTITIONS = 16
DP_MASK = 15          # theta = 2^-4 = 1/16, 1/theta = 16
MAX_TRAIL = 320       # 20 / theta cycle-escape threshold
NUM_TRIALS = 80
WORKERS_LIST = [1, 2, 4, 8]


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def legendre_point_count(p, b):
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def ec_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + CURVE_B)) % P_MOD == 0


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P_MOD)


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P_MOD == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P_MOD)) % P_MOD
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P_MOD)) % P_MOD
    x3 = (lam * lam - x1 - x2) % P_MOD
    y3 = (lam * (x1 - x3) - y1) % P_MOD
    return (x3, y3)


def ec_mul(k, pt):
    """Unreduced binary double-and-add scalar multiplication."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        pt = ec_neg(pt)
        k = -k
    res = None
    acc = pt
    m = k
    while m > 0:
        if m & 1:
            res = ec_add(res, acc)
        acc = ec_add(acc, acc)
        m >>= 1
    return res


def make_step_table(rng, Q, r):
    """Build R = 16 Teske R-adding step tuples (S_j, u_j, v_j)."""
    steps = []
    for _ in range(R_PARTITIONS):
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        pt = ec_add(ec_mul(u, GEN_P), ec_mul(v, Q))
        while pt is None:
            u = rng.randrange(1, r)
            v = rng.randrange(1, r)
            pt = ec_add(ec_mul(u, GEN_P), ec_mul(v, Q))
        steps.append((pt, u, v))
    return steps


def spawn_walker(rng, Q, r):
    while True:
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        pt = ec_add(ec_mul(a, GEN_P), ec_mul(b, Q))
        if pt is not None:
            return [pt, a, b, 0]


def solve_parallel_dp_rho(Q, r, num_workers, trial_seed):
    """Simulate M independent walkers in lockstep with a shared DP table.

    Uses van Oorschot-Wiener trail-restart protocol:
      - Each walker takes 1 R-adding step per lockstep round.
      - Upon hitting a DP ((x & 15) == 0), check shared table:
        * If unseen, store (a, b) and restart walker at fresh random point.
        * If seen with b_new != b_old (mod r), extract k and halt.
        * If seen with b_new == b_old (trivial collision), restart walker.
      - If a trail exceeds MAX_TRAIL = 320 steps without a DP, restart walker.

    Returns (k_rec, per_worker_steps, agg_steps, dp_stored, trivial_colls, restarts).
    """
    rng = random.Random(trial_seed)
    step_table = make_step_table(rng, Q, r)
    walkers = [spawn_walker(rng, Q, r) for _ in range(num_workers)]
    dp_table = {}

    per_worker_steps = 0
    agg_steps = 0
    trivial_colls = 0
    cycle_restarts = 0
    p_mod = P_MOD

    while True:
        per_worker_steps += 1
        for w in range(num_workers):
            pt, a, b, trail_len = walkers[w]
            # Disjoint partition bits ((x >> 4) & 15) from DP bits (x & 15)
            idx = (pt[0] >> 4) & 15
            s_pt, du, dv = step_table[idx]

            # Inline fast affine EC add for speed
            x1, y1 = pt
            x2, y2 = s_pt
            if x1 == x2:
                if (y1 + y2) % p_mod == 0:
                    new_pt = None
                else:
                    lam = (3 * x1 * x1 * pow(2 * y1, -1, p_mod)) % p_mod
                    x3 = (lam * lam - x1 - x2) % p_mod
                    y3 = (lam * (x1 - x3) - y1) % p_mod
                    new_pt = (x3, y3)
            else:
                lam = ((y2 - y1) * pow(x2 - x1, -1, p_mod)) % p_mod
                x3 = (lam * lam - x1 - x2) % p_mod
                y3 = (lam * (x1 - x3) - y1) % p_mod
                new_pt = (x3, y3)

            agg_steps += 1
            a = (a + du) % r
            b = (b + dv) % r
            trail_len += 1

            if new_pt is None:
                walkers[w] = spawn_walker(rng, Q, r)
                continue

            if (new_pt[0] & DP_MASK) == 0:
                prev = dp_table.get(new_pt)
                if prev is not None:
                    a0, b0 = prev
                    db = (b - b0) % r
                    if db != 0:
                        k_rec = ((a0 - a) * pow(db, -1, r)) % r
                        return (
                            k_rec,
                            per_worker_steps,
                            agg_steps,
                            len(dp_table),
                            trivial_colls,
                            cycle_restarts,
                        )
                    trivial_colls += 1
                else:
                    dp_table[new_pt] = (a, b)
                walkers[w] = spawn_walker(rng, Q, r)
            elif trail_len >= MAX_TRAIL:
                cycle_restarts += 1
                walkers[w] = spawn_walker(rng, Q, r)
            else:
                walkers[w] = [new_pt, a, b, trail_len]


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Certify curve E/F_261739 : y^2 = x^3 + 2
    r = legendre_point_count(P_MOD, CURVE_B)
    curve_certified = (
        is_prime(P_MOD)
        and r == EXPECTED_R
        and is_prime(r)
        and 100000 <= r <= 400000
        and ec_on_curve(GEN_P)
        and ec_mul(r, GEN_P) is None
        and ec_mul(r - 1, GEN_P) == ec_neg(GEN_P)
    )
    if not curve_certified:
        violations += 1

    # 2. Generate 80 identical seeded ECDLP targets Q_i = [k_i]P
    rng_targets = random.Random(SEED)
    targets = []
    for _ in range(NUM_TRIALS):
        k = rng_targets.randrange(2, r - 1)
        Q = ec_mul(k, GEN_P)
        if Q is None or not ec_on_curve(Q):
            violations += 1
        targets.append((k, Q))

    base_birth = math.sqrt(math.pi * r / 2.0)
    dp_overhead = 16.0  # 1 / theta for theta = 2^-4

    out = {
        "task": "T-8954",
        "seed": SEED,
        "p": P_MOD,
        "curve_b": CURVE_B,
        "r": r,
        "gen_x": GEN_P[0],
        "gen_y": GEN_P[1],
        "curve_certified": curve_certified,
        "trials_per_m": NUM_TRIALS,
        "r_partitions": R_PARTITIONS,
        "dp_inv_theta": 16,
        "sqrt_pi_r_over_2": round(base_birth, 4),
    }

    mean_steps_by_m = {}
    all_ratios_in_band = True
    total_verified = 0
    total_trials = 0

    print("=== T-8954 Parallel M-Worker DP Pollard Rho Speedup ===", file=sys.stderr)
    print(
        f"Curve E/F_{P_MOD}: y^2 = x^3 + {CURVE_B}, r = {r} (18-bit prime), "
        f"sqrt(pi*r/2) = {base_birth:.2f}, theta = 1/16",
        file=sys.stderr,
    )
    print(
        "| M | Mean steps/worker | SE | Theory (sqrt(pi*r/2)/M + 16) | Ratio | "
        "Speedup vs M=1 | Mean agg steps | Efficiency | Verified |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        file=sys.stderr,
    )

    for m_workers in WORKERS_LIST:
        pw_list = []
        agg_list = []
        dp_total = 0
        triv_total = 0
        restarts_total = 0
        verified_here = 0

        for i, (k_true, Q) in enumerate(targets):
            # Independent deterministic seed per (M, trial)
            trial_seed = SEED * 100003 + m_workers * 1009 + i
            k_rec, pw, agg, n_dp, n_triv, n_rest = solve_parallel_dp_rho(
                Q, r, m_workers, trial_seed
            )
            total_trials += 1
            if k_rec == k_true and ec_mul(k_rec, GEN_P) == Q:
                verified_here += 1
                total_verified += 1
            else:
                violations += 1
            pw_list.append(pw)
            agg_list.append(agg)
            dp_total += n_dp
            triv_total += n_triv
            restarts_total += n_rest

        mean_pw = sum(pw_list) / len(pw_list)
        var_pw = sum((x - mean_pw) ** 2 for x in pw_list) / (len(pw_list) - 1)
        se_pw = math.sqrt(var_pw / len(pw_list))
        mean_agg = sum(agg_list) / len(agg_list)
        theo = base_birth / m_workers + dp_overhead
        ratio = mean_pw / theo
        in_band = 0.85 <= ratio <= 1.15
        if not in_band:
            all_ratios_in_band = False
            violations += 1

        mean_steps_by_m[m_workers] = mean_pw
        speedup = mean_steps_by_m[1] / mean_pw
        efficiency = speedup / m_workers

        out.update({
            f"m{m_workers}_verified": verified_here,
            f"m{m_workers}_mean_per_worker": round(mean_pw, 4),
            f"m{m_workers}_se_per_worker": round(se_pw, 4),
            f"m{m_workers}_theory": round(theo, 4),
            f"m{m_workers}_ratio": round(ratio, 6),
            f"m{m_workers}_in_band": in_band,
            f"m{m_workers}_speedup_vs_m1": round(speedup, 4),
            f"m{m_workers}_mean_agg_steps": round(mean_agg, 4),
            f"m{m_workers}_efficiency": round(efficiency, 4),
            f"m{m_workers}_mean_dp_stored": round(dp_total / NUM_TRIALS, 2),
            f"m{m_workers}_trivial_colls": triv_total,
            f"m{m_workers}_cycle_restarts": restarts_total,
        })
        print(
            f"| {m_workers} | {mean_pw:8.2f} | {se_pw:5.2f} | {theo:8.2f} | "
            f"{ratio:.4f} | {speedup:6.3f}x | {mean_agg:8.2f} | "
            f"{100.0 * efficiency:5.1f}% | {verified_here}/{NUM_TRIALS} |",
            file=sys.stderr,
        )

    speedup_m8 = mean_steps_by_m[1] / mean_steps_by_m[8]
    speedup_m8_ok = (speedup_m8 >= 5.5)
    if not speedup_m8_ok:
        violations += 1

    supported = (
        violations == 0
        and curve_certified
        and all_ratios_in_band
        and speedup_m8_ok
        and total_verified == total_trials == NUM_TRIALS * len(WORKERS_LIST)
    )

    out.update({
        "total_verified": total_verified,
        "total_trials": total_trials,
        "all_ratios_in_0p85_1p15": all_ratios_in_band,
        "speedup_m8_vs_m1": round(speedup_m8, 4),
        "speedup_m8_ge_5p5": speedup_m8_ok,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Elapsed: {elapsed:.4f}s | verified={total_verified}/{total_trials} | "
        f"all_in_band={all_ratios_in_band} | speedup_m8={speedup_m8:.3f}x (>=5.5) | "
        f"verdict={out['hypothesis_verdict']} | violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
