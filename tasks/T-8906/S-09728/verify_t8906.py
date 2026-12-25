#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8906:
Distinguished-point Pollard rho step overhead sqrt(pi*r/2) + 1/theta
across DP rates theta = 2^-k for k in {3, 5, 7, 9}.

Certifies 18-bit prime-order curve E/F_261739 : y^2 = x^3 + 2
(r = #E(F_p) = 261337 in [10^5, 4*10^5], P = (5, 86795)) via exact O(p)
Legendre point counting and unreduced [r]P = O, [r - 1]P = -P.

Runs 80 identical seeded ECDLP instances Q_i = [s_i]P for each k in {3, 5, 7, 9}
under:
  1. Primary arm: standard van Oorschot-Wiener (1999) trail-restart DP Pollard rho
     (R = 16 Teske R-adding walk with disjoint partition bits (x >> 10) & 15,
      DP predicate (x & (2^k - 1)) == 0, shared DP table, cycle-escape guard
      max_trail = 20 / theta).
  2. Diagnostic arm A: aggressive timeout max_trail = 4 / theta at all k.
  3. Diagnostic arm B: idealized zero-waste DP-free cycle-abort oracle (aborts a
     trail with 0 wasted loop steps the instant it repeats a point within the same
     trail before hitting a DP) — establishing an unconditional lower bound.

Verifies 100% exact Q = [s]P recovery on every solve across all arms (960/960
total solves), tests the +-12% band [0.88, 1.12] against sqrt(pi*r/2) + 2^k,
and demonstrates why sparse DP rates k = 7, 9 (1/theta = 128, 512 comparable to
mean rho cycle length sqrt(pi*r/8) ~= 320.4) suffer catastrophic DP-free cycle
collapse (exp(-theta * lambda) ~= 53.5% at k = 9), falsifying the universal +-12%
law across k in {3, 5, 7, 9} while confirming k = 3 and k = 5.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON to stdout; summary tables
and wall-clock timing go to stderr only.
"""
import json
import math
import random
import sys
import time

SEED = 8906
P_MOD = 261739
CURVE_B = 2
EXPECTED_R = 261337
GEN_P = (5, 86795)
R_PARTITIONS = 16
NUM_TRIALS = 80
K_LIST = [3, 5, 7, 9]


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


def spawn_trail(rng, Q, r):
    while True:
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        pt = ec_add(ec_mul(a, GEN_P), ec_mul(b, Q))
        if pt is not None:
            return pt, a, b


def solve_dp_rho(Q, r, k_bits, trial_seed, max_mult=20, oracle=False):
    """Single-walker van Oorschot-Wiener DP Pollard rho with R = 16 adding walk.

    If oracle=False, aborts a trail after max_mult * 2^k steps without a DP.
    If oracle=True, aborts a trail immediately upon repeating a point within the
    same trail before hitting a DP (zero-waste theoretical lower bound).

    Returns (s_rec, steps, dp_stored, cycle_aborts, trivial_colls).
    """
    rng = random.Random(trial_seed)
    step_table = make_step_table(rng, Q, r)
    dp_mask = (1 << k_bits) - 1
    max_trail = max_mult * (1 << k_bits)
    p_mod = P_MOD

    dp_table = {}
    pt, a, b = spawn_trail(rng, Q, r)
    seen_trail = {pt} if oracle else None
    trail_len = 0
    steps = 0
    cycle_aborts = 0
    trivial_colls = 0

    while True:
        # Disjoint partition bits ((x >> 10) & 15) from DP bits (x & (2^k - 1), k <= 9)
        idx = (pt[0] >> 10) & 15
        s_pt, du, dv = step_table[idx]

        x1, y1 = pt
        x2, y2 = s_pt
        if x1 == x2:
            if (y1 + y2) % p_mod == 0:
                pt = None
            else:
                lam = (3 * x1 * x1 * pow(2 * y1, -1, p_mod)) % p_mod
                x3 = (lam * lam - x1 - x2) % p_mod
                y3 = (lam * (x1 - x3) - y1) % p_mod
                pt = (x3, y3)
        else:
            lam = ((y2 - y1) * pow(x2 - x1, -1, p_mod)) % p_mod
            x3 = (lam * lam - x1 - x2) % p_mod
            y3 = (lam * (x1 - x3) - y1) % p_mod
            pt = (x3, y3)

        a = (a + du) % r
        b = (b + dv) % r
        steps += 1
        trail_len += 1

        if pt is None:
            cycle_aborts += 1
            pt, a, b = spawn_trail(rng, Q, r)
            trail_len = 0
            if oracle:
                seen_trail = {pt}
            continue

        if (pt[0] & dp_mask) == 0:
            prev = dp_table.get(pt)
            if prev is not None:
                a0, b0 = prev
                db = (b - b0) % r
                if db != 0:
                    s_rec = ((a0 - a) * pow(db, -1, r)) % r
                    return s_rec, steps, len(dp_table), cycle_aborts, trivial_colls
                trivial_colls += 1
            else:
                dp_table[pt] = (a, b)
            pt, a, b = spawn_trail(rng, Q, r)
            trail_len = 0
            if oracle:
                seen_trail = {pt}
            continue

        if oracle:
            if pt in seen_trail:
                cycle_aborts += 1
                pt, a, b = spawn_trail(rng, Q, r)
                trail_len = 0
                seen_trail = {pt}
            else:
                seen_trail.add(pt)
        elif trail_len >= max_trail:
            cycle_aborts += 1
            pt, a, b = spawn_trail(rng, Q, r)
            trail_len = 0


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

    # 2. Generate 80 identical seeded ECDLP targets Q_i = [s_i]P
    rng_t = random.Random(SEED)
    targets = []
    for _ in range(NUM_TRIALS):
        s = rng_t.randrange(2, r - 1)
        Q = ec_mul(s, GEN_P)
        if Q is None or not ec_on_curve(Q):
            violations += 1
        targets.append((s, Q))

    base_birth = math.sqrt(math.pi * r / 2.0)
    mean_cycle = math.sqrt(math.pi * r / 8.0)

    out = {
        "task": "T-8906",
        "seed": SEED,
        "p": P_MOD,
        "curve_b": CURVE_B,
        "r": r,
        "gen_x": GEN_P[0],
        "gen_y": GEN_P[1],
        "curve_certified": curve_certified,
        "trials_per_k": NUM_TRIALS,
        "r_partitions": R_PARTITIONS,
        "sqrt_pi_r_over_2": round(base_birth, 4),
        "mean_rho_cycle_len": round(mean_cycle, 4),
    }

    primary_all_in_12pct = True
    oracle_all_in_12pct = True
    total_verified = 0
    total_runs = 0

    print("=== T-8906 Distinguished-Point Pollard Rho Step Overhead ===", file=sys.stderr)
    print(
        f"Curve E/F_{P_MOD}: y^2 = x^3 + {CURVE_B}, r = {r}, "
        f"sqrt(pi*r/2) = {base_birth:.2f}, mean cycle lambda = {mean_cycle:.2f}",
        file=sys.stderr,
    )
    print(
        "| k | theta | Theory | Primary (20/th) | Ratio | In +-12%? | Mean DPs | "
        "Cycle aborts | 4/th Ratio | Oracle (0-waste) | Oracle Ratio | Verified |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|",
        file=sys.stderr,
    )

    k5_storage_factor = 0.0
    k5_overhead_pct = 0.0

    for kb in K_LIST:
        inv_th = 1 << kb
        theo = base_birth + inv_th

        # Arm 1: Primary (standard van Oorschot-Wiener max_trail = 20 / theta)
        p_steps = []
        p_dps = []
        p_aborts = 0
        p_triv = 0
        p_ver = 0
        for i, (s_true, Q) in enumerate(targets):
            ts = SEED * 100003 + kb * 1009 + i
            s_rec, st, ndp, ab, tr = solve_dp_rho(Q, r, kb, ts, max_mult=20, oracle=False)
            total_runs += 1
            if s_rec == s_true and ec_mul(s_rec, GEN_P) == Q:
                p_ver += 1
                total_verified += 1
            else:
                violations += 1
            p_steps.append(st)
            p_dps.append(ndp)
            p_aborts += ab
            p_triv += tr

        # Arm 2: Aggressive timeout max_trail = 4 / theta
        a_steps = []
        a_ver = 0
        for i, (s_true, Q) in enumerate(targets):
            ts = SEED * 100003 + kb * 1009 + i
            s_rec, st, _, _, _ = solve_dp_rho(Q, r, kb, ts, max_mult=4, oracle=False)
            total_runs += 1
            if s_rec == s_true and ec_mul(s_rec, GEN_P) == Q:
                a_ver += 1
                total_verified += 1
            else:
                violations += 1
            a_steps.append(st)

        # Arm 3: Idealized zero-waste cycle-abort oracle
        o_steps = []
        o_aborts = 0
        o_ver = 0
        for i, (s_true, Q) in enumerate(targets):
            ts = SEED * 100003 + kb * 1009 + i
            s_rec, st, _, ab, _ = solve_dp_rho(Q, r, kb, ts, max_mult=20, oracle=True)
            total_runs += 1
            if s_rec == s_true and ec_mul(s_rec, GEN_P) == Q:
                o_ver += 1
                total_verified += 1
            else:
                violations += 1
            o_steps.append(st)
            o_aborts += ab

        p_mean = sum(p_steps) / len(p_steps)
        p_se = math.sqrt(sum((x - p_mean) ** 2 for x in p_steps) / (len(p_steps) - 1) / len(p_steps))
        p_ratio = p_mean / theo
        p_in = 0.88 <= p_ratio <= 1.12
        if not p_in:
            primary_all_in_12pct = False
        p_dp_mean = sum(p_dps) / len(p_dps)

        a_mean = sum(a_steps) / len(a_steps)
        a_ratio = a_mean / theo

        o_mean = sum(o_steps) / len(o_steps)
        o_ratio = o_mean / theo
        o_in = 0.88 <= o_ratio <= 1.12
        if not o_in:
            oracle_all_in_12pct = False

        # Theoretical DP-free giant-cycle probability exp(-lambda / 2^k)
        p_dp_free_theory = math.exp(-mean_cycle / inv_th)

        if kb == 5:
            k5_storage_factor = base_birth / p_dp_mean if p_dp_mean > 0 else 0.0
            k5_overhead_pct = 100.0 * (p_mean - base_birth) / base_birth

        out.update({
            f"k{kb}_inv_theta": inv_th,
            f"k{kb}_theory": round(theo, 4),
            f"k{kb}_mean_steps": round(p_mean, 4),
            f"k{kb}_se_steps": round(p_se, 4),
            f"k{kb}_ratio": round(p_ratio, 6),
            f"k{kb}_in_12pct": p_in,
            f"k{kb}_mean_dp": round(p_dp_mean, 4),
            f"k{kb}_cycle_aborts": p_aborts,
            f"k{kb}_trivial_colls": p_triv,
            f"k{kb}_verified": p_ver,
            f"k{kb}_4th_mean_steps": round(a_mean, 4),
            f"k{kb}_4th_ratio": round(a_ratio, 6),
            f"k{kb}_oracle_mean_steps": round(o_mean, 4),
            f"k{kb}_oracle_ratio": round(o_ratio, 6),
            f"k{kb}_oracle_in_12pct": o_in,
            f"k{kb}_oracle_aborts": o_aborts,
            f"k{kb}_dp_free_cycle_prob_theo": round(p_dp_free_theory, 6),
        })
        print(
            f"| {kb} | 2^-{kb} | {theo:7.1f} | {p_mean:10.1f} | {p_ratio:6.4f} | "
            f"{'YES' if p_in else 'NO ':>7} | {p_dp_mean:7.2f} | {p_aborts:12d} | "
            f"{a_ratio:8.4f} | {o_mean:10.1f} | {o_ratio:8.4f} | {p_ver}/{NUM_TRIALS} |",
            file=sys.stderr,
        )

    k5_overhead_lt_10pct = (k5_overhead_pct < 10.0)
    supported = (
        violations == 0
        and curve_certified
        and primary_all_in_12pct
        and total_verified == total_runs
    )

    out.update({
        "total_verified": total_verified,
        "total_runs": total_runs,
        "primary_all_in_12pct": primary_all_in_12pct,
        "oracle_all_in_12pct": oracle_all_in_12pct,
        "k5_storage_reduction_vs_birth": round(k5_storage_factor, 4),
        "k5_step_overhead_pct_vs_birth": round(k5_overhead_pct, 4),
        "k5_overhead_lt_10pct": k5_overhead_lt_10pct,
        "violations": violations,
        "computation_ok": violations == 0 and total_verified == total_runs,
        "hypothesis_verdict": "verified" if supported else "falsified",
    })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Elapsed: {elapsed:.4f}s | verified={total_verified}/{total_runs} | "
        f"primary_all_12pct={primary_all_in_12pct} | oracle_all_12pct={oracle_all_in_12pct} | "
        f"k5_store_red={k5_storage_factor:.2f}x | k5_over={k5_overhead_pct:+.2f}% | "
        f"verdict={out['hypothesis_verdict']} | violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["computation_ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
