#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8525:
Pollard's rho 3-branch walk vs. Teske r-adding walks (r in {4, 8, 16, 32})
on certified prime-order curves of orders N ~= 2^20 and N ~= 2^18.
"""

import json
import math
import random


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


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
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Exact binary double-and-add with NO modular reduction of k."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def certify_curve(p: int, a: int, b: int, N: int, G) -> int:
    violations = 0
    if not is_prime(p) or not is_prime(N):
        violations += 1
    disc = (4 * a * a * a + 27 * b * b) % p
    if disc == 0:
        violations += 1
    if not on_curve(G, a, b, p):
        violations += 1
    # Hasse bound check: |p + 1 - N| <= 2 * sqrt(p)
    if abs(p + 1 - N) > 2 * math.isqrt(p) + 1:
        violations += 1
    # Unreduced order verification: [N]G = O and [N - 1]G = -G
    if ec_mul_unreduced(N, G, a, p) is not None:
        violations += 1
    neg_G = (G[0], (-G[1]) % p)
    if ec_mul_unreduced(N - 1, G, a, p) != neg_G:
        violations += 1
    return violations


def make_step_fn(name: str, r: int, Q, G, a: int, p: int, N: int, rng: random.Random):
    salt = rng.getrandbits(64)
    if name == "pollard_3":
        def step(P, ca: int, cb: int):
            if P is None:
                return ec_add(P, G, a, p), (ca + 1) % N, cb
            br = (((P[0] ^ salt) * 0x9E3779B97F4A7C15) >> 32) % 3
            if br == 0:
                return ec_add(P, G, a, p), (ca + 1) % N, cb
            elif br == 1:
                return ec_add(P, P, a, p), (2 * ca) % N, (2 * cb) % N
            else:
                return ec_add(P, Q, a, p), ca, (cb + 1) % N
        return step
    else:
        tbl = []
        for _ in range(r):
            u = rng.randrange(1, N)
            v = rng.randrange(1, N)
            R = ec_add(ec_mul_unreduced(u, G, a, p), ec_mul_unreduced(v, Q, a, p), a, p)
            tbl.append((R, u, v))
        rm = r - 1
        def step(P, ca: int, cb: int):
            x = 0 if P is None else P[0]
            R, u, v = tbl[(((x ^ salt) * 0x9E3779B97F4A7C15) >> 48) & rm]
            return ec_add(P, R, a, p), (ca + u) % N, (cb + v) % N
        return step


def run_curve_benchmark(label: str, p: int, a: int, b: int, N: int, G, n_trials: int, seed: int):
    baseline = math.sqrt(math.pi * N / 2.0)
    rng = random.Random(seed)
    targets = []
    for _ in range(n_trials):
        k_true = rng.randrange(2, N - 1)
        Q = ec_mul_unreduced(k_true, G, a, p)
        targets.append((k_true, Q))

    families = [("pollard_3", 3), ("teske_4", 4), ("teske_8", 8), ("teske_16", 16), ("teske_32", 32)]
    dp_mask = 15  # 1/16 distinguished-point density (overhead ~16 steps)
    stats = {}
    violations = 0
    total_solved = 0
    total_verified = 0

    for name, r in families:
        coll_steps = []
        dp_steps = []
        degen_restarts = 0
        for k_true, Q in targets:
            step = make_step_fn(name, r, Q, G, a, p, N, rng)
            acc_coll = 0
            acc_dp = 0
            while True:
                a0 = rng.randrange(1, N)
                b0 = rng.randrange(1, N)
                P = ec_add(ec_mul_unreduced(a0, G, a, p), ec_mul_unreduced(b0, Q, a, p), a, p)
                ca, cb = a0, b0
                seen = {P: (0, ca, cb)}
                dp_seen = {}
                if P is not None and (P[0] & dp_mask) == 0:
                    dp_seen[P] = (0, ca, cb)
                t = 0
                first_coll = None
                dp_coll = None
                step_cap = int(20 * baseline)
                while first_coll is None or dp_coll is None:
                    P, ca, cb = step(P, ca, cb)
                    t += 1
                    if first_coll is None:
                        if P in seen:
                            s_prev, a_prev, b_prev = seen[P]
                            first_coll = (t, s_prev, a_prev, b_prev, ca, cb)
                        else:
                            seen[P] = (t, ca, cb)
                    if dp_coll is None and P is not None and (P[0] & dp_mask) == 0:
                        if P in dp_seen:
                            s_dp, ad_prev, bd_prev = dp_seen[P]
                            dp_coll = (t, s_dp, ad_prev, bd_prev, ca, cb)
                        else:
                            dp_seen[P] = (t, ca, cb)
                    if t >= step_cap and first_coll is not None:
                        if dp_coll is None:
                            dp_coll = first_coll
                        break
                t_c, _, a1, b1, a2, b2 = first_coll
                db = (b2 - b1) % N
                if db == 0:
                    degen_restarts += 1
                    acc_coll += t_c
                    acc_dp += dp_coll[0]
                    continue
                k_rec = ((a1 - a2) * pow(db, -1, N)) % N
                total_solved += 1
                if ec_mul_unreduced(k_rec, G, a, p) == Q and k_rec == k_true:
                    total_verified += 1
                else:
                    violations += 1
                # Also verify DP-collision discrete log recovery when distinct
                _, _, da1, db1, da2, db2 = dp_coll
                ddb = (db2 - db1) % N
                if ddb != 0:
                    k_dp = ((da1 - da2) * pow(ddb, -1, N)) % N
                    if ec_mul_unreduced(k_dp, G, a, p) != Q:
                        violations += 1
                coll_steps.append(acc_coll + t_c)
                dp_steps.append(acc_dp + dp_coll[0])
                break

        mean_c = sum(coll_steps) / len(coll_steps)
        se_c = math.sqrt(sum((x - mean_c) ** 2 for x in coll_steps) / (len(coll_steps) * (len(coll_steps) - 1)))
        mean_dp = sum(dp_steps) / len(dp_steps)
        ratio = mean_c / baseline
        ci_half = 1.96 * se_c / baseline
        stats[name] = {
            "ratio": ratio,
            "ci_lo": ratio - ci_half,
            "ci_hi": ratio + ci_half,
            "dp_ratio": mean_dp / baseline,
            "degen": degen_restarts,
        }

    return stats, total_solved, total_verified, violations, baseline


def run_floyd_crosscheck(p: int, a: int, N: int, G, n_trials: int, seed: int):
    """Independent live Floyd tortoise-and-hare verification on 60 trials per family."""
    baseline = math.sqrt(math.pi * N / 2.0)
    rng = random.Random(seed)
    families = [("pollard_3", 3), ("teske_4", 4), ("teske_8", 8), ("teske_16", 16), ("teske_32", 32)]
    solved = 0
    verified = 0
    violations = 0
    floyd_ratios = {}

    for name, r in families:
        iters = []
        for _ in range(n_trials):
            k_true = rng.randrange(2, N - 1)
            Q = ec_mul_unreduced(k_true, G, a, p)
            step = make_step_fn(name, r, Q, G, a, p, N, rng)
            while True:
                a0 = rng.randrange(1, N)
                b0 = rng.randrange(1, N)
                P0 = ec_add(ec_mul_unreduced(a0, G, a, p), ec_mul_unreduced(b0, Q, a, p), a, p)
                Pt, at, bt = P0, a0, b0
                Ph, ah, bh = P0, a0, b0
                i = 0
                while True:
                    Pt, at, bt = step(Pt, at, bt)
                    Ph, ah, bh = step(Ph, ah, bh)
                    Ph, ah, bh = step(Ph, ah, bh)
                    i += 1
                    if Pt == Ph:
                        break
                db = (bh - bt) % N
                if db == 0:
                    continue
                k_rec = ((at - ah) * pow(db, -1, N)) % N
                solved += 1
                if ec_mul_unreduced(k_rec, G, a, p) == Q and k_rec == k_true:
                    verified += 1
                else:
                    violations += 1
                iters.append(i)
                break
        # Note: Floyd requires 3*i group ops; for random mapping E[i]/sqrt(pi*N/2) = 0.8225
        floyd_ratios[name] = (sum(iters) / len(iters)) / baseline
    return floyd_ratios, solved, verified, violations


def main() -> None:
    # Certified prime-order general curves (a = 3, b != 0, j not in {0, 1728})
    p20, a20, b20, N20, G20 = 1048583, 3, 6, 1047667, (4, 586476)
    p18, a18, b18, N18, G18 = 262147, 3, 16, 262027, (5, 211327)

    violations = 0
    violations += certify_curve(p20, a20, b20, N20, G20)
    violations += certify_curve(p18, a18, b18, N18, G18)

    n_trials_20 = 500
    n_trials_18 = 500
    n_floyd = 60

    s20, sol20, ver20, v20, base20 = run_curve_benchmark("c20", p20, a20, b20, N20, G20, n_trials_20, 20261225)
    s18, sol18, ver18, v18, base18 = run_curve_benchmark("c18", p18, a18, b18, N18, G18, n_trials_18, 20261226)
    fl18, sol_fl, ver_fl, v_fl = run_floyd_crosscheck(p18, a18, N18, G18, n_floyd, 20261227)
    violations += v20 + v18 + v_fl

    # Hypothesis threshold checks on primary N ~= 2^20 and companion N ~= 2^18 curves
    r4_exceeds_145_c20 = s20["teske_4"]["ratio"] > 1.45
    r4_ci_below_145_c20 = s20["teske_4"]["ci_hi"] < 1.45
    r4_exceeds_145_c18 = s18["teske_4"]["ratio"] > 1.45
    r4_ci_below_145_c18 = s18["teske_4"]["ci_hi"] < 1.45

    r16_in_band_c20 = 0.95 <= s20["teske_16"]["ratio"] <= 1.08
    r32_in_band_c20 = 0.95 <= s20["teske_32"]["ratio"] <= 1.08
    r16_in_band_c18 = 0.95 <= s18["teske_16"]["ratio"] <= 1.08
    r32_in_band_c18 = 0.95 <= s18["teske_32"]["ratio"] <= 1.08

    drop_4_to_8_c20 = s20["teske_4"]["ratio"] - s20["teske_8"]["ratio"]
    drop_8_to_16_c20 = s20["teske_8"]["ratio"] - s20["teske_16"]["ratio"]
    drop_4_to_8_c18 = s18["teske_4"]["ratio"] - s18["teske_8"]["ratio"]
    drop_8_to_16_c18 = s18["teske_8"]["ratio"] - s18["teske_16"]["ratio"]

    # Share of total r=4 -> r=32 improvement achieved already at r=4 -> r=8
    share_4_to_8_c20 = drop_4_to_8_c20 / (s20["teske_4"]["ratio"] - s20["teske_32"]["ratio"])
    share_4_to_8_c18 = drop_4_to_8_c18 / (s18["teske_4"]["ratio"] - s18["teske_32"]["ratio"])

    hypothesis_supported = bool(
        r4_exceeds_145_c20
        and r16_in_band_c20
        and r32_in_band_c20
        and (drop_8_to_16_c20 > drop_4_to_8_c20)
    )

    result = {
        "task_id": "T-8525",
        "c20_p": p20,
        "c20_N": N20,
        "c20_baseline": round(base20, 4),
        "c20_trials_per_family": n_trials_20,
        "c20_solved": sol20,
        "c20_verified": ver20,
        "c20_pollard3_ratio": round(s20["pollard_3"]["ratio"], 4),
        "c20_pollard3_ci_lo": round(s20["pollard_3"]["ci_lo"], 4),
        "c20_pollard3_ci_hi": round(s20["pollard_3"]["ci_hi"], 4),
        "c20_teske4_ratio": round(s20["teske_4"]["ratio"], 4),
        "c20_teske4_ci_lo": round(s20["teske_4"]["ci_lo"], 4),
        "c20_teske4_ci_hi": round(s20["teske_4"]["ci_hi"], 4),
        "c20_teske4_dp_ratio": round(s20["teske_4"]["dp_ratio"], 4),
        "c20_teske8_ratio": round(s20["teske_8"]["ratio"], 4),
        "c20_teske8_ci_lo": round(s20["teske_8"]["ci_lo"], 4),
        "c20_teske8_ci_hi": round(s20["teske_8"]["ci_hi"], 4),
        "c20_teske16_ratio": round(s20["teske_16"]["ratio"], 4),
        "c20_teske16_ci_lo": round(s20["teske_16"]["ci_lo"], 4),
        "c20_teske16_ci_hi": round(s20["teske_16"]["ci_hi"], 4),
        "c20_teske32_ratio": round(s20["teske_32"]["ratio"], 4),
        "c20_teske32_ci_lo": round(s20["teske_32"]["ci_lo"], 4),
        "c20_teske32_ci_hi": round(s20["teske_32"]["ci_hi"], 4),
        "c20_drop_4_to_8": round(drop_4_to_8_c20, 4),
        "c20_drop_8_to_16": round(drop_8_to_16_c20, 4),
        "c20_share_4_to_8": round(share_4_to_8_c20, 4),
        "c18_p": p18,
        "c18_N": N18,
        "c18_baseline": round(base18, 4),
        "c18_trials_per_family": n_trials_18,
        "c18_solved": sol18,
        "c18_verified": ver18,
        "c18_pollard3_ratio": round(s18["pollard_3"]["ratio"], 4),
        "c18_teske4_ratio": round(s18["teske_4"]["ratio"], 4),
        "c18_teske4_ci_hi": round(s18["teske_4"]["ci_hi"], 4),
        "c18_teske8_ratio": round(s18["teske_8"]["ratio"], 4),
        "c18_teske16_ratio": round(s18["teske_16"]["ratio"], 4),
        "c18_teske32_ratio": round(s18["teske_32"]["ratio"], 4),
        "c18_drop_4_to_8": round(drop_4_to_8_c18, 4),
        "c18_drop_8_to_16": round(drop_8_to_16_c18, 4),
        "c18_share_4_to_8": round(share_4_to_8_c18, 4),
        "floyd_trials_per_family": n_floyd,
        "floyd_solved": sol_fl,
        "floyd_verified": ver_fl,
        "floyd_pollard3_i_ratio": round(fl18["pollard_3"], 4),
        "floyd_teske4_i_ratio": round(fl18["teske_4"], 4),
        "floyd_teske8_i_ratio": round(fl18["teske_8"], 4),
        "floyd_teske16_i_ratio": round(fl18["teske_16"], 4),
        "floyd_teske32_i_ratio": round(fl18["teske_32"], 4),
        "theo_sqrt_r_over_rm1_r4": round(math.sqrt(4.0 / 3.0), 4),
        "theo_sqrt_r_over_rm1_r8": round(math.sqrt(8.0 / 7.0), 4),
        "theo_sqrt_r_over_rm1_r16": round(math.sqrt(16.0 / 15.0), 4),
        "theo_sqrt_r_over_rm1_r32": round(math.sqrt(32.0 / 31.0), 4),
        "r4_exceeds_145_c20": r4_exceeds_145_c20,
        "r4_ci_below_145_c20": r4_ci_below_145_c20,
        "r4_exceeds_145_c18": r4_exceeds_145_c18,
        "r4_ci_below_145_c18": r4_ci_below_145_c18,
        "r16_in_band_c20": r16_in_band_c20,
        "r32_in_band_c20": r32_in_band_c20,
        "r16_in_band_c18": r16_in_band_c18,
        "r32_in_band_c18": r32_in_band_c18,
        "total_ecdlp_verified": ver20 + ver18 + ver_fl,
        "violations": violations,
        "hypothesis_supported": hypothesis_supported,
    }

    print(f"ECDLP_RESULT_JSON: {json.dumps(result, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
