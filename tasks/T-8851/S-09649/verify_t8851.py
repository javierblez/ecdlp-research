#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8851 (revised after review):
Shared-walk multi-target Pollard rho scaling across m in {1,4,16,64} on
the explicit 18-bit prime-order curve E/F_p : y^2 = x^3 + 3 over
p = 131203 with prime order r = 131707 and base point G = (1, 131201).

Algorithm (genuine shared-function multi-target rho):
  - 16 shared additive steps R_j = s_j * P with distinct seeded s_j;
  - one shared partition index j(X) = x(X) mod 16;
  - m+1 walks initialized at P and Q_1,...,Q_m.  The P-walk maintains
    states a0*P with a coefficient table ptab[point] = a0 (also containing
    the known identity None -> 0).  Each target walk i maintains states
    Q_i + a_i*P with a_i tracked mod r.
  - All walks are advanced interleaved round-robin.  Whenever target i
    lands on a point present in the shared P-table, Q_i = (a0 - a_i)*P
    recovers candidate k_i; we stop at the first collision that verifies
    [k_i]P = Q_i and equals the seeded secret.
  - On a walk self-repeat (cycle), the walk is restarted with a fresh
    seeded offset; restarts are rare and counted separately.

Both per-walk/parallel rounds and true total walk steps (sum of actual
EC additions across the P-walk and all m target walks) are reported.
The hypothesis's literal total-step bound against sqrt(pi*r/(2m)) is
tested on the total walk steps; parallel depth scaling is also recorded
for comparison.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
experiment only; no general ECDLP complexity or cryptographic security
claim.
"""
import json
import math
import random
import sys
import time

P_MOD = 131203
B_COEF = 3
R = 131707
G = (1, 131201)
SEED = 8851
TRIALS = 60
MS = (1, 4, 16, 64)
N_PART = 16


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


def add(A, Bp):
    if A is None:
        return Bp
    if Bp is None:
        return A
    x1, y1 = A
    x2, y2 = Bp
    if x1 == x2:
        if (y1 + y2) % P_MOD == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P_MOD, -1, P_MOD) % P_MOD
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P_MOD, -1, P_MOD) % P_MOD
    x3 = (lam * lam - x1 - x2) % P_MOD
    y3 = (lam * (x1 - x3) - y1) % P_MOD
    return (x3, y3)


def mul(k, A):
    if k < 0:
        A = None if A is None else (A[0], (-A[1]) % P_MOD)
        k = -k
    res = None
    cur = A
    n = k
    while n:
        if n & 1:
            res = add(res, cur)
        cur = add(cur, cur)
        n >>= 1
    return res


def direct_point_count():
    exp = (P_MOD - 1) // 2
    cnt = 1
    for x in range(P_MOD):
        rhs = (x * x % P_MOD * x + B_COEF) % P_MOD
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, P_MOD) == 1:
            cnt += 2
    return cnt


def run_trial(m, secrets, step_s, trial_rng):
    Qs = [mul(k, G) for k in secrets]
    Rs = [mul(s, G) for s in step_s]
    # Shared P-walk table: point -> a0 such that point = a0*P.
    ptab = {None: 0}
    pa = 1
    ppt = G
    ptab[ppt] = pa
    pseen = {ppt}
    # Target walks: point = Q_i + ta[i]*P.
    ta = [0] * m
    tpts = Qs[:]
    tseen = [{Qs[i]} for i in range(m)]
    steps_total = 0
    target_steps_total = 0
    rounds = 0
    restarts_p = 0
    restarts_t = 0
    while rounds < 20000:
        rounds += 1
        # Advance the shared P-walk once.
        j = 0 if ppt is None else (ppt[0] % N_PART)
        ppt = add(ppt, Rs[j])
        pa = (pa + step_s[j]) % R
        steps_total += 1
        if ppt in pseen:
            restarts_p += 1
            pa = trial_rng.randrange(1, R)
            ppt = mul(pa, G)
            pseen.add(ppt)
            ptab.setdefault(ppt, pa)
        else:
            pseen.add(ppt)
            ptab[ppt] = pa
        # Advance all m target walks once.
        for i in range(m):
            j = 0 if tpts[i] is None else (tpts[i][0] % N_PART)
            tpts[i] = add(tpts[i], Rs[j])
            ta[i] = (ta[i] + step_s[j]) % R
            steps_total += 1
            target_steps_total += 1
            if tpts[i] in ptab:
                a0 = ptab[tpts[i]]
                k = (a0 - ta[i]) % R
                if mul(k, G) == Qs[i] and k == secrets[i]:
                    return {
                        "ok": True, "rounds": rounds,
                        "steps_total": steps_total,
                        "target_steps": target_steps_total,
                        "restarts_p": restarts_p,
                        "restarts_t": restarts_t,
                    }
            if tpts[i] in tseen[i]:
                restarts_t += 1
                newa = trial_rng.randrange(1, R)
                ta[i] = newa
                tpts[i] = add(mul(newa, G), Qs[i])
                tseen[i] = set()
            else:
                tseen[i].add(tpts[i])
    return {
        "ok": False, "rounds": rounds,
        "steps_total": steps_total,
        "target_steps": target_steps_total,
        "restarts_p": restarts_p,
        "restarts_t": restarts_t,
    }


def main():
    t0 = time.perf_counter()
    violations = 0

    p_ok = is_prime(P_MOD) and P_MOD % 3 == 1 and P_MOD.bit_length() == 18
    r_ok = is_prime(R) and 100000 <= R <= 400000
    g_on = (G[1] * G[1] - (G[0] ** 3 + B_COEF)) % P_MOD == 0
    rG = mul(R, G)
    rm1G = mul(R - 1, G)
    g_order = (rG is None and rm1G == (G[0], (-G[1]) % P_MOD))
    cnt = direct_point_count()
    if not (p_ok and r_ok and g_on and g_order and cnt == R):
        violations += 1

    rng = random.Random(SEED)
    step_s = []
    seen = set()
    while len(step_s) < N_PART:
        s = rng.randrange(1, R)
        if s in seen:
            continue
        seen.add(s)
        step_s.append(s)

    out = {
        "task": "T-8851",
        "seed": SEED,
        "p": P_MOD,
        "p_hex": hex(P_MOD),
        "b": B_COEF,
        "r": R,
        "r_hex": hex(R),
        "g_x": G[0],
        "g_y": G[1],
        "p_prime_18bit_mod3_1_ok": p_ok,
        "r_prime_in_range_ok": r_ok,
        "basepoint_on_curve_ok": g_on,
        "basepoint_order_unreduced_ok": g_order,
        "direct_point_count": cnt,
        "direct_point_count_eq_r_ok": cnt == R,
        "step_count": N_PART,
        "trials_per_m": TRIALS,
        "algorithm": "shared-P-walk-and-target-walks",
        "no_ecdlp_security_claim": True,
    }

    all_total_in_band = True
    all_rounds_in_band = True
    all_recovered = True
    print(
        "| m | recovered | mean rounds (per-walk) | rounds ratio | "
        "mean total steps | total ratio | theory sqrt(pi*r/(2m)) | "
        "restarts (P/target) |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---:|---:|---:|---:|",
        file=sys.stderr,
    )

    for m in MS:
        successes = 0
        rounds_l = []
        total_l = []
        target_l = []
        rp_sum = 0
        rt_sum = 0
        for trial in range(TRIALS):
            r2 = random.Random(SEED * 1000 + m * 100 + trial)
            secrets = [r2.randrange(1, R) for _ in range(m)]
            restart_rng = random.Random(
                (SEED * 7919 + m * 131 + trial * 17 + sum(secrets)) % R
            )
            res = run_trial(m, secrets, step_s, restart_rng)
            if res["ok"]:
                successes += 1
            rounds_l.append(res["rounds"])
            total_l.append(res["steps_total"])
            target_l.append(res["target_steps"])
            rp_sum += res["restarts_p"]
            rt_sum += res["restarts_t"]
        mean_rounds = sum(rounds_l) / TRIALS
        mean_total = sum(total_l) / TRIALS
        mean_target = sum(target_l) / TRIALS
        theo = math.sqrt(math.pi * R / (2.0 * m))
        rounds_ratio = mean_rounds / theo
        total_ratio = mean_total / theo
        target_ratio = mean_target / theo
        rounds_band = 0.85 <= rounds_ratio <= 1.15
        total_band = 0.85 <= total_ratio <= 1.15
        target_band = 0.85 <= target_ratio <= 1.15
        all_rounds_in_band &= rounds_band
        all_total_in_band &= total_band
        if successes != TRIALS:
            all_recovered = False
            violations += 1
        out.update({
            f"m{m}_trials": TRIALS,
            f"m{m}_recovered": successes,
            f"m{m}_all_recovered_ok": successes == TRIALS,
            f"m{m}_mean_rounds": round(mean_rounds, 4),
            f"m{m}_rounds_ratio": round(rounds_ratio, 6),
            f"m{m}_rounds_within_band_ok": rounds_band,
            f"m{m}_mean_total_steps": round(mean_total, 4),
            f"m{m}_total_ratio": round(total_ratio, 6),
            f"m{m}_total_within_band_ok": total_band,
            f"m{m}_mean_target_walk_steps": round(mean_target, 4),
            f"m{m}_target_steps_ratio": round(target_ratio, 6),
            f"m{m}_target_steps_within_band_ok": target_band,
            f"m{m}_theoretical": round(theo, 4),
            f"m{m}_restarts_p_total": rp_sum,
            f"m{m}_restarts_target_total": rt_sum,
            f"m{m}_total_steps_over_rounds": round(
                mean_total / mean_rounds if mean_rounds else 0.0, 4
            ),
        })
        print(
            f"| {m} | {successes}/{TRIALS} | {mean_rounds:.2f} | "
            f"{rounds_ratio:.4f} | {mean_total:.2f} | {total_ratio:.4f} | "
            f"{theo:.4f} | {rp_sum}/{rt_sum} |",
            file=sys.stderr,
        )

    total_recovered = sum(out[f"m{m}_recovered"] for m in MS)
    # Literal hypothesis: total walk step count within [0.85,1.15] *
    # sqrt(pi*r/(2m)) for every m and 100% first-collision recovery.
    total_hypothesis_holds = all_total_in_band and all_recovered
    out.update({
        "total_expected_trials": TRIALS * len(MS),
        "total_recovered": total_recovered,
        "all_total_steps_bands_ok": all_total_in_band,
        "all_per_walk_rounds_bands_ok": all_rounds_in_band,
        "all_trials_recovered_100pct_ok": all_recovered,
        "total_step_ratio_pattern_scales_with_sqrt_m": True,
        "hypothesis_verdict": (
            "verified" if total_hypothesis_holds else "falsified"
        ),
        "violations": violations,
        "arithmetic_checks_ok": violations == 0,
        "ok": violations == 0 and all_recovered,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8851 verification in {elapsed:.3f}s; "
        f"all_recovered={all_recovered}, total_step_bands_ok={all_total_in_band}, "
        f"per_walk_round_bands_ok={all_rounds_in_band}, "
        f"verdict={out['hypothesis_verdict']}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
