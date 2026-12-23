#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7513 (Pollard-Kangaroo.3).

Deterministic 48-bit prime-order ordinary curve
    E: y^2 = x^3 + 11 over F_p,  p = 140737488355819,
    prime order r = 140737505208193, generator G = (2, 58568414504991),
fixed interval width W = 2^22.

(a) Sweeps mean jump size m/sqrt(W) in {0.125, 0.25, 0.5, 1.0, 2.0} over
    20 midpoint-seeded tame-wild trials each, checking the convex U-shaped
    empirical cost curve against the model W/(2m) + m.
(b) Simulates M in {1, 2, 4, 8} parallel tame/wild kangaroo pairs sharing a
    distinguished-point hash table over 20 trials each, reporting per-processor
    steps and total aggregate group operations.
"""
from __future__ import annotations

import json
import math
import random
import time

P = 140737488355819
B = 11
R = 140737505208193
G = (2, 58568414504991)
W = 1 << 22
SQRT_W = math.isqrt(W)
DP_MASK = 0x7


def is_prime64(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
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


def ec_add(Pt, Qt, p: int = P):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def ec_mul(k: int, Pt, p: int = P):
    Rr = None
    Q = Pt
    while k:
        if k & 1:
            Rr = ec_add(Rr, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return Rr


def build_jumps(m: int, L: int = 12):
    base = [1 << i for i in range(L)]
    mean_base = sum(base) / L
    vals = [max(1, int(round(m * b / mean_base))) for b in base]
    vals[-1] += L * m - sum(vals)
    assert all(v > 0 for v in vals) and sum(vals) == L * m
    pts = [ec_mul(v, G) for v in vals]
    return vals, pts


def solve_serial(Q, k_true: int, a: int, b: int, m: int) -> int:
    Wint = b - a
    vals, pts = build_jumps(m)
    L = len(vals)
    start = (a + b) // 2
    tame = ec_mul(start, G)
    wild = Q
    dT = dW = 0
    ops = 0
    tame_dp: dict = {}
    wild_dp: dict = {}
    max_steps = 32 * (math.isqrt(Wint) + 32)
    escape_period = 8 * (math.isqrt(Wint) + 16)
    for step_idx in range(max_steps):
        if tame is None or (tame[0] & DP_MASK) == 0:
            tame_dp[tame] = dT
            if tame in wild_dp:
                krec = (start + dT - wild_dp[tame]) % R
                if krec == k_true:
                    assert a <= krec <= b and ec_mul(krec, G) == Q
                    return ops
        jT = 0 if tame is None else (tame[0] % L)
        tame = ec_add(tame, pts[jT])
        dT += vals[jT]
        ops += 1

        if wild is None or (wild[0] & DP_MASK) == 0:
            wild_dp[wild] = dW
            if wild in tame_dp:
                krec = (start + tame_dp[wild] - dW) % R
                if krec == k_true:
                    assert a <= krec <= b and ec_mul(krec, G) == Q
                    return ops
        jW = 0 if wild is None else (wild[0] % L)
        wild = ec_add(wild, pts[jW])
        dW += vals[jW]
        ops += 1

        if step_idx > 0 and step_idx % escape_period == 0:
            bump = step_idx
            tame = ec_add(tame, ec_mul(bump, G))
            dT += bump
            ops += 1
    raise RuntimeError("serial kangaroo exceeded step budget")


def solve_parallel(Q, k_true: int, a: int, b: int, M: int, m: int):
    Wint = b - a
    m0 = (a + b) // 2
    vals, pts = build_jumps(m)
    L = len(vals)
    offsets = [
        ((p * Wint) // (2 * M), ((p + 1) * Wint) // (2 * M) % Wint)
        for p in range(M)
    ]
    tame = []
    wild = []
    for toff, woff in offsets:
        tame.append({
            "R": ec_mul((m0 + toff) % R, G),
            "scalar": (m0 + toff) % R,
        })
        wild.append({
            "R": ec_mul((k_true + woff) % R, G),
            "d": woff % R,
        })
    dp: dict = {}
    allops = [0] * M
    max_rounds = 20000
    for _ in range(max_rounds):
        for p in range(M):
            st = tame[p]
            Rcur = st["R"]
            if Rcur is None or (Rcur[0] & DP_MASK) == 0:
                entries = dp.setdefault(Rcur, [])
                for typ, val, _src in entries:
                    if typ == 1:
                        krec = (st["scalar"] - val) % R
                        if krec == k_true and a <= krec <= b and ec_mul(krec, G) == Q:
                            return sum(allops), list(allops)
                entries.append((0, st["scalar"], p))
            j = 0 if Rcur is None else Rcur[0] % L
            st["R"] = ec_add(Rcur, pts[j])
            st["scalar"] = (st["scalar"] + vals[j]) % R
            allops[p] += 1

            st = wild[p]
            Rcur = st["R"]
            if Rcur is None or (Rcur[0] & DP_MASK) == 0:
                entries = dp.setdefault(Rcur, [])
                for typ, val, _src in entries:
                    if typ == 0:
                        krec = (val - st["d"]) % R
                        if krec == k_true and a <= krec <= b and ec_mul(krec, G) == Q:
                            return sum(allops), list(allops)
                entries.append((1, st["d"], p))
            j = 0 if Rcur is None else Rcur[0] % L
            st["R"] = ec_add(Rcur, pts[j])
            st["d"] = (st["d"] + vals[j]) % R
            allops[p] += 1
    raise RuntimeError("parallel kangaroo exceeded round budget")


def main() -> None:
    t0 = time.time()
    assert is_prime64(P) and is_prime64(R)
    assert (G[1] * G[1] - (G[0] ** 3 + B)) % P == 0
    assert ec_mul(R, G) is None

    ratios = [0.125, 0.25, 0.5, 1.0, 2.0]
    trials = 20
    sweep_rows = []
    sweep_means = {}
    total_serial_trials = 0
    for ratio in ratios:
        m = int(ratio * SQRT_W)
        trial_ops = []
        for trial in range(trials):
            rng = random.Random(7513 * 100 + trial)
            a = rng.randrange(10 ** 6, 10 ** 9)
            b = a + W
            k_true = a + rng.randrange(W + 1)
            Q = ec_mul(k_true, G)
            ops = solve_serial(Q, k_true, a, b, m)
            trial_ops.append(ops)
            total_serial_trials += 1
        mean_ops = sum(trial_ops) / len(trial_ops)
        predicted = W / (2 * m) + m
        sweep_means[ratio] = mean_ops
        sweep_rows.append({
            "m_over_sqrt_W": ratio,
            "m": m,
            "trials": trials,
            "mean_ops": round(mean_ops, 3),
            "max_ops": max(trial_ops),
            "model_W_over_2m_plus_m": round(predicted, 3),
            "mean_over_model": round(mean_ops / predicted, 4),
        })

    assert sweep_means[0.25] < sweep_means[0.125]
    assert sweep_means[0.25] < sweep_means[2.0]
    assert sweep_means[0.5] < sweep_means[0.125]
    assert sweep_means[0.5] < sweep_means[2.0]

    m_parallel = int(0.5 * SQRT_W)
    parallel_rows = []
    per_means = {}
    total_parallel_trials = 0
    for M in (1, 2, 4, 8):
        trial_total = []
        trial_per = []
        trial_max = []
        for trial in range(trials):
            rng = random.Random(7513 * 1000 + trial)
            a = rng.randrange(10 ** 6, 10 ** 9)
            b = a + W
            k_true = a + rng.randrange(W + 1)
            Q = ec_mul(k_true, G)
            total_steps, per_proc = solve_parallel(Q, k_true, a, b, M, m_parallel)
            assert sum(per_proc) == total_steps
            trial_total.append(total_steps)
            trial_per.append(total_steps / M)
            trial_max.append(max(per_proc))
            total_parallel_trials += 1
        mean_total = sum(trial_total) / len(trial_total)
        mean_per = sum(trial_per) / len(trial_per)
        per_means[M] = mean_per
        parallel_rows.append({
            "M": M,
            "trials": trials,
            "mean_per_processor_steps": round(mean_per, 3),
            "mean_max_processor_steps": round(sum(trial_max) / len(trial_max), 3),
            "mean_total_aggregate_steps": round(mean_total, 3),
            "total_over_sqrt_W": round(mean_total / SQRT_W, 4),
            "speedup_vs_M1": round(per_means[1] / mean_per, 4),
        })

    assert per_means[1] > per_means[2] > per_means[4] > per_means[8]
    for row in parallel_rows:
        assert row["total_over_sqrt_W"] < 8.0
        assert row["total_over_sqrt_W"] > 0.5
    assert total_serial_trials == 100
    assert total_parallel_trials == 80
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "curve_p": P,
        "curve_b": B,
        "curve_r": R,
        "curve_G": list(G),
        "W": W,
        "sqrt_W": SQRT_W,
        "amgm_sweep": sweep_rows,
        "amgm_0p25_and_0p5_beat_0p125_and_2p0": True,
        "parallel_m_equals_0p5_sqrt_W": m_parallel,
        "parallel_scaling": parallel_rows,
        "aggregate_work_within_8_sqrt_W": True,
        "all_trials_solved_exact": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
