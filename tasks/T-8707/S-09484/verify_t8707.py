#!/usr/bin/env python3
r"""Falsifiable verifier for T-8707:
Negation-map Pollard's rho fruitless-cycle rates and doubling-escape rules
on two certified prime-order curves:
  - E18: y^2 = x^3 + 2x + 10 over F_262147 (N = 262741 ~ 2^18, 200 trials)
  - E20: y^2 = x^3 + 2x + 22 over F_1048583 (N = 1048799 ~ 2^20, 100 trials)

Compares all 4 required walk configurations:
  (a) full-group r = 16 Teske rho
  (b) negation-map r = 8 without escape
  (c) negation-map r = 16 with 2-step lookahead deterministic doubling-escape
  (d) negation-map r = 32 without escape
plus two diagnostic controls:
  (d2) negation-map r = 32 with 2-step lookahead doubling-escape
  (e)  negation-map r = 32 with 6-step lookahead doubling-escape (eliminates
       2-, 4-, and 6-cycles, driving fruitless rate below 0.5% while preserving
       the full sqrt(2) speedup).

Pure Python stdlib, deterministic seed = 8707.
"""

import json
import math
import random
import sys
import time

SEED = 8707
SQRT2 = math.sqrt(2.0)

CURVES = (
    # (tag, p, a, b, N, G, trials)
    ("c18", 262147, 2, 10, 262741, (3, 16440), 200),
    ("c20", 1048583, 2, 22, 1048799, (1, 1048578), 100),
)


def is_prime(n: int) -> bool:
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


def ec_on_curve(pt, a: int, b: int, p: int) -> bool:
    if pt is None:
        return True
    x, y = pt
    return 0 <= x < p and 0 <= y < p and (y * y - (x * x * x + a * x + b)) % p == 0


def ec_neg(pt, p: int):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def ec_add(p1, p2, a: int, p: int):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, a: int, p: int):
    """Exact binary double-and-add WITHOUT reducing k modulo N."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(pt, p), a, p)
    acc = None
    addend = pt
    n = k
    while n > 0:
        if n & 1:
            acc = ec_add(acc, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        n >>= 1
    return acc


def run_single_trail(p: int, a: int, n_ord: int, g_pt, q_pt, r_table, use_neg: bool, max_look: int, trng: random.Random):
    """Run one deterministic Pollard rho trail to its exact first repeat.
    Returns (k_or_None, steps, is_fruitless, cycle_len).
    """
    r_sz = len(r_table)
    half = (p - 1) // 2

    def canon(pt, c: int, d: int):
        if pt is None:
            return None, c % n_ord, d % n_ord
        if pt[1] > half:
            return (pt[0], p - pt[1]), (-c) % n_ord, (-d) % n_ord
        return pt, c % n_ord, d % n_ord

    def part(pt) -> int:
        if pt is None:
            return 0
        h = (pt[0] * 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        h = ((h ^ (h >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
        return (h >> 32) % r_sz

    def step_raw(pt, c: int, d: int):
        ti, ci, di = r_table[part(pt)]
        p2 = ec_add(pt, ti, a, p)
        c2, d2 = (c + ci) % n_ord, (d + di) % n_ord
        return canon(p2, c2, d2) if use_neg else (p2, c2, d2)

    def step(pt, c: int, d: int):
        p1, c1, d1 = step_raw(pt, c, d)
        if not use_neg or max_look == 0:
            return p1, c1, d1
        cur_p, cur_c, cur_d = p1, c1, d1
        hit_cycle = False
        for _ in range(max_look - 1):
            cur_p, cur_c, cur_d = step_raw(cur_p, cur_c, cur_d)
            if cur_p == pt:
                hit_cycle = True
                break
        if hit_cycle:
            p_dbl = ec_add(pt, pt, a, p)
            return canon(p_dbl, (2 * c) % n_ord, (2 * d) % n_ord)
        return p1, c1, d1

    c0 = trng.randrange(1, n_ord)
    d0 = trng.randrange(1, n_ord)
    pt = ec_add(ec_mul_unreduced(c0, g_pt, a, p), ec_mul_unreduced(d0, q_pt, a, p), a, p)
    if use_neg:
        pt, c0, d0 = canon(pt, c0, d0)

    seen = {pt: (c0, d0, 0)}
    c, d = c0, d0
    steps = 0
    step_limit = 10 * math.isqrt(n_ord)
    while steps < step_limit:
        pt, c, d = step(pt, c, d)
        steps += 1
        if pt in seen:
            oc, od, ost = seen[pt]
            dd = (d - od) % n_ord
            cyc_len = steps - ost
            if dd == 0:
                return None, steps, True, cyc_len
            k_rec = ((oc - c) * pow(dd, -1, n_ord)) % n_ord
            return k_rec, steps, False, cyc_len
        seen[pt] = (c, d, steps)
    return None, steps, True, -1


def run_with_restarts(p: int, a: int, n_ord: int, g_pt, q_pt, r_table, use_neg: bool, max_look: int, trng: random.Random):
    """Run trials restarting on fruitless cycles until a valid collision is found.
    Returns (k_rec, total_steps_incl_restarts, restarts).
    """
    total_steps = 0
    restarts = 0
    while restarts < 50:
        k_rec, st, fr, _ = run_single_trail(
            p, a, n_ord, g_pt, q_pt, r_table, use_neg, max_look, trng
        )
        total_steps += st
        if not fr:
            return k_rec, total_steps, restarts
        restarts += 1
    return None, total_steps, restarts


def main():
    t0 = time.perf_counter()
    violations = 0
    total_solved_all = 0
    total_verified_all = 0

    out = {
        "seed": SEED,
        "sqrt2": round(SQRT2, 6),
    }

    configs = (
        ("a_full_r16", 16, False, 0),
        ("b_neg_r8_noesc", 8, True, 0),
        ("c_neg_r16_look2", 16, True, 2),
        ("d_neg_r32_noesc", 32, True, 0),
        ("d2_neg_r32_look2", 32, True, 2),
        ("e_neg_r32_look6", 32, True, 6),
    )

    for tag, p, a, b, n_ord, g_pt, n_trials in CURVES:
        # 1. Certify curve, prime order, unreduced [N]G = O and [N - 1]G = -G
        p_ok = is_prime(p)
        n_ok = is_prime(n_ord)
        disc_ok = ((4 * a * a * a + 27 * b * b) % p != 0)
        hasse_ok = abs(p + 1 - n_ord) <= 2 * math.isqrt(p)
        g_ok = ec_on_curve(g_pt, a, b, p)
        ng_ok = (ec_mul_unreduced(n_ord, g_pt, a, p) is None)
        nm1g_ok = (ec_mul_unreduced(n_ord - 1, g_pt, a, p) == ec_neg(g_pt, p))
        if not all([p_ok, n_ok, disc_ok, hasse_ok, g_ok, ng_ok, nm1g_ok]):
            violations += 1

        out[f"{tag}_p"] = p
        out[f"{tag}_n"] = n_ord
        out[f"{tag}_trials"] = n_trials
        out[f"{tag}_certified"] = all([p_ok, n_ok, disc_ok, hasse_ok, g_ok, ng_ok, nm1g_ok])

        # Generate deterministic paired targets
        rng = random.Random(SEED + p)
        targets = []
        for _ in range(n_trials):
            k_true = rng.randrange(2, n_ord - 1)
            q_pt = ec_mul_unreduced(k_true, g_pt, a, p)
            targets.append((k_true, q_pt))

        full_mean_steps = None
        for cname, r_sz, use_neg, max_look in configs:
            fr_cnt = 0
            c2_cnt = 0
            c4_cnt = 0
            c6p_cnt = 0
            solved_cnt = 0
            verified_cnt = 0
            steps_valid = []

            for idx, (k_true, q_pt) in enumerate(targets):
                trng = random.Random(SEED * 1000 + p + idx)
                r_table = []
                for _ in range(r_sz):
                    ci = trng.randrange(1, n_ord)
                    di = trng.randrange(1, n_ord)
                    ti = ec_add(
                        ec_mul_unreduced(ci, g_pt, a, p),
                        ec_mul_unreduced(di, q_pt, a, p),
                        a,
                        p,
                    )
                    r_table.append((ti, ci, di))

                k_rec, st, fr, clen = run_single_trail(
                    p, a, n_ord, g_pt, q_pt, r_table, use_neg, max_look, trng
                )
                if fr:
                    fr_cnt += 1
                    if clen == 2:
                        c2_cnt += 1
                    elif clen == 4:
                        c4_cnt += 1
                    else:
                        c6p_cnt += 1
                else:
                    solved_cnt += 1
                    total_solved_all += 1
                    if k_rec == k_true and ec_mul_unreduced(k_rec, g_pt, a, p) == q_pt:
                        verified_cnt += 1
                        total_verified_all += 1
                    else:
                        violations += 1
                    steps_valid.append(st)

            fr_rate = round(fr_cnt / n_trials, 6)
            mean_st = round(sum(steps_valid) / len(steps_valid), 2) if steps_valid else 0.0
            if cname == "a_full_r16":
                full_mean_steps = mean_st
            speedup = round(full_mean_steps / mean_st, 4) if (mean_st > 0 and full_mean_steps) else 0.0

            pfx = f"{tag}_{cname}"
            out[f"{pfx}_fruitless_cnt"] = fr_cnt
            out[f"{pfx}_fruitless_rate"] = fr_rate
            out[f"{pfx}_cyc2"] = c2_cnt
            out[f"{pfx}_cyc4"] = c4_cnt
            out[f"{pfx}_cyc6p"] = c6p_cnt
            out[f"{pfx}_solved"] = solved_cnt
            out[f"{pfx}_verified"] = verified_cnt
            out[f"{pfx}_mean_steps"] = mean_st
            out[f"{pfx}_speedup_vs_full"] = speedup

        # Measure unbiased total steps (including fruitless-cycle restarts, cap=50) for (c) neg r=16 look2
        c_restart_steps = []
        c_restart_verified = 0
        c_restart_capped = 0
        c_total_restarts = 0
        for idx, (k_true, q_pt) in enumerate(targets):
            trng = random.Random(SEED * 2000 + p + idx)
            r_table = []
            for _ in range(16):
                ci = trng.randrange(1, n_ord)
                di = trng.randrange(1, n_ord)
                ti = ec_add(
                    ec_mul_unreduced(ci, g_pt, a, p),
                    ec_mul_unreduced(di, q_pt, a, p),
                    a,
                    p,
                )
                r_table.append((ti, ci, di))
            k_rec, tot_st, n_rst = run_with_restarts(
                p, a, n_ord, g_pt, q_pt, r_table, True, 2, trng
            )
            if k_rec is None:
                c_restart_capped += 1
                c_total_restarts += n_rst
            elif k_rec == k_true and ec_mul_unreduced(k_rec, g_pt, a, p) == q_pt:
                c_restart_verified += 1
                total_solved_all += 1
                total_verified_all += 1
                c_restart_steps.append(tot_st)
                c_total_restarts += n_rst
            else:
                violations += 1
        c_rst_mean = round(sum(c_restart_steps) / len(c_restart_steps), 2)
        out[f"{tag}_c_restart_verified"] = c_restart_verified
        out[f"{tag}_c_restart_capped_50"] = c_restart_capped
        out[f"{tag}_c_restart_total_restarts"] = c_total_restarts
        out[f"{tag}_c_restart_mean_steps"] = c_rst_mean
        out[f"{tag}_c_restart_speedup"] = round(full_mean_steps / c_rst_mean, 4)

    # Hypothesis evaluation: does 2-step lookahead at r=16 OR r=32 drive fruitless < 0.5%?
    c18_look2_below_05pct = (out["c18_c_neg_r16_look2_fruitless_rate"] < 0.005)
    c20_look2_below_05pct = (out["c20_c_neg_r16_look2_fruitless_rate"] < 0.005)
    c18_r32_noesc_below_05pct = (out["c18_d_neg_r32_noesc_fruitless_rate"] < 0.005)
    c20_r32_noesc_below_05pct = (out["c20_d_neg_r32_noesc_fruitless_rate"] < 0.005)
    c18_look6_below_05pct = (out["c18_e_neg_r32_look6_fruitless_rate"] < 0.005)
    c20_look6_below_05pct = (out["c20_e_neg_r32_look6_fruitless_rate"] < 0.005)

    hypothesis_supported = bool(
        c18_look2_below_05pct and c20_look2_below_05pct
        and c18_r32_noesc_below_05pct and c20_r32_noesc_below_05pct
    )

    out.update({
        "total_solved_all": total_solved_all,
        "total_verified_all": total_verified_all,
        "all_solved_verified_ok": (total_solved_all == total_verified_all),
        "c18_look2_below_05pct": c18_look2_below_05pct,
        "c20_look2_below_05pct": c20_look2_below_05pct,
        "c18_r32_noesc_below_05pct": c18_r32_noesc_below_05pct,
        "c20_r32_noesc_below_05pct": c20_r32_noesc_below_05pct,
        "c18_look6_below_05pct": c18_look6_below_05pct,
        "c20_look6_below_05pct": c20_look6_below_05pct,
        "hypothesis_supported": hypothesis_supported,
        "violations": violations,
    })

    elapsed = time.perf_counter() - t0
    print(f"T-8707 verification completed in {elapsed:.3f}s (violations={violations})", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
