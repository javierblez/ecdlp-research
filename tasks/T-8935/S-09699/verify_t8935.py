#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8935:
Teske R-adding walk convergence to sqrt(pi * r / 2) across R in {3, 8, 16, 32}
on certified 18-bit prime-order curve E/F_261739: y^2 = x^3 + 2 (r = 261337).
"""

import json
import math
import random
import sys
import time

SEED = 8935
P_MOD = 261739
CURVE_A = 0
CURVE_B = 2
ORDER_R = 261337
N_TRIALS = 100
R_VALUES = (3, 8, 16, 32)


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    limit = math.isqrt(n)
    while d <= limit:
        if n % d == 0:
            return False
        d += 2
    return True


def is_on_curve(pt, p: int, b: int) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg(pt, p: int):
    if pt is None:
        return None
    x, y = pt
    return (x, (-y) % p)


def ec_add(p1, p2, p: int):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_double(pt, p: int):
    if pt is None:
        return None
    x1, y1 = pt
    if y1 == 0:
        return None
    lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    x3 = (lam * lam - 2 * x1) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, p: int):
    """Unreduced binary double-and-add (never reduces k modulo r)."""
    if k < 0:
        raise ValueError("k must be non-negative")
    res = None
    addend = pt
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, addend, p)
        addend = ec_double(addend, p)
        n >>= 1
    return res


def count_curve_points_legendre(p: int, b: int) -> int:
    """Exact #E(F_p) via Legendre symbol sum for y^2 = x^3 + b."""
    exp = (p - 1) // 2
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            total += 1
        else:
            leg = pow(rhs, exp, p)
            if leg == 1:
                total += 2
    return total


def find_first_generator(p: int, b: int):
    """Deterministic smallest-x point on y^2 = x^3 + b (p == 3 mod 4)."""
    assert p % 4 == 3
    exp = (p + 1) // 4
    for x in range(1, p):
        rhs = (x * x * x + b) % p
        y = pow(rhs, exp, p)
        if (y * y) % p == rhs and y != 0:
            y_can = min(y, p - y)
            return (x, y_can)
    raise RuntimeError("No generator found")


def run_pollard3(gen, target, r: int, p: int, a0: int, b0: int):
    """Pollard's original 3-branch walk (+P, x2, +Q) with hash-table first-collision tracking."""
    x_pt = ec_add(ec_mul_unreduced(a0, gen, p), ec_mul_unreduced(b0, target, p), p)
    a, b = a0, b0
    seen = {x_pt: (a, b)}
    steps = 0
    while True:
        branch = 0 if x_pt is None else (x_pt[0] % 3)
        if branch == 0:
            x_pt = ec_add(x_pt, gen, p)
            a = (a + 1) % r
        elif branch == 1:
            x_pt = ec_double(x_pt, p)
            a = (2 * a) % r
            b = (2 * b) % r
        else:
            x_pt = ec_add(x_pt, target, p)
            b = (b + 1) % r
        steps += 1
        if x_pt in seen:
            a_prev, b_prev = seen[x_pt]
            db = (b - b_prev) % r
            if db == 0:
                return steps, None, True
            da = (a_prev - a) % r
            k_rec = (da * pow(db, -1, r)) % r
            return steps, k_rec, False
        seen[x_pt] = (a, b)


def run_teske_r(gen, target, r: int, p: int, r_branches: int, a0: int, b0: int, step_uv):
    """Teske R-adding walk with hash-table first-collision tracking."""
    step_pts = [
        ec_add(ec_mul_unreduced(u, gen, p), ec_mul_unreduced(v, target, p), p)
        for u, v in step_uv
    ]
    x_pt = ec_add(ec_mul_unreduced(a0, gen, p), ec_mul_unreduced(b0, target, p), p)
    a, b = a0, b0
    seen = {x_pt: (a, b)}
    steps = 0
    while True:
        idx = 0 if x_pt is None else (x_pt[0] % r_branches)
        u, v = step_uv[idx]
        x_pt = ec_add(x_pt, step_pts[idx], p)
        a = (a + u) % r
        b = (b + v) % r
        steps += 1
        if x_pt in seen:
            a_prev, b_prev = seen[x_pt]
            db = (b - b_prev) % r
            if db == 0:
                return steps, None, True
            da = (a_prev - a) % r
            k_rec = (da * pow(db, -1, r)) % r
            return steps, k_rec, False
        seen[x_pt] = (a, b)


def sample_stats(vals):
    n = len(vals)
    mean = sum(vals) / n
    var = sum((v - mean) ** 2 for v in vals) / (n - 1)
    sd = math.sqrt(var)
    se = sd / math.sqrt(n)
    return mean, sd, se


def main() -> int:
    t0 = time.perf_counter()
    violations = 0

    p_prime = is_prime_trial(P_MOD)
    r_prime = is_prime_trial(ORDER_R)
    r_in_range = (100000 <= ORDER_R <= 400000)
    exact_order = count_curve_points_legendre(P_MOD, CURVE_B)
    order_matches = (exact_order == ORDER_R)
    hasse_bound = 2 * math.isqrt(P_MOD)
    hasse_ok = abs(P_MOD + 1 - ORDER_R) <= hasse_bound

    gen = find_first_generator(P_MOD, CURVE_B)
    gen_on_curve = is_on_curve(gen, P_MOD, CURVE_B)
    r_gen_is_inf = (ec_mul_unreduced(ORDER_R, gen, P_MOD) is None)
    rm1_gen_is_neg = (ec_mul_unreduced(ORDER_R - 1, gen, P_MOD) == ec_neg(gen, P_MOD))

    curve_certified = (
        p_prime
        and r_prime
        and r_in_range
        and order_matches
        and hasse_ok
        and gen_on_curve
        and r_gen_is_inf
        and rm1_gen_is_neg
    )
    if not curve_certified:
        violations += 1

    # Generate 100 identical seeded ECDLP instances + starting states.
    rng = random.Random(SEED)
    trials = []
    for _ in range(N_TRIALS):
        k_true = rng.randrange(2, ORDER_R - 1)
        target = ec_mul_unreduced(k_true, gen, P_MOD)
        if not is_on_curve(target, P_MOD, CURVE_B) or target is None:
            violations += 1
        a0 = rng.randrange(1, ORDER_R)
        b0 = rng.randrange(1, ORDER_R)
        trials.append((k_true, target, a0, b0))

    # Deterministic per-trial Teske step tables for each R in {8, 16, 32}.
    # (Fresh independent table per trial avoids single-table bias while keeping
    # the exact same 100 ECDLP targets (k_true, Q, a0, b0) across all R.)
    teske_tables = {}
    for r_val in (8, 16, 32):
        trng = random.Random(SEED * 100 + r_val)
        tables_for_r = []
        for _ in range(N_TRIALS):
            uv = [
                (trng.randrange(1, ORDER_R), trng.randrange(1, ORDER_R))
                for _ in range(r_val)
            ]
            tables_for_r.append(uv)
        teske_tables[r_val] = tables_for_r

    theory_birthday = math.sqrt(math.pi * ORDER_R / 2.0)

    out = {
        "task_id": "T-8935",
        "seed": SEED,
        "p": P_MOD,
        "a": CURVE_A,
        "b": CURVE_B,
        "r": ORDER_R,
        "gen_x": gen[0],
        "gen_y": gen[1],
        "p_prime_ok": p_prime,
        "r_prime_ok": r_prime,
        "r_in_range_ok": r_in_range,
        "exact_order": exact_order,
        "order_matches_r_ok": order_matches,
        "r_gen_is_inf_ok": r_gen_is_inf,
        "rm1_gen_is_neg_ok": rm1_gen_is_neg,
        "curve_certified": curve_certified,
        "n_trials_per_r": N_TRIALS,
        "theory_sqrt_pi_r_over_2": round(theory_birthday, 6),
        "no_security_claim": True,
    }

    print(
        "| R | trials | verified_nontriv | trivial_coll | mean_steps | "
        "se_steps | ratio_to_sqrt_pi_r_2 | se_ratio |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---:|---:|", file=sys.stderr)

    ratios = {}
    total_nontrivial = 0
    total_verified = 0
    total_trivial = 0

    for r_val in R_VALUES:
        steps_list = []
        nontriv_count = 0
        verified_count = 0
        trivial_count = 0
        for tidx, (k_true, target, a0, b0) in enumerate(trials):
            if r_val == 3:
                steps, k_rec, is_triv = run_pollard3(gen, target, ORDER_R, P_MOD, a0, b0)
            else:
                steps, k_rec, is_triv = run_teske_r(
                    gen, target, ORDER_R, P_MOD, r_val, a0, b0, teske_tables[r_val][tidx]
                )
            steps_list.append(steps)
            if is_triv:
                trivial_count += 1
            else:
                nontriv_count += 1
                q_check = ec_mul_unreduced(k_rec, gen, P_MOD)
                if q_check == target and k_rec == k_true:
                    verified_count += 1
                else:
                    violations += 1

        mean_s, sd_s, se_s = sample_stats(steps_list)
        ratio = mean_s / theory_birthday
        se_ratio = se_s / theory_birthday
        ratios[r_val] = ratio
        total_nontrivial += nontriv_count
        total_verified += verified_count
        total_trivial += trivial_count

        out.update({
            f"r{r_val}_trials": N_TRIALS,
            f"r{r_val}_nontrivial_collisions": nontriv_count,
            f"r{r_val}_verified_recoveries": verified_count,
            f"r{r_val}_trivial_collisions": trivial_count,
            f"r{r_val}_mean_steps": round(mean_s, 6),
            f"r{r_val}_sd_steps": round(sd_s, 6),
            f"r{r_val}_se_steps": round(se_s, 6),
            f"r{r_val}_ratio": round(ratio, 6),
            f"r{r_val}_se_ratio": round(se_ratio, 6),
        })
        print(
            f"| {r_val} | {N_TRIALS} | {verified_count}/{nontriv_count} | "
            f"{trivial_count} | {mean_s:.2f} | {se_s:.2f} | "
            f"{ratio:.4f} | {se_ratio:.4f} |",
            file=sys.stderr,
        )

    r3_ge_115 = ratios[3] >= 1.15
    r16_in_band = 0.92 <= ratios[16] <= 1.08
    r32_in_band = 0.92 <= ratios[32] <= 1.08
    all_nontriv_verified = (total_verified == total_nontrivial and total_nontrivial > 0)
    hypothesis_supported = (
        curve_certified
        and violations == 0
        and all_nontriv_verified
        and r3_ge_115
        and r16_in_band
        and r32_in_band
    )

    out.update({
        "total_solves_attempted": len(R_VALUES) * N_TRIALS,
        "total_nontrivial_collisions": total_nontrivial,
        "total_verified_recoveries": total_verified,
        "total_trivial_collisions": total_trivial,
        "all_nontrivial_verified_ok": all_nontriv_verified,
        "r3_ratio_ge_1p15_ok": r3_ge_115,
        "r16_ratio_in_0p92_1p08_ok": r16_in_band,
        "r32_ratio_in_0p92_1p08_ok": r32_in_band,
        "hypothesis_verdict": "verified" if hypothesis_supported else "falsified",
        "violations": violations,
        "all_passed": hypothesis_supported,
    })

    elapsed = time.perf_counter() - t0
    print(
        f"[T-8935] curve_certified={curve_certified} verified={total_verified}/{total_nontrivial} "
        f"trivial={total_trivial} verdict={out['hypothesis_verdict']} "
        f"violations={violations} elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
