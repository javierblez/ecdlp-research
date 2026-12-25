#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9008:
Centered-prior Pollard kangaroo speedup with mean jump 0.35*sqrt(W)
vs standard 0.50*sqrt(W) on triangular-prior targets.

Uses the explicit prime-order curve E/F_p : y^2 = x^3 + 7 over
p = 1048783 with prime order r = 1050337 > 2^20.  Generates 80 seeded
targets k in [0, W-1], W = 2^16, from the triangular distribution
k = floor((u1+u2)/2), then runs the same centered 2-kangaroo solver
(tame at W/2, DP rate 1/16) with two jump tables whose mean jumps are
0.50*sqrt(W) and 0.35*sqrt(W).  Reports mean total EC additions /
sqrt(W), percentage reduction, 80/80 exact recovery, and verdict.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic benchmark only; no ECDLP complexity or security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9008
W = 1 << 16
HALF_W = W // 2
SQRT_W = 256
N_TARGETS = 80
DP_MASK = 15
R_JUMPS = 32
P_MOD = 1048783
CURVE_B = 7
ORDER_R = 1050337
HALF_P = (P_MOD - 1) // 2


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


def sqrt_mod_p3(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    y = pow(n, (p + 1) // 4, p)
    return min(y, p - y) if y * y % p == n else None


def find_generator():
    for x in range(1, P_MOD):
        rhs = (x * x * x + CURVE_B) % P_MOD
        y = sqrt_mod_p3(rhs, P_MOD)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("no generator")


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P_MOD)


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    p = P_MOD
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, pt):
    if k == 0 or pt is None:
        return None
    if k < 0:
        pt = ec_neg(pt)
        k = -k
    res = None
    cur = pt
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        n >>= 1
    return res


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + CURVE_B)) % P_MOD == 0


def make_jump_table(mu_target, seed):
    """32 distinct positive jumps with mean closest to mu_target and gcd 1."""
    target_sum = int(round(mu_target * R_JUMPS))
    hi = max(2 * R_JUMPS + 4, 2 * int(math.ceil(mu_target)) + 2)
    for offset in range(100):
        jr = random.Random(seed + offset)
        pool = list(range(1, hi + 1))
        js = sorted(jr.sample(pool, R_JUMPS))
        for _ in range(10000):
            s = sum(js)
            if s == target_sum:
                break
            i = jr.randrange(R_JUMPS)
            delta = 1 if s < target_sum else -1
            cand = js[i] + delta
            if 1 <= cand <= hi and cand not in js:
                js[i] = cand
            js.sort()
        if sum(js) == target_sum and math.gcd(*js) == 1:
            pts = [ec_mul_unreduced(s, GLOBAL_GEN) for s in js]
            if all(on_curve(pt) for pt in pts):
                return js, pts
    raise RuntimeError("could not build jump table")


def jump_index(pt, salt):
    return (((pt[0] ^ salt) * 2654435761) >> 16) & (R_JUMPS - 1)


def run_2k(targets, jumps, jump_pts, base_pt):
    steps_list = []
    verified = 0
    for tidx, (k_true, target_q) in enumerate(targets):
        salt = (tidx + 1) * 0x517CC1B7
        t_pt, t_d = base_pt, 0
        w_pt, w_d = target_q, 0
        dp = {}
        steps = 0
        k_rec = None
        while steps < 100000:
            # Tame step
            idx = jump_index(t_pt, salt) if t_pt else 0
            t_pt = ec_add(t_pt, jump_pts[idx])
            t_d += jumps[idx]
            steps += 1
            if t_pt is not None and (t_pt[0] & DP_MASK) == 0:
                if t_pt in dp and dp[t_pt][0] == 1:
                    k_rec = (HALF_W + t_d - dp[t_pt][1]) % ORDER_R
                    break
                dp[t_pt] = (0, t_d)
            # Wild step
            idx = jump_index(w_pt, salt) if w_pt else 0
            w_pt = ec_add(w_pt, jump_pts[idx])
            w_d += jumps[idx]
            steps += 1
            if w_pt is not None and (w_pt[0] & DP_MASK) == 0:
                if w_pt in dp and dp[w_pt][0] == 0:
                    k_rec = (HALF_W + dp[w_pt][1] - w_d) % ORDER_R
                    break
                dp[w_pt] = (1, w_d)
        if (k_rec == k_true
                and ec_mul_unreduced(k_rec, GLOBAL_GEN) == target_q):
            verified += 1
        steps_list.append(steps)
    return steps_list, verified


GLOBAL_GEN = None


def mean_se(vals):
    n = len(vals)
    m = sum(vals) / n
    var = sum((v - m) ** 2 for v in vals) / n
    return m, math.sqrt(var / n)


def main():
    global GLOBAL_GEN
    t0 = time.perf_counter()
    violations = 0

    p_prime = is_prime_trial(P_MOD)
    r_prime = is_prime_trial(ORDER_R)
    r_gt_2_20 = ORDER_R > (1 << 20)
    hasse_ok = abs(P_MOD + 1 - ORDER_R) <= 2 * math.isqrt(P_MOD)
    hasse_unique = (4 * math.isqrt(P_MOD) < ORDER_R)
    gen = find_generator()
    GLOBAL_GEN = gen
    gen_on = on_curve(gen)
    rG_ok = ec_mul_unreduced(ORDER_R, gen) is None
    rm1G_ok = ec_mul_unreduced(ORDER_R - 1, gen) == ec_neg(gen)
    curve_certified = (
        p_prime and r_prime and r_gt_2_20 and hasse_ok and hasse_unique
        and gen_on and rG_ok and rm1G_ok
    )
    if not curve_certified:
        violations += 1

    rng = random.Random(SEED)
    targets = []
    while len(targets) < N_TARGETS:
        k = (rng.randrange(W) + rng.randrange(W)) // 2
        if k == 0:
            continue
        Q = ec_mul_unreduced(k, gen)
        if Q is None or not on_curve(Q):
            violations += 1
        targets.append((k, Q))

    base_pt = ec_mul_unreduced(HALF_W, gen)
    mu_std = 0.50 * SQRT_W       # 128.0
    mu_tuned = 0.35 * SQRT_W     # 89.6
    j_std, pts_std = make_jump_table(mu_std, SEED + 100)
    j_tuned, pts_tuned = make_jump_table(mu_tuned, SEED + 100)

    std_steps, std_ver = run_2k(targets, j_std, pts_std, base_pt)
    tuned_steps, tuned_ver = run_2k(targets, j_tuned, pts_tuned, base_pt)
    if std_ver != N_TARGETS:
        violations += 1
    if tuned_ver != N_TARGETS:
        violations += 1
    std_mean, std_se = mean_se(std_steps)
    tuned_mean, tuned_se = mean_se(tuned_steps)
    std_ratio = std_mean / SQRT_W
    tuned_ratio = tuned_mean / SQRT_W
    reduction_pct = 100.0 * (std_mean - tuned_mean) / std_mean
    reduction_ok = (reduction_pct >= 18.0)
    all_verified_ok = (std_ver == N_TARGETS and tuned_ver == N_TARGETS)

    hypothesis_ok = curve_certified and all_verified_ok and reduction_ok
    computation_ok = (
        violations == 0 and curve_certified and all_verified_ok
    )
    out = {
        "task": "T-9008",
        "seed": SEED,
        "p": P_MOD,
        "curve_b": CURVE_B,
        "r": ORDER_R,
        "W": W,
        "sqrt_W": SQRT_W,
        "targets_total": N_TARGETS,
        "p_prime_ok": p_prime,
        "r_prime_ok": r_prime,
        "r_gt_2p20_ok": r_gt_2_20,
        "hasse_unique_ok": hasse_ok and hasse_unique,
        "generator_on_curve_ok": gen_on,
        "unreduced_rG_O_ok": rG_ok,
        "unreduced_rm1G_neg_ok": rm1G_ok,
        "curve_certified_ok": curve_certified,
        "standard_mean_jump": round(sum(j_std) / R_JUMPS, 6),
        "tuned_mean_jump": round(sum(j_tuned) / R_JUMPS, 6),
        "standard_mean_steps": round(std_mean, 6),
        "standard_steps_over_sqrtW": round(std_ratio, 6),
        "standard_se_over_sqrtW": round(std_se / SQRT_W, 6),
        "tuned_mean_steps": round(tuned_mean, 6),
        "tuned_steps_over_sqrtW": round(tuned_ratio, 6),
        "tuned_se_over_sqrtW": round(tuned_se / SQRT_W, 6),
        "reduction_percent": round(reduction_pct, 6),
        "reduction_ge_18pct_ok": reduction_ok,
        "standard_verified": std_ver,
        "tuned_verified": tuned_ver,
        "all_80_verified_ok": all_verified_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "computation_ok": computation_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        "| method | mean jump | mean steps | steps/sqrtW | verified |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|", file=sys.stderr)
    print(
        f"| standard | {sum(j_std)/R_JUMPS:.3f} | {std_mean:.3f} | "
        f"{std_ratio:.4f} | {std_ver}/{N_TARGETS} |", file=sys.stderr,
    )
    print(
        f"| centered-prior tuned | {sum(j_tuned)/R_JUMPS:.3f} | "
        f"{tuned_mean:.3f} | {tuned_ratio:.4f} | {tuned_ver}/{N_TARGETS} |",
        file=sys.stderr,
    )
    print(
        f"Exact reduction: {reduction_pct:.3f}% (target >=18%); "
        f"all_verified={all_verified_ok}", file=sys.stderr,
    )
    print(
        f"Completed T-9008 verification in {elapsed:.3f}s; "
        f"verdict={out['hypothesis_verdict']}, computation_ok={computation_ok}, "
        f"violations={violations}", file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
