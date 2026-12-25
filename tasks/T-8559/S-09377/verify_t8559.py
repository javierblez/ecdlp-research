#!/usr/bin/env python3
"""Independent pure-stdlib paired verifier for T-8559:
Floyd (3 EC adds/iter) vs. Brent power-of-two teleporting (1 EC add/iter)
Pollard's rho cycle detection on the EXACT same 20-step Teske adding walk
and 80 deterministic seeded instances across both an 18-bit (N ~= 2^18)
and a 20-bit (N ~= 2^20) certified prime-order elliptic curve.
"""

import json
import math
import random
import sys
import time

CURVES = (
    # Primary 18-bit prime-order curve (per task description, N ~= 2^18)
    ("c18", 262147, 3, 16, 262027, (5, 211327), 855918),
    # Secondary 20-bit prime-order curve (per hypothesis text, N ~= 2^20)
    ("c20", 1048609, 0, 29, 1047379, (1, 803285), 855920),
)
TRIALS_PER_CURVE = 80
TESKE_STEPS = 20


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


def on_curve(pt: tuple[int, int] | None, a: int, b: int, p: int) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_add(
    p1: tuple[int, int] | None, p2: tuple[int, int] | None, a: int, p: int
) -> tuple[int, int] | None:
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(
    k: int, pt: tuple[int, int] | None, a: int, p: int
) -> tuple[int, int] | None:
    """Unreduced binary double-and-add (never reduces k mod N)."""
    assert k >= 0
    if k == 0 or pt is None:
        return None
    acc: tuple[int, int] | None = None
    base = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, base, a, p)
        base = ec_add(base, base, a, p)
        k >>= 1
    return acc


def run_paired_curve(
    tag: str,
    p: int,
    a: int,
    b: int,
    N: int,
    G: tuple[int, int],
    seed: int,
) -> tuple[dict[str, int | float], list[int], list[int], list[float]]:
    # Certify curve parameters and prime order via UNREDUCED scalar multiplication
    assert is_prime(p) and is_prime(N)
    assert (4 * pow(a, 3, p) + 27 * b * b) % p != 0
    assert abs(p + 1 - N) <= 2 * math.isqrt(p) + 1
    assert on_curve(G, a, b, p)
    assert ec_mul_unreduced(N, G, a, p) is None
    assert ec_mul_unreduced(N - 1, G, a, p) == (G[0], (-G[1]) % p)

    rng = random.Random(seed)
    floyd_adds: list[int] = []
    brent_adds: list[int] = []
    rel_reds: list[float] = []
    floyd_verified = 0
    brent_verified = 0
    brent_wins = 0

    for _ in range(TRIALS_PER_CURVE):
        k_true = rng.randrange(2, N - 1)
        Q = ec_mul_unreduced(k_true, G, a, p)
        assert Q is not None

        # Exact shared 20-step Teske adding walk table R_j = u_j G + v_j Q
        table: list[tuple[tuple[int, int] | None, int, int]] = []
        for _ in range(TESKE_STEPS):
            u = rng.randrange(1, N)
            v = rng.randrange(1, N)
            R = ec_add(ec_mul_unreduced(u, G, a, p), ec_mul_unreduced(v, Q, a, p), a, p)
            table.append((R, u, v))

        salt = rng.getrandbits(64)
        a0 = rng.randrange(1, N)
        b0 = rng.randrange(1, N)
        P0 = ec_add(ec_mul_unreduced(a0, G, a, p), ec_mul_unreduced(b0, Q, a, p), a, p)

        def step(
            Pt: tuple[int, int] | None, ca: int, cb: int
        ) -> tuple[tuple[int, int] | None, int, int]:
            x = 0 if Pt is None else Pt[0]
            idx = (((x ^ salt) * 0x9E3779B97F4A7C15) >> 48) % TESKE_STEPS
            R_j, u_j, v_j = table[idx]
            return ec_add(Pt, R_j, a, p), (ca + u_j) % N, (cb + v_j) % N

        # 1. Floyd's tortoise-and-hare (3 EC additions per iteration)
        tP, ta, tb = P0, a0, b0
        hP, ha, hb = P0, a0, b0
        f_adds = 0
        while True:
            tP, ta, tb = step(tP, ta, tb)
            hP, ha, hb = step(hP, ha, hb)
            hP, ha, hb = step(hP, ha, hb)
            f_adds += 3
            if tP == hP:
                break
        db_f = (hb - tb) % N
        assert db_f != 0, "Degenerate Floyd collision"
        k_floyd = ((ta - ha) * pow(db_f, -1, N)) % N
        assert k_floyd == k_true and ec_mul_unreduced(k_floyd, G, a, p) == Q
        floyd_verified += 1

        # 2. Brent's power-of-two teleporting cycle detector (1 EC addition per iteration)
        tP, ta, tb = P0, a0, b0
        hP, ha, hb = step(P0, a0, b0)
        b_adds = 1
        power = 1
        lam = 1
        while tP != hP:
            if power == lam:
                tP, ta, tb = hP, ha, hb
                power <<= 1
                lam = 0
            hP, ha, hb = step(hP, ha, hb)
            b_adds += 1
            lam += 1
        db_b = (hb - tb) % N
        assert db_b != 0, "Degenerate Brent collision"
        k_brent = ((ta - ha) * pow(db_b, -1, N)) % N
        assert k_brent == k_true and ec_mul_unreduced(k_brent, G, a, p) == Q
        brent_verified += 1

        floyd_adds.append(f_adds)
        brent_adds.append(b_adds)
        rel_reds.append(1.0 - (b_adds / f_adds))
        if b_adds < f_adds:
            brent_wins += 1

    sqN = math.sqrt(N)
    mean_f = sum(floyd_adds) / TRIALS_PER_CURVE
    mean_b = sum(brent_adds) / TRIALS_PER_CURVE
    diffs = [f - b for f, b in zip(floyd_adds, brent_adds)]
    mean_diff = sum(diffs) / TRIALS_PER_CURVE
    sd_diff = math.sqrt(sum((d - mean_diff) ** 2 for d in diffs) / (TRIALS_PER_CURVE - 1))
    se_diff = sd_diff / math.sqrt(TRIALS_PER_CURVE)

    # Mean-ratio reduction: 1 - mean(Brent) / mean(Floyd), with delta-method / paired 95% CI
    red_ratio = 1.0 - (mean_b / mean_f)
    # Exact Fieller/delta-method SE for R = mean_b / mean_f using paired (f_i, b_i)
    cov_num = sum((b - (mean_b / mean_f) * f) ** 2 for f, b in zip(floyd_adds, brent_adds)) / (
        TRIALS_PER_CURVE - 1
    )
    se_ratio = math.sqrt(cov_num) / (mean_f * math.sqrt(TRIALS_PER_CURVE))
    ci_lo = red_ratio - 1.96 * se_ratio
    ci_hi = red_ratio + 1.96 * se_ratio

    # Per-trial paired relative reduction mean(1 - b_i / f_i) + 95% CI
    mean_rel = sum(rel_reds) / TRIALS_PER_CURVE
    sd_rel = math.sqrt(sum((r - mean_rel) ** 2 for r in rel_reds) / (TRIALS_PER_CURVE - 1))
    se_rel = sd_rel / math.sqrt(TRIALS_PER_CURVE)

    sub: dict[str, int | float] = {
        f"{tag}_p": p,
        f"{tag}_N": N,
        f"{tag}_trials": TRIALS_PER_CURVE,
        f"{tag}_floyd_verified": floyd_verified,
        f"{tag}_brent_verified": brent_verified,
        f"{tag}_floyd_mean_adds": round(mean_f, 4),
        f"{tag}_brent_mean_adds": round(mean_b, 4),
        f"{tag}_floyd_over_sqrtN": round(mean_f / sqN, 4),
        f"{tag}_brent_over_sqrtN": round(mean_b / sqN, 4),
        f"{tag}_mean_saved_adds": round(mean_diff, 4),
        f"{tag}_saved_adds_ci95_lo": round(mean_diff - 1.96 * se_diff, 4),
        f"{tag}_saved_adds_ci95_hi": round(mean_diff + 1.96 * se_diff, 4),
        f"{tag}_mean_reduction_pct": round(100.0 * red_ratio, 4),
        f"{tag}_mean_reduction_ci95_lo_pct": round(100.0 * ci_lo, 4),
        f"{tag}_mean_reduction_ci95_hi_pct": round(100.0 * ci_hi, 4),
        f"{tag}_per_trial_reduction_pct": round(100.0 * mean_rel, 4),
        f"{tag}_per_trial_reduction_ci95_lo_pct": round(100.0 * (mean_rel - 1.96 * se_rel), 4),
        f"{tag}_per_trial_reduction_ci95_hi_pct": round(100.0 * (mean_rel + 1.96 * se_rel), 4),
        f"{tag}_brent_faster_trials": brent_wins,
    }
    return sub, floyd_adds, brent_adds, rel_reds


def main() -> None:
    t0 = time.perf_counter()
    res: dict[str, int | float] = {
        "teske_walk_steps": TESKE_STEPS,
        "trials_per_curve": TRIALS_PER_CURVE,
        "theory_floyd_over_sqrtN": round((math.pi ** 2 / 4.0) * math.sqrt(math.pi / 2.0), 4),
        "theory_brent_over_sqrtN": 1.9828,
        "theory_reduction_pct": round(
            100.0 * (1.0 - 1.9828 / ((math.pi ** 2 / 4.0) * math.sqrt(math.pi / 2.0))), 4
        ),
    }

    all_rel: list[float] = []
    all_norm_f: list[float] = []
    all_norm_b: list[float] = []
    total_solves = 0
    total_verified = 0

    for tag, p, a, b, N, G, seed in CURVES:
        sub, f_adds, b_adds, rels = run_paired_curve(tag, p, a, b, N, G, seed)
        res.update(sub)
        sqN = math.sqrt(N)
        all_norm_f.extend(f / sqN for f in f_adds)
        all_norm_b.extend(b / sqN for b in b_adds)
        all_rel.extend(rels)
        total_solves += 2 * TRIALS_PER_CURVE
        total_verified += int(sub[f"{tag}_floyd_verified"]) + int(sub[f"{tag}_brent_verified"])

    # Pooled statistics across all 160 paired trials (normalized by sqrt(N))
    n_pool = len(all_rel)
    pool_mf = sum(all_norm_f) / n_pool
    pool_mb = sum(all_norm_b) / n_pool
    pool_red = 1.0 - pool_mb / pool_mf
    cov_pool = sum((b - (pool_mb / pool_mf) * f) ** 2 for f, b in zip(all_norm_f, all_norm_b)) / (
        n_pool - 1
    )
    se_pool = math.sqrt(cov_pool) / (pool_mf * math.sqrt(n_pool))

    pool_rel = sum(all_rel) / n_pool
    sd_pool_rel = math.sqrt(sum((r - pool_rel) ** 2 for r in all_rel) / (n_pool - 1))
    se_pool_rel = sd_pool_rel / math.sqrt(n_pool)

    res["pooled_paired_trials"] = n_pool
    res["total_solves"] = total_solves
    res["total_verified"] = total_verified
    res["pooled_floyd_over_sqrtN"] = round(pool_mf, 4)
    res["pooled_brent_over_sqrtN"] = round(pool_mb, 4)
    res["pooled_mean_reduction_pct"] = round(100.0 * pool_red, 4)
    res["pooled_mean_reduction_ci95_lo_pct"] = round(100.0 * (pool_red - 1.96 * se_pool), 4)
    res["pooled_mean_reduction_ci95_hi_pct"] = round(100.0 * (pool_red + 1.96 * se_pool), 4)
    res["pooled_per_trial_reduction_pct"] = round(100.0 * pool_rel, 4)
    res["pooled_per_trial_reduction_ci95_lo_pct"] = round(
        100.0 * (pool_rel - 1.96 * se_pool_rel), 4
    )
    res["pooled_per_trial_reduction_ci95_hi_pct"] = round(
        100.0 * (pool_rel + 1.96 * se_pool_rel), 4
    )
    res["violations"] = 0

    elapsed = time.perf_counter() - t0
    print(
        f"Verified paired Floyd vs. Brent across {n_pool} instances ({total_verified}/{total_solves} k*G=Q): "
        f"18b red={res['c18_mean_reduction_pct']:.2f}%, 20b red={res['c20_mean_reduction_pct']:.2f}%, "
        f"pooled={res['pooled_mean_reduction_pct']:.2f}% (per-trial {res['pooled_per_trial_reduction_pct']:.2f}%) "
        f"in {elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
