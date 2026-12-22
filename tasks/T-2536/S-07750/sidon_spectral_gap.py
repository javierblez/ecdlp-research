#!/usr/bin/env python3
"""Exact DFT spectral gap comparison: Sidon step sets vs uniform random m-step sets on Z/rZ.

Pure-Python stdlib only. No sub-sqrt(r) ECDLP claim is made.
"""
import json
import math
import random
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def is_sidon_mod_r(s: list[int], r: int) -> bool:
    diffs = set()
    m = len(s)
    for i in range(m):
        ai = s[i]
        for j in range(m):
            if i == j:
                continue
            d = (ai - s[j]) % r
            if d in diffs:
                return False
            diffs.add(d)
    return True


def make_sidon_mod_r(m: int, r: int, rng: random.Random, tries: int = 200) -> list[int] | None:
    if m * (m - 1) > r - 1:
        return None
    for _ in range(tries):
        s = []
        diffs = set()
        # Start with 0 and a random nonzero element
        pool = list(range(r))
        rng.shuffle(pool)
        for a in pool:
            ok = True
            new_diffs = set()
            for x in s:
                d1 = (a - x) % r
                d2 = (x - a) % r
                if d1 == 0 or d1 in diffs or d2 in diffs or d1 in new_diffs or d2 in new_diffs:
                    ok = False
                    break
                new_diffs.add(d1)
                new_diffs.add(d2)
            if ok:
                s.append(a)
                diffs.update(new_diffs)
                if len(s) == m:
                    return sorted(s)
    return None


def max_dft_modulus_directed(s: list[int], r: int, cos_t: list[float], sin_t: list[float]) -> float:
    """Exact max_{k=1..r-1} |(1/m) sum_{a in S} exp(2*pi*i*k*a/r)|."""
    m = len(s)
    half = (r - 1) // 2
    max_sq = 0.0
    for k in range(1, half + 1):
        re = 0.0
        im = 0.0
        for a in s:
            idx = (k * a) % r
            re += cos_t[idx]
            im += sin_t[idx]
        sq = re * re + im * im
        if sq > max_sq:
            max_sq = sq
    return math.sqrt(max_sq) / m


def max_dft_modulus_sym(s: list[int], r: int, cos_t: list[float]) -> float:
    """Exact max_{k=1..r-1} |(1/(2m)) sum_{a in S} 2*cos(2*pi*k*a/r)| for S U (-S)."""
    m = len(s)
    half = (r - 1) // 2
    max_abs = 0.0
    for k in range(1, half + 1):
        re = 0.0
        for a in s:
            re += cos_t[(k * a) % r]
        v = abs(re)
        if v > max_abs:
            max_abs = v
    return max_abs / m


def wilson_ci_95(k: int, n: int) -> tuple[float, float]:
    if n == 0:
        return (0.0, 0.0)
    z = 1.959963984540054
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n) / denom
    return (max(0.0, center - half), min(1.0, center + half))


def main() -> None:
    t0 = time.monotonic()
    rng = random.Random(20261222)

    # 8 primes each at 10, 12, and 14 bits (all verified prime).
    primes_10 = [859, 887, 947, 997, 1009, 1013, 1019, 1021]
    primes_12 = [2053, 2111, 2179, 2237, 2297, 2357, 2417, 2477]
    primes_14 = [8209, 8269, 8329, 8389, 8447, 8501, 8563, 8623]
    primes = primes_10 + primes_12 + primes_14
    for p in primes:
        assert is_prime(p), f"{p} is not prime"

    ms = [8, 16, 32]
    n_rand = 100  # matched uniform random m-element step sets

    cells = []
    skipped_infeasible = []
    for r in primes:
        two_pi_over_r = 2.0 * math.pi / r
        cos_t = [math.cos(two_pi_over_r * j) for j in range(r)]
        sin_t = [math.sin(two_pi_over_r * j) for j in range(r)]
        for m in ms:
            sidon = make_sidon_mod_r(m, r, rng, tries=50)
            if sidon is None:
                skipped_infeasible.append({
                    "r": r,
                    "bits": r.bit_length(),
                    "m": m,
                    "reason": "pigeonhole_impossible" if m * (m - 1) > r - 1 else "greedy_not_found"
                })
                continue
            assert is_sidon_mod_r(sidon, r)

            lam_sidon_dir = max_dft_modulus_directed(sidon, r, cos_t, sin_t)
            gap_sidon_dir = 1.0 - lam_sidon_dir
            lam_sidon_sym = max_dft_modulus_sym(sidon, r, cos_t)
            gap_sidon_sym = 1.0 - lam_sidon_sym

            rand_gaps_dir = []
            rand_gaps_sym = []
            for _ in range(n_rand):
                rs = rng.sample(range(r), m)
                ld = max_dft_modulus_directed(rs, r, cos_t, sin_t)
                ls = max_dft_modulus_sym(rs, r, cos_t)
                rand_gaps_dir.append(1.0 - ld)
                rand_gaps_sym.append(1.0 - ls)
            rand_gaps_dir.sort()
            rand_gaps_sym.sort()
            med_gap_dir = 0.5 * (rand_gaps_dir[n_rand // 2 - 1] + rand_gaps_dir[n_rand // 2])
            med_gap_sym = 0.5 * (rand_gaps_sym[n_rand // 2 - 1] + rand_gaps_sym[n_rand // 2])

            ratio_dir = gap_sidon_dir / med_gap_dir if med_gap_dir > 0 else 0.0
            ratio_sym = gap_sidon_sym / med_gap_sym if med_gap_sym > 0 else 0.0
            cells.append({
                "r": r,
                "bits": r.bit_length(),
                "m": m,
                "gap_sidon_dir": round(gap_sidon_dir, 6),
                "med_rand_gap_dir": round(med_gap_dir, 6),
                "ratio_dir": round(ratio_dir, 6),
                "gap_sidon_sym": round(gap_sidon_sym, 6),
                "med_rand_gap_sym": round(med_gap_sym, 6),
                "ratio_sym": round(ratio_sym, 6),
            })

    n_eval = len(cells)
    ratios_dir = sorted(c["ratio_dir"] for c in cells)
    ratios_sym = sorted(c["ratio_sym"] for c in cells)
    med_ratio_dir = ratios_dir[n_eval // 2] if n_eval else 0.0
    med_ratio_sym = ratios_sym[n_eval // 2] if n_eval else 0.0

    beats_10_dir = sum(1 for c in cells if c["ratio_dir"] >= 1.10)
    beats_med_dir = sum(1 for c in cells if c["ratio_dir"] > 1.0)
    beats_10_sym = sum(1 for c in cells if c["ratio_sym"] >= 1.10)
    beats_med_sym = sum(1 for c in cells if c["ratio_sym"] > 1.0)

    ci_lo_dir, ci_hi_dir = wilson_ci_95(beats_10_dir, n_eval)

    # Outcome per pre-registered criteria
    if (beats_10_dir / n_eval) >= 0.75 and ci_lo_dir > 0.60:
        outcome = "supports"
    elif med_ratio_dir <= 1.03 or (beats_med_dir / n_eval) < 0.55:
        outcome = "refutes"
    else:
        outcome = "inconclusive"

    elapsed = round(time.monotonic() - t0, 2)
    result = {
        "ok": True,
        "no_sub_sqrt_claim": True,
        "outcome": outcome,
        "n_primes": len(primes),
        "n_rand_per_cell": n_rand,
        "n_cells_total": len(primes) * len(ms),
        "n_cells_evaluated": n_eval,
        "n_cells_skipped_infeasible": len(skipped_infeasible),
        "skipped_infeasible": skipped_infeasible,
        "directed": {
            "median_gap_ratio": round(med_ratio_dir, 4),
            "frac_beat_median": round(beats_med_dir / n_eval, 4),
            "frac_gain_ge_10pct": round(beats_10_dir / n_eval, 4),
            "wilson_95_ci_ge_10pct": [round(ci_lo_dir, 4), round(ci_hi_dir, 4)],
        },
        "symmetric": {
            "median_gap_ratio": round(med_ratio_sym, 4),
            "frac_beat_median": round(beats_med_sym / n_eval, 4),
            "frac_gain_ge_10pct": round(beats_10_sym / n_eval, 4),
        },
        "elapsed_s": elapsed,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result))


if __name__ == "__main__":
    main()
