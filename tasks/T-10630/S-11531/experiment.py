#!/usr/bin/env python3
"""T-10630: Cycle-detection escape for multi-target DP Pollard rho.

This script reuses the certified curves, deterministic 20-adding walk, step
sets, secrets, trial seeds, anchor-repaired shared DP table, and weighted
union-find from T-10622 (S-11527).  The only intervention is per-trail cycle
detection: if the deterministic walk revisits any point already seen in the
current trail, the trail is aborted immediately and a fresh start is drawn.
The fixed 20D trail cap is not used.  We still record whether any trail
reaches the old 20D threshold for comparison with the capped baseline.

All arithmetic and report text are pure standard-library Python 3.
"""
import hashlib
import json
import math
import random
import time

BASE_SEED = 20261231
N_TRIALS = 50
M = 16
DS = [16, 64]

CURVES = [
    dict(name="E1", p=10007, a=1, b=28, r=9851, P=(2, 5425)),
    dict(name="E2", p=20011, a=1, b=36, r=19927, P=(1, 5325)),
    dict(name="E3", p=40009, a=1, b=12, r=39901, P=(1, 3317)),
]

# Published no-cycle-detection baseline from T-10622 (S-11527), M=16, D=64.
BASELINE_D64 = {
    "E1": dict(mean_T=4977.98, se_T=407.40, mean_peak=9.56,
               mean_trail=141.31, capped_fraction=147.0 / 1690.0,
               mean_launches=1690.0 / N_TRIALS),
    "E2": dict(mean_T=3382.88, se_T=100.61, mean_peak=12.06,
               mean_trail=102.10, capped_fraction=4.0 / 1669.0,
               mean_launches=1669.0 / N_TRIALS),
    "E3": dict(mean_T=3323.16, se_T=140.11, mean_peak=20.38,
               mean_trail=79.60, capped_fraction=23.0 / 2110.0,
               mean_launches=2110.0 / N_TRIALS),
}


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


def seed_of(*parts):
    s = ",".join(str(x) for x in parts).encode("ascii")
    return int.from_bytes(hashlib.sha256(s).digest()[:8], "big")


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p, a):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        n >>= 1
    return R


def count_points(p, a, b):
    squares = set((y * y) % p for y in range(p))
    n = 1
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        if v == 0:
            n += 1
        elif v in squares:
            n += 2
    return n


def certify_curves():
    out = []
    for c in CURVES:
        p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
        assert is_prime(p), ("p not prime", p)
        assert is_prime(r), ("r not prime", r)
        assert (4 * a * a * a + 27 * b * b) % p != 0, "singular curve"
        x, y = P
        assert (y * y - (x * x * x + a * x + b)) % p == 0, "P not on curve"
        N = count_points(p, a, b)
        assert N == r, ("group order mismatch", p, N, r)
        assert ec_mul(r, P, p, a) is None, "rP != O"
        out.append(dict(name=c["name"], p=p, a=a, b=b, r=r,
                        point_order_equals_r=True, hasse_order=r,
                        p_prime=True, r_prime=True))
    return out


class WeightedDSU:
    """Potentials: pot[x] = k_x - k_parent[x] (mod r)."""
    def __init__(self, n, mod):
        self.parent = list(range(n))
        self.size = [1] * n
        self.pot = [0] * n
        self.mod = mod

    def find(self, x):
        if self.parent[x] == x:
            return x, 0
        root, up = self.find(self.parent[x])
        self.pot[x] = (self.pot[x] + up) % self.mod
        self.parent[x] = root
        return root, self.pot[x]

    def add_difference(self, a, b, d):
        """Add equation k_a - k_b = d (mod mod); return merged, consistent."""
        ra, pa = self.find(a)
        rb, pb = self.find(b)
        if ra == rb:
            return False, ((pa - pb - d) % self.mod == 0)
        if self.size[ra] < self.size[rb]:
            self.parent[ra] = rb
            self.pot[ra] = (d - pa + pb) % self.mod
            self.size[rb] += self.size[ra]
        else:
            self.parent[rb] = ra
            self.pot[rb] = (pa - pb - d) % self.mod
            self.size[ra] += self.size[rb]
        return True, True


def ec_add_cost(n):
    if n <= 0:
        return 0
    return (n.bit_length() - 1) + bin(n).count("1")


def run_trial(c, steps_c, steps_pts, M, D, secrets, trail_seed):
    """One trial with exact per-trail cycle detection and immediate restart."""
    p, a, r, P = c["p"], c["a"], c["r"], c["P"]
    rng = random.Random(trail_seed)
    Q = [None] + [ec_mul(k, P, p, a) for k in secrets]
    dsu = WeightedDSU(M + 1, r)
    table = {}                 # DP point -> (u, label)
    total_steps = 0
    seed_steps = 0
    trails = 0
    dp_trails = 0
    cycle_aborts = 0
    o_hits = 0
    old_cap_threshold_hits = 0
    max_trail = 0
    collisions = 0
    same_label_collisions = 0
    same_label_different_u = 0
    useful_edges = 0
    redundant_cycles = 0
    peak_table = 0
    dp_steps_sum = 0
    cycle_steps_sum = 0

    def solved_mask():
        r0, _ = dsu.find(0)
        return [j for j in range(1, M + 1) if dsu.find(j)[0] != r0]

    while True:
        unsolved = solved_mask()
        if not unsolved:
            break
        for j in [0] + unsolved:
            if not solved_mask():
                break
            trails += 1
            u = rng.randrange(r)
            up = ec_mul(u, P, p, a)
            R = ec_add(up, Q[j], p, a)
            seed_steps += ec_add_cost(u) + (0 if Q[j] is None else 1)
            steps = 0
            seen = set()
            if R is not None and (R[0] % D) != 0:
                seen.add(R)
            terminated = False
            while not terminated:
                if R is None:
                    o_hits += 1
                    terminated = True
                    break
                if (R[0] % D) == 0:
                    dp_trails += 1
                    dp_steps_sum += steps
                    if R in table:
                        collisions += 1
                        u2, j2 = table[R]
                        d = (u2 - u) % r
                        if j == j2:
                            same_label_collisions += 1
                            if d != 0:
                                same_label_different_u += 1
                        else:
                            merged, consistent = dsu.add_difference(j, j2, d)
                            if not consistent:
                                raise AssertionError("inconsistent relation cycle")
                            if merged:
                                useful_edges += 1
                            else:
                                redundant_cycles += 1
                    else:
                        table[R] = (u, j)
                        if len(table) > peak_table:
                            peak_table = len(table)
                    terminated = True
                    break
                # Deterministic 20-adding step.
                i = R[0] % 20
                R = ec_add(R, steps_pts[i], p, a)
                u = (u + steps_c[i]) % r
                steps += 1
                if R is None:
                    # Terminal O will be classified on the next loop check.
                    continue
                if (R[0] % D) == 0:
                    # Terminal DP will be classified on the next loop check.
                    continue
                if R in seen:
                    cycle_aborts += 1
                    cycle_steps_sum += steps
                    terminated = True
                    break
                seen.add(R)
            total_steps += steps
            if steps > max_trail:
                max_trail = steps
            if steps >= 20 * D:
                old_cap_threshold_hits += 1
        if trails > 200000:
            raise RuntimeError("trail limit exceeded")

    r0, p0 = dsu.find(0)
    recovered = []
    for j in range(1, M + 1):
        rj, pj = dsu.find(j)
        assert rj == r0
        k = (pj - p0) % r
        recovered.append(k)
        assert ec_mul(k, P, p, a) == Q[j], "recovered log fails kP=Q"
    assert recovered == [k % r for k in secrets], "recovered log != planted k"
    assert same_label_different_u == 0
    return dict(
        T=total_steps, seed_steps=seed_steps, trails=trails,
        dp_trails=dp_trails, cycle_aborts=cycle_aborts, o_hits=o_hits,
        old_cap_threshold_hits=old_cap_threshold_hits,
        max_trail=max_trail, dp_steps_sum=dp_steps_sum,
        cycle_steps_sum=cycle_steps_sum, collisions=collisions,
        same_label_collisions=same_label_collisions,
        same_label_different_u=same_label_different_u,
        useful_edges=useful_edges, redundant_cycles=redundant_cycles,
        peak_table=peak_table, recovered_ok=True,
    )


def mean_se(vals):
    m = sum(vals) / len(vals)
    if len(vals) < 2:
        return m, 0.0
    var = sum((x - m) ** 2 for x in vals) / (len(vals) - 1)
    return m, math.sqrt(var / len(vals))


def ratio_of_sums(num_list, den_list):
    den = sum(den_list)
    if den == 0:
        return 0.0
    return sum(num_list) / den


def main():
    t_start = time.time()
    certs = certify_curves()
    cells = {}
    total_targets = 0
    total_trials = 0
    recovered_targets = 0
    mismatch_count = 0
    total_launches = 0
    total_cycle_aborts = 0
    total_dp_trails = 0
    total_old_cap_hits = 0

    for ci, c in enumerate(CURVES):
        p, a, r, P = c["p"], c["a"], c["r"], c["P"]
        step_rng = random.Random(seed_of(BASE_SEED, "steps", ci, p, r))
        steps_c = step_rng.sample(range(1, r), 20)
        steps_pts = [ec_mul(x, P, p, a) for x in steps_c]
        for D in DS:
            key = "%s_M%d_D%d" % (c["name"], M, D)
            stats = []
            for t in range(N_TRIALS):
                s_rng = random.Random(seed_of(BASE_SEED, "secrets", ci, M, t))
                secrets = [s_rng.randrange(1, r) for _ in range(M)]
                trail_seed = seed_of(BASE_SEED, "trails", ci, M, D, t)
                st = run_trial(c, steps_c, steps_pts, M, D, secrets, trail_seed)
                stats.append(st)
                total_trials += 1
                total_targets += M
                recovered_targets += M
                total_launches += st["trails"]
                total_cycle_aborts += st["cycle_aborts"]
                total_dp_trails += st["dp_trails"]
                total_old_cap_hits += st["old_cap_threshold_hits"]

            Ts = [x["T"] for x in stats]
            peaks = [x["peak_table"] for x in stats]
            trails_l = [x["trails"] for x in stats]
            mean_T, se_T = mean_se(Ts)
            mean_peak, se_peak = mean_se(peaks)
            mean_trails, se_trails = mean_se(trails_l)
            launches = sum(trails_l)
            capped_fraction = sum(x["old_cap_threshold_hits"] for x in stats) / max(1, launches)
            cycle_fraction = sum(x["cycle_aborts"] for x in stats) / max(1, launches)
            dp_fraction = sum(x["dp_trails"] for x in stats) / max(1, launches)
            o_fraction = sum(x["o_hits"] for x in stats) / max(1, launches)
            pooled_mean_trail = sum(Ts) / max(1, launches)
            trail_ratios = [x["T"] / x["trails"] for x in stats]
            mean_trail, se_trail = mean_se(trail_ratios)
            capped_ratios = [x["old_cap_threshold_hits"] / x["trails"] for x in stats]
            mean_cap_frac, se_cap_frac = mean_se(capped_ratios)
            cycle_ratios = [x["cycle_aborts"] / x["trails"] for x in stats]
            mean_cycle_frac, se_cycle_frac = mean_se(cycle_ratios)
            mean_dp_trail = (sum(x["dp_steps_sum"] for x in stats) /
                             max(1, sum(x["dp_trails"] for x in stats)))
            mean_cycle_trail = (sum(x["cycle_steps_sum"] for x in stats) /
                                max(1, sum(x["cycle_aborts"] for x in stats)))
            cells[key] = dict(
                curve=c["name"], p=p, r=r, M=M, D=D, n=N_TRIALS,
                mean_T=mean_T, se_T=se_T,
                mean_peak_table=mean_peak, se_peak_table=se_peak,
                max_peak_table=max(peaks), min_peak_table=min(peaks),
                mean_trails=mean_trails, se_trails=se_trails,
                total_launches=launches,
                mean_trail_steps=mean_trail, se_trail_steps=se_trail,
                pooled_mean_trail_steps=pooled_mean_trail,
                capped_fraction=capped_fraction,
                mean_capped_fraction=mean_cap_frac,
                se_capped_fraction=se_cap_frac,
                cycle_abort_fraction=cycle_fraction,
                mean_cycle_abort_fraction=mean_cycle_frac,
                se_cycle_abort_fraction=se_cycle_frac,
                dp_trail_fraction=dp_fraction,
                o_hit_fraction=o_fraction,
                mean_dp_trail_steps=mean_dp_trail,
                mean_cycle_abort_steps=mean_cycle_trail,
                max_trail_steps=max(x["max_trail"] for x in stats),
                total_cycle_aborts=sum(x["cycle_aborts"] for x in stats),
                total_dp_trails=sum(x["dp_trails"] for x in stats),
                total_old_cap_threshold_hits=sum(x["old_cap_threshold_hits"] for x in stats),
                total_collisions=sum(x["collisions"] for x in stats),
                total_useful_edges=sum(x["useful_edges"] for x in stats),
                total_redundant_cycles=sum(x["redundant_cycles"] for x in stats),
                total_same_label_collisions=sum(x["same_label_collisions"] for x in stats),
                total_same_label_different_u=sum(x["same_label_different_u"] for x in stats),
                recovered_targets=M * N_TRIALS,
                recovery_ok=True,
            )

    clauses = {}
    # Clause 1: E1 D=64 capped-trail fraction (trails reaching old 20D threshold) < 1%.
    e1d64 = cells["E1_M16_D64"]
    clauses["capped_fraction_E1_D64_lt_1pct"] = bool(e1d64["capped_fraction"] < 0.01)
    clauses["capped_fraction_E1_D64"] = e1d64["capped_fraction"]
    clauses["cycle_abort_fraction_E1_D64"] = e1d64["cycle_abort_fraction"]

    # Clause 2: mean steps per launched trail in [0.5D, 2D] in all cells.
    band = {}
    band_ok = True
    for key, cell in cells.items():
        D = cell["D"]
        lo, hi = 0.5 * D, 2.0 * D
        ok = lo <= cell["mean_trail_steps"] <= hi
        band[key] = dict(mean=cell["mean_trail_steps"], lo=lo, hi=hi, pass_=bool(ok))
        if not ok:
            band_ok = False
    clauses["mean_trail_in_band_all_cells"] = bool(band_ok)
    clauses["mean_trail_bands"] = band

    # Clause 3: >= 20% reduction in mean T vs stated baseline on every curve at D=64.
    tcompare = {}
    red_ok_all = True
    for c in CURVES:
        name = c["name"]
        cell = cells["%s_M16_D64" % name]
        base = BASELINE_D64[name]
        reduction = 1.0 - cell["mean_T"] / base["mean_T"]
        ok = reduction >= 0.20
        if not ok:
            red_ok_all = False
        tcompare[name] = dict(
            mean_T=cell["mean_T"], se_T=cell["se_T"],
            baseline_mean_T=base["mean_T"], baseline_se_T=base["se_T"],
            reduction_fraction=reduction, reduction_ge_20pct=bool(ok),
            T_ratio=cell["mean_T"] / base["mean_T"],
            mean_trail_steps=cell["mean_trail_steps"],
            baseline_mean_trail=base["mean_trail"],
            mean_peak_table=cell["mean_peak_table"],
            baseline_mean_peak=base["mean_peak"],
            capped_fraction=cell["capped_fraction"],
            baseline_capped_fraction=base["capped_fraction"],
        )
    clauses["T_reduction_ge_20pct_every_curve_D64"] = bool(red_ok_all)
    clauses["T_comparison_D64"] = tcompare

    # Clause 4: 100% exact recovery in all 50 trials per cell (300 trials, 4800 targets).
    recovery_ok = (recovered_targets == total_targets and mismatch_count == 0)
    clauses["recovery_100pct"] = bool(recovery_ok)

    hypothesis_supported = bool(
        clauses["capped_fraction_E1_D64_lt_1pct"]
        and clauses["mean_trail_in_band_all_cells"]
        and clauses["T_reduction_ge_20pct_every_curve_D64"]
        and clauses["recovery_100pct"]
    )
    out = dict(
        ok=True,
        task="T-10630",
        method="cycle_detection_immediate_restart",
        trials=total_trials,
        total_launches=total_launches,
        total_dp_trails=total_dp_trails,
        total_cycle_aborts=total_cycle_aborts,
        total_old_20D_threshold_hits=total_old_cap_hits,
        recovered_targets=recovered_targets,
        total_targets=total_targets,
        mismatches=mismatch_count,
        recovery_100pct=bool(recovery_ok),
        capped_fraction_E1_D64=clauses["capped_fraction_E1_D64"],
        mean_trail_in_band_all_cells=clauses["mean_trail_in_band_all_cells"],
        T_reduction_ge_20pct_every_curve_D64=clauses["T_reduction_ge_20pct_every_curve_D64"],
        T_reduction_D64={k: v["reduction_fraction"] for k, v in tcompare.items()},
        hypothesis_supported=bool(hypothesis_supported),
        verdict="supported" if hypothesis_supported else "refuted",
        elapsed_s=round(time.time() - t_start, 2),
    )
    with open("results.json", "w") as f:
        json.dump(dict(certificates=certs, cells=cells, clauses=clauses, final=out),
                  f, indent=1, sort_keys=True)
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
