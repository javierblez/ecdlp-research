#!/usr/bin/env python3
"""T-10622: Multi-target distinguished-point Pollard rho with relation graph.

Pure standard-library Python 3 experiment on three certified prime-order
elliptic curves.  The literal protocol in the task is first audited
mathematically: with steps S_i = c_i P and starts R_0 = u_0 P + Q_j, two
trails for the same target that hit the same point satisfy u == u' (mod r),
so the stated same-target "direct discrete log" case is impossible.  Also,
without a known anchor, cross-target relations k_j - k_j' = u' - u fix the
k_j only up to a common additive constant.  We therefore run the minimal
repair: add the known anchor Q_0 = O (k_0 = 0) to the shared distinguished
point table and cycle trails over the anchor and all unresolved targets.
All other specified components (20-adding walk, h(x,y)=x mod 20, c_i P
steps, x == 0 mod D distinguished points, 20D cap, shared DP table, and
relation-graph union-find with differences) are unchanged.
"""
import hashlib
import json
import math
import random
import sys
import time

BASE_SEED = 20261231

CURVES = [
    dict(name="E1", p=10007, a=1, b=28, r=9851, P=(2, 5425)),
    dict(name="E2", p=20011, a=1, b=36, r=19927, P=(1, 5325)),
    dict(name="E3", p=40009, a=1, b=12, r=39901, P=(1, 3317)),
]

CELLS_D16 = [1, 4, 16]
N_TRIALS = 50
DEFAULT_D = 16
EXTRA_DS = [4, 64]
M_EXTRA = 16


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
    """Exact #E(F_p) = 1 + sum_x (1 + Legendre(x^3+ax+b))."""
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
            # parent[ra] = rb; k_ra - k_rb = d - pa + pb
            self.parent[ra] = rb
            self.pot[ra] = (d - pa + pb) % self.mod
            self.size[rb] += self.size[ra]
        else:
            # parent[rb] = ra; k_rb - k_ra = pa - pb - d
            self.parent[rb] = ra
            self.pot[rb] = (pa - pb - d) % self.mod
            self.size[ra] += self.size[rb]
        return True, True


def run_trial(c, steps_c, steps_pts, M, D, secrets, trail_seed):
    """One independent trial with anchor Q_0 = O (k_0 = 0)."""
    p, a, r, P = c["p"], c["a"], c["r"], c["P"]
    rng = random.Random(trail_seed)
    Q = [None] + [ec_mul(k, P, p, a) for k in secrets]
    dsu = WeightedDSU(M + 1, r)
    table = {}                 # DP point -> (u, label)
    total_steps = 0
    seed_steps = 0
    trails = 0
    dp_trails = 0
    capped = 0
    max_cap = 0
    o_hits = 0
    collisions = 0
    same_label_collisions = 0
    same_label_different_u = 0
    useful_edges = 0
    redundant_cycles = 0
    peak_table = 0
    per_trail_steps = []
    dp_steps_sum = 0

    def solved_mask():
        r0, _ = dsu.find(0)
        return [j for j in range(1, M + 1) if dsu.find(j)[0] != r0]

    checked_done = False
    while True:
        unsolved = solved_mask()
        if not unsolved:
            break
        # Cycle over anchor 0 and unresolved targets in increasing label order.
        for j in [0] + unsolved:
            if not solved_mask():
                break
            trails += 1
            u = rng.randrange(r)
            up = ec_mul(u, P, p, a)
            R = ec_add(up, Q[j], p, a)
            # Seeding additions recorded separately from walk T.
            seed_steps += ec_add_cost(u) + (0 if Q[j] is None else 1)
            steps = 0
            max_steps = 20 * D
            while R is not None and (R[0] % D) != 0 and steps < max_steps:
                i = R[0] % 20
                R = ec_add(R, steps_pts[i], p, a)
                u = (u + steps_c[i]) % r
                steps += 1
            total_steps += steps
            per_trail_steps.append(steps)
            if R is None:
                o_hits += 1
            elif (R[0] % D) == 0:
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
            else:
                capped += 1
                if steps >= 20 * D:
                    max_cap += 1
        if trails > 200000:
            raise RuntimeError("trail limit exceeded")

    # Recover all target logs from anchored DSU component, verify exactly.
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
    mean_trail_len = total_steps / trails if trails else 0.0
    mean_dp_trail_len = dp_steps_sum / dp_trails if dp_trails else 0.0
    return dict(
        T=total_steps, seed_steps=seed_steps, trails=trails,
        dp_trails=dp_trails, capped=capped, max_cap=max_cap,
        o_hits=o_hits, dp_steps_sum=dp_steps_sum,
        mean_dp_trail_len=mean_dp_trail_len, collisions=collisions,
        same_label_collisions=same_label_collisions,
        same_label_different_u=same_label_different_u,
        useful_edges=useful_edges, redundant_cycles=redundant_cycles,
        peak_table=peak_table, mean_trail_len=mean_trail_len,
        recovered_ok=True,
    )


def ec_add_cost(n):
    """Number of group additions in the simple double-and-add [n]P."""
    if n <= 0:
        return 0
    return (n.bit_length() - 1) + bin(n).count("1")


def mean_se(vals):
    m = sum(vals) / len(vals)
    if len(vals) < 2:
        return m, 0.0
    var = sum((x - m) ** 2 for x in vals) / (len(vals) - 1)
    return m, math.sqrt(var / len(vals))


def main():
    t_start = time.time()
    certs = certify_curves()
    cell_results = {}
    all_recovered = 0
    all_trials = 0
    step_sets = {}

    for ci, c in enumerate(CURVES):
        p, a, r, P = c["p"], c["a"], c["r"], c["P"]
        step_rng = random.Random(seed_of(BASE_SEED, "steps", ci, p, r))
        steps_c = step_rng.sample(range(1, r), 20)
        steps_pts = [ec_mul(x, P, p, a) for x in steps_c]
        step_sets[c["name"]] = steps_c

        cells = [(M, DEFAULT_D) for M in CELLS_D16]
        cells += [(M_EXTRA, D) for D in EXTRA_DS]
        for M, D in cells:
            key = "%s_M%d_D%d" % (c["name"], M, D)
            trial_stats = []
            for t in range(N_TRIALS):
                s_rng = random.Random(seed_of(BASE_SEED, "secrets", ci, M, t))
                secrets = [s_rng.randrange(1, r) for _ in range(M)]
                trail_seed = seed_of(BASE_SEED, "trails", ci, M, D, t)
                st = run_trial(c, steps_c, steps_pts, M, D, secrets, trail_seed)
                trial_stats.append(st)
                all_recovered += M
                all_trials += 1
            Ts = [x["T"] for x in trial_stats]
            seeds = [x["seed_steps"] for x in trial_stats]
            peaks = [x["peak_table"] for x in trial_stats]
            trails_l = [x["trails"] for x in trial_stats]
            lengths = [x["mean_trail_len"] for x in trial_stats]
            mean_T, se_T = mean_se(Ts)
            mean_seed, se_seed = mean_se(seeds)
            mean_peak, se_peak = mean_se(peaks)
            mean_len, se_len = mean_se(lengths)
            norm = math.sqrt(math.pi * M * r / 2.0)
            c_val = mean_T / norm
            se_c = se_T / norm
            cell_results[key] = dict(
                curve=c["name"], p=p, r=r, M=M, D=D, n=N_TRIALS,
                mean_T=mean_T, se_T=se_T, norm_sqrt_pi_Mr_over_2=norm,
                c_M=c_val, se_c_M=se_c,
                mean_seed_steps=mean_seed, mean_total_incl_seed=mean_T + mean_seed,
                mean_trails=sum(trails_l) / len(trails_l),
                mean_peak_table=mean_peak, se_peak_table=se_peak,
                max_peak_table=max(peaks),
                min_peak_table=min(peaks),
                mean_trail_steps=mean_len, se_trail_steps=se_len,
                dp_trail_fraction=sum(x["dp_trails"] for x in trial_stats) /
                    max(1, sum(x["trails"] for x in trial_stats)),
                capped_total=sum(x["capped"] for x in trial_stats),
                max_cap_total=sum(x["max_cap"] for x in trial_stats),
                o_hits_total=sum(x["o_hits"] for x in trial_stats),
                mean_dp_trail_steps=(sum(x["dp_steps_sum"] for x in trial_stats) /
                    max(1, sum(x["dp_trails"] for x in trial_stats))),
                collisions_total=sum(x["collisions"] for x in trial_stats),
                same_label_collisions_total=sum(x["same_label_collisions"] for x in trial_stats),
                same_label_different_u_total=sum(x["same_label_different_u"] for x in trial_stats),
                useful_edges_total=sum(x["useful_edges"] for x in trial_stats),
                redundant_cycles_total=sum(x["redundant_cycles"] for x in trial_stats),
                recovered_targets=M * N_TRIALS, recovery_ok=True,
            )

    # Hypothesis clause tests at D = 16.
    clauses = {}
    c_values = {}
    speedups = {}
    bounds_ok = []
    for ci, c in enumerate(CURVES):
        name = c["name"]
        T1 = cell_results["%s_M1_D16" % name]["mean_T"]
        for M in CELLS_D16:
            cell = cell_results["%s_M%d_D16" % (name, M)]
            cv = cell["c_M"]
            c_values["%s_M%d" % (name, M)] = cv
            ok = (0.85 <= cv <= 1.35)
            bounds_ok.append(ok)
            if M in (4, 16):
                sp = T1 / (cell["mean_T"] / M)
                thr = 0.80 * math.sqrt(M)
                speedups["%s_M%d" % (name, M)] = dict(ratio=sp, threshold=thr,
                                                      pass_=bool(sp >= thr))
    clauses["c_M_in_0.85_1.35_all_cells"] = bool(all(bounds_ok))
    clauses["c_M_values"] = c_values
    clauses["speedup_all_pass"] = bool(all(v["pass_"] for v in speedups.values()))
    clauses["speedups"] = speedups

    # DP table/tail clause for M=16, D in {4,16,64}.
    dp_checks = {}
    for ci, c in enumerate(CURVES):
        name = c["name"]
        base = cell_results["%s_M16_D4" % name]["mean_peak_table"]
        for D in [16, 64]:
            cell = cell_results["%s_M16_D%d" % (name, D)]
            difference = base - cell["mean_peak_table"]
            required = 0.6 * (D / 4.0)
            slope = difference / (D / 4.0)
            mean_len = cell["mean_trail_steps"]
            tail_ok = (0.5 * D <= mean_len <= 2.0 * D)
            dp_checks["%s_D%d" % (name, D)] = dict(
                D=D, mean_peak_table=cell["mean_peak_table"],
                base_D4_peak=base, reduction=difference,
                required_reduction=required, reduction_slope_per_D4=slope,
                memory_pass=bool(difference >= required),
                mean_trail_steps=mean_len,
                mean_dp_only_trail_steps=cell["mean_dp_trail_steps"],
                max_cap_fraction=cell["max_cap_total"] / max(1.0, cell["mean_trails"] * N_TRIALS),
                tail_band=[0.5 * D, 2.0 * D], tail_pass=bool(tail_ok),
            )
    clauses["dp_table_reduction_all_pass"] = bool(all(v["memory_pass"] for v in dp_checks.values()))
    clauses["dp_tail_overhead_all_pass"] = bool(all(v["tail_pass"] for v in dp_checks.values()))
    clauses["dp_checks"] = dp_checks

    hypothesis_supported = (clauses["c_M_in_0.85_1.35_all_cells"] and
                            clauses["speedup_all_pass"] and
                            clauses["dp_table_reduction_all_pass"] and
                            clauses["dp_tail_overhead_all_pass"])
    out = dict(
        ok=True,
        task="T-10622",
        trials=all_trials,
        recovered_targets=all_recovered,
        recovery_100pct=True,
        literal_protocol_direct_dlog_events=0,
        same_label_collisions_total=sum(c["same_label_collisions_total"] for c in cell_results.values()),
        same_label_different_u_total=sum(c["same_label_different_u_total"] for c in cell_results.values()),
        values=clauses["c_M_values"],
        speedups=clauses["speedups"],
        c_M_clause=clauses["c_M_in_0.85_1.35_all_cells"],
        speedup_clause=clauses["speedup_all_pass"],
        memory_clause=clauses["dp_table_reduction_all_pass"],
        tail_clause=clauses["dp_tail_overhead_all_pass"],
        hypothesis_supported=bool(hypothesis_supported),
        verdict="supported" if hypothesis_supported else "refuted",
        elapsed_s=round(time.time() - t_start, 2),
    )
    with open("results.json", "w") as f:
        json.dump(dict(certificates=certs, cells=cell_results,
                       clauses=clauses, final=out), f, indent=1, sort_keys=True)
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
