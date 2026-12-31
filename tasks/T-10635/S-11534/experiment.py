#!/usr/bin/env python3
"""T-10635: Fruitless-cycle incidence law across 48 curve-stepset-D cells.

Pure standard-library Python 3 experiment on three certified prime-order
curves, 8 deterministic step sets per curve, D in {16, 64}, M = 16 targets,
and 30 seeded trials per cell.

For every launched trail we simulate the deterministic 20-adding walk
h(x,y) = x mod 20 up to its first terminal event (O or distinguished point)
and record two lengths from the same trajectory:
  * baseline cap length: min(first terminal step, 20D)
  * cycle-escape length: first terminal step, or first repeated nonterminal
    point (cycle abort) if that happens first.
This reproduces both the T-10622 capped baseline and the T-10630 immediate
cycle-restart protocol on exactly the same launched trail stream.  We verify
the exact integer coupling identity

  T_cap - T_cyc = C * (20D - mu_c),

where C is the number of cycle-aborted trails among N launches, p_c = C/N,
mu_c = (sum of cycle abort lengths)/C, and Lbar = T_cap/N.  Dividing by
N * Lbar gives the per-cell identity

  (T_cap - T_cyc) / (N * Lbar) = p_c * (20D - mu_c) / Lbar.

We also classify whether total T reduction is at least 20 percent using both
exact integer cross-multiplication and the floating-point hypothesis test
p_c * (20D - mu_c) >= 0.20 * Lbar.

All arithmetic, certificates, step sets, trials, and report numbers are
deterministic (SHA-256-derived seeds) and standard-library only.
"""
import hashlib
import json
import math
import random
import time

BASE_SEED = 20261231
N_TRIALS = 30
M = 16
DS = [16, 64]
N_STEPSETS = 8

CURVES = [
    dict(name="E1", p=10007, a=1, b=28, r=9851, P=(2, 5425)),
    dict(name="E2", p=20011, a=1, b=36, r=19927, P=(1, 5325)),
    dict(name="E3", p=40009, a=1, b=12, r=39901, P=(1, 3317)),
]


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


def run_trial(c, steps_c, steps_pts, M, D, secrets, trail_seed):
    """Paired baseline-cap and cycle-escape simulation on one seeded trial.

    Both protocols share the same random launch stream (one fresh u and
    label per launch).  All non-cycle trails terminate identically; every
    cycle-aborted trail has baseline cap length exactly 20D (the orbit loops
    among nonterminal states forever), so the coupling identity is exact.
    """
    p, a, r, P = c["p"], c["a"], c["r"], c["P"]
    rng = random.Random(trail_seed)
    Q = [None] + [ec_mul(k, P, p, a) for k in secrets]
    dsu = WeightedDSU(M + 1, r)
    table = {}                 # DP point -> (u, label)
    cap20 = 20 * D

    total_cap = 0
    total_cyc = 0
    trails = 0
    dp_trails = 0
    o_hits = 0
    cycle_aborts = 0
    cycle_len_sum = 0
    baseline_cap_hits = 0
    post_cap_terminal = 0
    max_cycle_len = 0
    collisions = 0
    same_label_collisions = 0
    same_label_different_u = 0
    useful_edges = 0
    redundant_cycles = 0
    peak_table = 0
    recovered_ok = True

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
            steps = 0
            b_len = None
            c_len = None
            is_cycle = False

            if R is None:
                o_hits += 1
                b_len = 0
                c_len = 0
            elif (R[0] % D) == 0:
                dp_trails += 1
                b_len = 0
                c_len = 0
                collisions, useful_edges, redundant_cycles, \
                    same_label_collisions, same_label_different_u, \
                    peak_table = handle_dp(
                        R, u, j, table, dsu, r, collisions,
                        useful_edges, redundant_cycles,
                        same_label_collisions, same_label_different_u,
                        peak_table)
                # Peak update handled inside handle_dp below via table length.
            else:
                seen = {R}
                while True:
                    if steps >= cap20 and b_len is None:
                        # Baseline has stopped at its cap; cycle escape keeps
                        # walking in the same deterministic orbit to its own
                        # stopping event (terminal DP/O or first repeat).
                        b_len = cap20
                        baseline_cap_hits += 1
                    i = R[0] % 20
                    R = ec_add(R, steps_pts[i], p, a)
                    u = (u + steps_c[i]) % r
                    steps += 1
                    if R is None:
                        o_hits += 1
                        if b_len is None:
                            b_len = steps
                        elif steps > cap20:
                            post_cap_terminal += 1
                        c_len = steps
                        break
                    if (R[0] % D) == 0:
                        dp_trails += 1
                        if b_len is None:
                            b_len = steps
                        elif steps > cap20:
                            post_cap_terminal += 1
                        if b_len is not None and b_len == cap20 and \
                                steps > cap20:
                            pass
                        c_len = steps
                        collisions, useful_edges, redundant_cycles, \
                            same_label_collisions, same_label_different_u, \
                            peak_table = handle_dp(
                                R, u, j, table, dsu, r, collisions,
                                useful_edges, redundant_cycles,
                                same_label_collisions, same_label_different_u,
                                peak_table)
                        break
                    if R in seen:
                        is_cycle = True
                        cycle_aborts += 1
                        cycle_len_sum += steps
                        if steps > max_cycle_len:
                            max_cycle_len = steps
                        c_len = steps
                        if b_len is None:
                            # Orbit is trapped in a DP/O-free cycle, so the
                            # 20D-capped baseline must run to exactly 20D.
                            b_len = cap20
                            baseline_cap_hits += 1
                        break
                    seen.add(R)
            if b_len is None:
                b_len = cap20
                baseline_cap_hits += 1
            if c_len is None:
                c_len = steps
            total_cap += b_len
            total_cyc += c_len
        if trails > 200000:
            raise RuntimeError("trail limit exceeded")

    r0, p0 = dsu.find(0)
    recovered = []
    for j in range(1, M + 1):
        rj, pj = dsu.find(j)
        if rj != r0:
            recovered_ok = False
            break
        k = (pj - p0) % r
        recovered.append(k)
        if ec_mul(k, P, p, a) != Q[j]:
            recovered_ok = False
            break
    if recovered_ok:
        if recovered != [k % r for k in secrets]:
            recovered_ok = False
    if same_label_different_u != 0:
        recovered_ok = False
    return dict(
        T_cap=total_cap, T_cyc=total_cyc, trails=trails,
        dp_trails=dp_trails, o_hits=o_hits,
        cycle_aborts=cycle_aborts, cycle_len_sum=cycle_len_sum,
        baseline_cap_hits=baseline_cap_hits,
        post_cap_terminal=post_cap_terminal,
        max_cycle_len=max_cycle_len, collisions=collisions,
        same_label_collisions=same_label_collisions,
        same_label_different_u=same_label_different_u,
        useful_edges=useful_edges, redundant_cycles=redundant_cycles,
        peak_table=peak_table, recovered_ok=recovered_ok,
        M_recovered=M if recovered_ok else 0,
    )


def handle_dp(R, u, j, table, dsu, r, collisions, useful_edges,
              redundant_cycles, same_label_collisions,
              same_label_different_u, peak_table):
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
    return (collisions, useful_edges, redundant_cycles,
            same_label_collisions, same_label_different_u, peak_table)


def mean_se(vals):
    m = sum(vals) / len(vals)
    if len(vals) < 2:
        return m, 0.0
    var = sum((x - m) ** 2 for x in vals) / (len(vals) - 1)
    return m, math.sqrt(var / len(vals))


def main():
    t_start = time.time()
    certs = certify_curves()
    cells = {}
    total_targets = 0
    total_recovered = 0
    total_trials = 0
    total_launches = 0
    total_cycle_aborts = 0
    total_cycle_len_sum = 0
    total_T_cap = 0
    total_T_cyc = 0
    identity_mismatches = 0
    threshold_mismatches = 0
    max_abs_rhs_lhs_residual = 0.0
    total_post_cap_terminal = 0

    for ci, c in enumerate(CURVES):
        p, a, r, P = c["p"], c["a"], c["r"], c["P"]
        for s in range(N_STEPSETS):
            step_rng = random.Random(
                seed_of(BASE_SEED, "stepset", s, ci, p, r))
            steps_c = step_rng.sample(range(1, r), 20)
            steps_pts = [ec_mul(x, P, p, a) for x in steps_c]
            for D in DS:
                key = "%s_S%d_D%d" % (c["name"], s, D)
                stats = []
                for t in range(N_TRIALS):
                    sec_rng = random.Random(
                        seed_of(BASE_SEED, "secrets", ci, M, t))
                    secrets = [sec_rng.randrange(1, r) for _ in range(M)]
                    trail_seed = seed_of(
                        BASE_SEED, "trails", ci, M, D, t)
                    st = run_trial(c, steps_c, steps_pts, M, D,
                                   secrets, trail_seed)
                    if not st["recovered_ok"]:
                        raise AssertionError(
                            "recovery failure in %s trial %d" % (key, t))
                    stats.append(st)
                    total_trials += 1
                    total_targets += M
                    total_recovered += st["M_recovered"]
                    total_launches += st["trails"]
                    total_cycle_aborts += st["cycle_aborts"]
                    total_cycle_len_sum += st["cycle_len_sum"]
                    total_T_cap += st["T_cap"]
                    total_T_cyc += st["T_cyc"]
                    total_post_cap_terminal += st["post_cap_terminal"]

                T_cap = sum(x["T_cap"] for x in stats)
                T_cyc = sum(x["T_cyc"] for x in stats)
                N_launch = sum(x["trails"] for x in stats)
                C = sum(x["cycle_aborts"] for x in stats)
                cycle_len_sum = sum(x["cycle_len_sum"] for x in stats)
                Lbar = T_cap / N_launch
                p_c = C / N_launch
                mu_c = cycle_len_sum / C if C else 0.0

                # Exact integer coupling: observed total saving vs predicted.
                observed_diff = T_cap - T_cyc
                predicted_diff = C * (20 * D) - cycle_len_sum
                identity_exact = (observed_diff == predicted_diff)
                if not identity_exact:
                    identity_mismatches += 1
                lhs = observed_diff / (N_launch * Lbar)
                rhs = p_c * (20 * D - mu_c) / Lbar
                residual = lhs - rhs
                if abs(residual) > max_abs_rhs_lhs_residual:
                    max_abs_rhs_lhs_residual = abs(residual)

                # Exact threshold classification (no floating-point ties).
                # observed saving >= 20%  <=>  5*(T_cap - T_cyc) >= T_cap
                obs_ge20 = 5 * observed_diff >= T_cap
                # predicted p_c*(20D - mu_c) >= 0.20*Lbar
                # <=> 5*(C*20D - cycle_len_sum) >= T_cap
                pred_ge20 = 5 * predicted_diff >= T_cap
                if obs_ge20 != pred_ge20:
                    threshold_mismatches += 1
                reduction = observed_diff / T_cap
                predicted_reduction = (
                    p_c * (20 * D - mu_c) / Lbar)

                trial_reds = [
                    (x["T_cap"] - x["T_cyc"]) / x["T_cap"] for x in stats]
                mean_trial_red, se_trial_red = mean_se(trial_reds)
                trial_cap_T = [x["T_cap"] for x in stats]
                trial_cyc_T = [x["T_cyc"] for x in stats]
                mean_T_cap, se_T_cap = mean_se(trial_cap_T)
                mean_T_cyc, se_T_cyc = mean_se(trial_cyc_T)

                cells[key] = dict(
                    curve=c["name"], p=p, r=r, stepset=s, D=D, M=M,
                    n_trials=N_TRIALS,
                    T_cap=T_cap, T_cyc=T_cyc,
                    mean_T_cap_per_trial=mean_T_cap,
                    se_T_cap_per_trial=se_T_cap,
                    mean_T_cyc_per_trial=mean_T_cyc,
                    se_T_cyc_per_trial=se_T_cyc,
                    N_launch=N_launch,
                    total_cycle_aborts=C,
                    total_cycle_len_sum=cycle_len_sum,
                    p_c=p_c, mu_c=mu_c, Lbar=Lbar,
                    max_cycle_len=max(x["max_cycle_len"] for x in stats),
                    total_baseline_cap_hits=sum(
                        x["baseline_cap_hits"] for x in stats),
                    total_post_cap_terminal=sum(
                        x["post_cap_terminal"] for x in stats),
                    observed_T_reduction=reduction,
                    predicted_T_reduction=predicted_reduction,
                    identity_lhs=lhs, identity_rhs=rhs,
                    identity_residual=residual,
                    identity_exact=bool(identity_exact),
                    threshold_LHS_ge20=bool(obs_ge20),
                    threshold_RHS_ge20=bool(pred_ge20),
                    threshold_match=bool(obs_ge20 == pred_ge20),
                    mean_trial_reduction=mean_trial_red,
                    se_trial_reduction=se_trial_red,
                    recovered_targets=sum(
                        x["M_recovered"] for x in stats),
                    total_targets=M * N_TRIALS,
                    recovery_ok=True,
                    total_dp_trails=sum(
                        x["dp_trails"] for x in stats),
                    total_o_hits=sum(x["o_hits"] for x in stats),
                    total_useful_edges=sum(
                        x["useful_edges"] for x in stats),
                    total_redundant_cycles=sum(
                        x["redundant_cycles"] for x in stats),
                    total_same_label_collisions=sum(
                        x["same_label_collisions"] for x in stats),
                    total_same_label_different_u=sum(
                        x["same_label_different_u"] for x in stats),
                    mean_peak_table=sum(x["peak_table"] for x in stats)
                    / N_TRIALS,
                )

    all_identity = (identity_mismatches == 0)
    all_threshold = (threshold_mismatches == 0)
    recovery_100 = (total_recovered == total_targets and
                    total_targets == 48 * N_TRIALS * M)
    cells_ge20 = sum(1 for v in cells.values() if v["threshold_LHS_ge20"])
    cells_lt20 = len(cells) - cells_ge20

    out = dict(
        ok=True,
        task="T-10635",
        cells=len(cells),
        trials=total_trials,
        total_launches=total_launches,
        total_cycle_aborts=total_cycle_aborts,
        total_cycle_len_sum=total_cycle_len_sum,
        total_T_cap=total_T_cap,
        total_T_cyc=total_T_cyc,
        total_post_cap_terminal=total_post_cap_terminal,
        recovered_targets=total_recovered,
        total_targets=total_targets,
        recovery_100pct=bool(recovery_100),
        identity_mismatches=identity_mismatches,
        identity_exact_all_cells=bool(all_identity),
        max_abs_identity_residual=max_abs_rhs_lhs_residual,
        threshold_mismatches=threshold_mismatches,
        threshold_classification_zero_mismatch=bool(all_threshold),
        cells_reduction_ge20=cells_ge20,
        cells_reduction_lt20=cells_lt20,
        hypothesis_supported=bool(all_identity and all_threshold and
                                  recovery_100),
        elapsed_s=round(time.time() - t_start, 2),
    )
    with open("results.json", "w") as f:
        json.dump(dict(certificates=certs, cells=cells, final=out),
                  f, indent=1, sort_keys=True)
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
