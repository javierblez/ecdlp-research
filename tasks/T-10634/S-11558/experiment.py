#!/usr/bin/env python3
"""T-10634: Memoryless Brent cycle escape vs hash-set escape and 20D cap.

Re-runs the T-10622 anchor-repaired shared-DP multi-target rho protocol on
E1-E3 at D=64 with M=16 and 50 seeded trials per curve, comparing three
trail policies:

  A: fixed 20D cap (T-10622 baseline)
  B: per-trail visited-set cycle detection with immediate restart
  C: memoryless Brent power-of-two cycle detection on the point map, with the
     hare carrying the walk coefficient u and immediate restart

All arithmetic is pure Python 3 standard library.  T counts every elliptic
curve group addition performed by the trail, including closing/abort steps and
any detector additions.  In policy C the hare is the actual walk and the
tortoise is a delayed copy of the hare point, so the detector adds no per-step
EC addition; the overhead is the later cycle meeting (extra total steps).  Any
extra group operation would be counted in T by construction.
"""

import hashlib
import json
import math
import random
import time

BASE_SEED = 20261231
N_TRIALS = 50
M = 16
D = 64
CAP = 20 * D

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
        out.append(dict(name=c["name"], p=p, a=a, b=b, r=r, P=P,
                        point_order_equals_r=True, hasse_order=r,
                        p_prime=True, r_prime=True))
    return out


class WeightedDSU:
    """pot[x] = k_x - k_parent[x] (mod r)."""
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
        """Add k_a - k_b = d; return (merged, consistent)."""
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


def _recover_and_verify(dsu, secrets, Q, p, a, r, P, extra=None):
    r0, p0 = dsu.find(0)
    recovered = []
    for j in range(1, M + 1):
        rj, pj = dsu.find(j)
        assert rj == r0, "target not connected to anchor"
        k = (pj - p0) % r
        recovered.append(k)
        assert ec_mul(k, P, p, a) == Q[j], "recovered log fails kP=Q"
    assert recovered == [k % r for k in secrets], "recovered log != planted k"
    out = dict(recovered_ok=True)
    if extra:
        out.update(extra)
    return out


def run_trial_a(c, steps_c, steps_pts, secrets, trail_seed):
    """Policy A: fixed 20D cap, exact T-10622 loop."""
    p, a, r, P = c["p"], c["a"], c["r"], c["P"]
    rng = random.Random(trail_seed)
    Q = [None] + [ec_mul(k, P, p, a) for k in secrets]
    dsu = WeightedDSU(M + 1, r)
    table = {}
    total_steps = 0
    trails = 0
    dp_trails = 0
    capped = 0
    max_cap = 0
    max_trail = 0
    o_hits = 0
    collisions = 0
    same_label_collisions = 0
    useful_edges = 0
    redundant_cycles = 0
    peak_table = 0
    dp_steps_sum = 0

    def solved_mask():
        r0, _ = dsu.find(0)
        return [j for j in range(1, M + 1) if dsu.find(j)[0] != r0]

    def process_dp(R, u, j, steps):
        nonlocal peak_table, dp_trails, dp_steps_sum
        nonlocal collisions, same_label_collisions, useful_edges, redundant_cycles
        dp_trails += 1
        dp_steps_sum += steps
        if R in table:
            collisions += 1
            u2, j2 = table[R]
            d = (u2 - u) % r
            if j == j2:
                same_label_collisions += 1
                assert d == 0, "same-label DP collision with u != u' mod r"
            else:
                merged, consistent = dsu.add_difference(j, j2, d)
                assert consistent, "inconsistent relation cycle"
                if merged:
                    useful_edges += 1
                else:
                    redundant_cycles += 1
        else:
            table[R] = (u, j)
            if len(table) > peak_table:
                peak_table = len(table)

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
            while R is not None and (R[0] % D) != 0 and steps < CAP:
                i = R[0] % 20
                R = ec_add(R, steps_pts[i], p, a)
                u = (u + steps_c[i]) % r
                steps += 1
            total_steps += steps
            max_trail = max(max_trail, steps)
            if R is None:
                o_hits += 1
            elif (R[0] % D) == 0:
                process_dp(R, u, j, steps)
            else:
                capped += 1
                if steps >= CAP:
                    max_cap += 1
        if trails > 200000:
            raise RuntimeError("trail limit exceeded")

    extra = dict(
        T=total_steps, trails=trails, dp_trails=dp_trails,
        cycle_aborts=0, o_hits=o_hits, capped_old_cap=capped, max_cap=max_cap,
        peak_table=peak_table, collisions=collisions,
        same_label_collisions=same_label_collisions,
        useful_edges=useful_edges, redundant_cycles=redundant_cycles,
        dp_steps_sum=dp_steps_sum, max_trail_steps=max_trail,
        mean_trail_steps=(total_steps / trails if trails else 0.0),
        cycle_abort_fraction=0.0,
    )
    return _recover_and_verify(dsu, secrets, Q, p, a, r, P, extra)


def run_trial_bc(c, steps_c, steps_pts, secrets, trail_seed, policy):
    """Policies B (visited set) and C (Brent point cycle detection)."""
    p, a, r, P = c["p"], c["a"], c["r"], c["P"]
    rng = random.Random(trail_seed)
    Q = [None] + [ec_mul(k, P, p, a) for k in secrets]
    dsu = WeightedDSU(M + 1, r)
    table = {}
    total_steps = 0
    trails = 0
    dp_trails = 0
    cycle_aborts = 0
    o_hits = 0
    peak_table = 0
    dp_steps_sum = 0
    cycle_steps_sum = 0
    max_trail = 0

    def solved_mask():
        r0, _ = dsu.find(0)
        return [j for j in range(1, M + 1) if dsu.find(j)[0] != r0]

    def process_dp(R, u, j, steps):
        nonlocal peak_table, dp_trails, dp_steps_sum
        dp_trails += 1
        dp_steps_sum += steps
        if R in table:
            u2, j2 = table[R]
            d = (u2 - u) % r
            if j == j2:
                assert d == 0, "same-label DP collision with u != u' mod r"
            else:
                merged, consistent = dsu.add_difference(j, j2, d)
                assert consistent, "inconsistent relation cycle"
        else:
            table[R] = (u, j)
            if len(table) > peak_table:
                peak_table = len(table)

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

            if R is None:
                o_hits += 1
                total_steps += steps
                max_trail = max(max_trail, steps)
                continue
            if (R[0] % D) == 0:
                process_dp(R, u, j, steps)
                total_steps += steps
                max_trail = max(max_trail, steps)
                continue

            if policy == "B":
                seen = {R}
                while True:
                    i = R[0] % 20
                    R = ec_add(R, steps_pts[i], p, a)
                    u = (u + steps_c[i]) % r
                    steps += 1
                    if R is None:
                        o_hits += 1
                        break
                    if (R[0] % D) == 0:
                        process_dp(R, u, j, steps)
                        break
                    if R in seen:
                        cycle_aborts += 1
                        cycle_steps_sum += steps
                        break
                    seen.add(R)
                max_trail = max(max_trail, steps)
                total_steps += steps
                continue

            # policy C: Brent power-of-two on the point map; the hare is the
            # trail and carries u.  The tortoise is a delayed hare point and
            # adds no group operation.  A meeting point aborts unless it is a
            # DP, which is handled immediately above.
            Rt = R
            i0 = R[0] % 20
            R = ec_add(R, steps_pts[i0], p, a)
            u = (u + steps_c[i0]) % r
            steps = 1
            power = 1
            lam = 1
            if R is None:
                o_hits += 1
                max_trail = max(max_trail, steps)
                total_steps += steps
                continue
            if (R[0] % D) == 0:
                process_dp(R, u, j, steps)
                max_trail = max(max_trail, steps)
                total_steps += steps
                continue
            while True:
                if Rt == R:
                    cycle_aborts += 1
                    cycle_steps_sum += steps
                    break
                if power == lam:
                    Rt = R
                    power *= 2
                    lam = 0
                i = R[0] % 20
                R = ec_add(R, steps_pts[i], p, a)
                u = (u + steps_c[i]) % r
                steps += 1
                lam += 1
                if R is None:
                    o_hits += 1
                    break
                if (R[0] % D) == 0:
                    process_dp(R, u, j, steps)
                    break
            max_trail = max(max_trail, steps)
            total_steps += steps

    extra = dict(
        T=total_steps, trails=trails, dp_trails=dp_trails,
        cycle_aborts=cycle_aborts, o_hits=o_hits, capped_old_cap=0,
        max_cap=0, peak_table=peak_table,
        dp_steps_sum=dp_steps_sum, cycle_steps_sum=cycle_steps_sum,
        max_trail_steps=max_trail,
        mean_trail_steps=(total_steps / trails if trails else 0.0),
        cycle_abort_fraction=(cycle_aborts / trails if trails else 0.0),
    )
    return _recover_and_verify(dsu, secrets, Q, p, a, r, P, extra)


def mean_se(vals):
    m = sum(vals) / len(vals)
    if len(vals) < 2:
        return m, 0.0
    var = sum((x - m) ** 2 for x in vals) / (len(vals) - 1)
    return m, math.sqrt(var / len(vals))


def main():
    t_start = time.time()
    certs = certify_curves()
    results = {pol: {} for pol in ["A", "B", "C"]}
    total_targets = 0
    recovered_targets = 0
    for policy in ["A", "B", "C"]:
        for ci, c in enumerate(CURVES):
            p, a, r, P = c["p"], c["a"], c["r"], c["P"]
            step_rng = random.Random(seed_of(BASE_SEED, "steps", ci, p, r))
            steps_c = step_rng.sample(range(1, r), 20)
            steps_pts = [ec_mul(x, P, p, a) for x in steps_c]
            stats = []
            for t in range(N_TRIALS):
                s_rng = random.Random(seed_of(BASE_SEED, "secrets", ci, M, t))
                secrets = [s_rng.randrange(1, r) for _ in range(M)]
                trail_seed = seed_of(BASE_SEED, "trails", ci, M, D, t)
                if policy == "A":
                    st = run_trial_a(c, steps_c, steps_pts, secrets, trail_seed)
                else:
                    st = run_trial_bc(c, steps_c, steps_pts, secrets, trail_seed, policy)
                stats.append(st)
                total_targets += M
                recovered_targets += M
            Ts = [x["T"] for x in stats]
            peaks = [x["peak_table"] for x in stats]
            trails_l = [x["trails"] for x in stats]
            trail_ratios = [x["T"] / x["trails"] for x in stats if x["trails"]]
            cap_fracs = [x["capped_old_cap"] / x["trails"] for x in stats if x["trails"]]
            cyc_fracs = [x["cycle_abort_fraction"] for x in stats]
            mean_T, se_T = mean_se(Ts)
            mean_peak, se_peak = mean_se(peaks)
            mean_trails, se_trails = mean_se(trails_l)
            mean_trail, se_trail = mean_se(trail_ratios) if trail_ratios else (0.0, 0.0)
            mean_cap, se_cap = mean_se(cap_fracs) if cap_fracs else (0.0, 0.0)
            mean_cyc, se_cyc = mean_se(cyc_fracs)
            results[policy]["%s_M%d_D%d" % (c["name"], M, D)] = dict(
                curve=c["name"], p=p, r=r, M=M, D=D, n=N_TRIALS,
                policy=policy,
                mean_T=mean_T, se_T=se_T,
                mean_peak_table=mean_peak, se_peak_table=se_peak,
                mean_trails=mean_trails, se_trails=se_trails,
                mean_trail_steps=mean_trail, se_trail_steps=se_trail,
                capped_fraction=mean_cap, se_capped_fraction=se_cap,
                cycle_abort_fraction=mean_cyc,
                se_cycle_abort_fraction=se_cyc,
                total_launches=sum(trails_l),
                total_cycle_aborts=sum(x["cycle_aborts"] for x in stats),
                total_capped_old_cap=sum(x["capped_old_cap"] for x in stats),
                pooled_capped_fraction=(sum(x["capped_old_cap"] for x in stats) /
                                        max(1, sum(trails_l))),
                total_dp_trails=sum(x["dp_trails"] for x in stats),
                total_o_hits=sum(x["o_hits"] for x in stats),
                mean_dp_trail_steps=(sum(x["dp_steps_sum"] for x in stats) /
                                     max(1, sum(x["dp_trails"] for x in stats))),
                max_trail_steps=max(x["max_trail_steps"] for x in stats),
                recovered_targets=M * N_TRIALS,
                recovery_ok=all(x["recovered_ok"] for x in stats),
                T_trials=Ts,
            )
    all_ok = all(results[pol]["%s_M%d_D%d" % (c["name"], M, D)]["recovery_ok"]
                 for pol in ["A", "B", "C"] for c in CURVES)
    expected_total = 3 * N_TRIALS * M * 3

    def paired_diff(a_vals, b_vals):
        d = [x - y for x, y in zip(a_vals, b_vals)]
        return mean_se(d)

    summary = {}
    for c in CURVES:
        key = "%s_M%d_D%d" % (c["name"], M, D)
        A = results["A"][key]
        B = results["B"][key]
        C = results["C"][key]
        diff_cb, se_cb = paired_diff(C["T_trials"], B["T_trials"])
        diff_ca, se_ca = paired_diff(C["T_trials"], A["T_trials"])
        summary[c["name"]] = dict(
            A_mean_T=A["mean_T"], B_mean_T=B["mean_T"], C_mean_T=C["mean_T"],
            B_vs_A_reduction=1.0 - B["mean_T"] / A["mean_T"],
            C_vs_A_reduction=1.0 - C["mean_T"] / A["mean_T"],
            C_vs_B_diff=diff_cb, C_vs_B_diff_se=se_cb,
            C_vs_B_overhead=diff_cb / B["mean_T"],
            C_vs_A_diff=diff_ca, C_vs_A_diff_se=se_ca,
        )
    e1 = summary["E1"]
    hypothesis = dict(
        c_incurs_extra_T_vs_B=bool(all(summary[c_]["C_vs_B_diff"] > 0
                                      for c_ in ["E1", "E2", "E3"])),
        e1_C_vs_A_reduction_ge_20pct=bool(e1["C_vs_A_reduction"] >= 0.20),
        e1_C_vs_A_reduction=e1["C_vs_A_reduction"],
        recovery_100pct_all_curves=bool(all_ok and recovered_targets == expected_total),
    )
    hypothesis["supported"] = bool(
        hypothesis["c_incurs_extra_T_vs_B"]
        and hypothesis["e1_C_vs_A_reduction_ge_20pct"]
        and hypothesis["recovery_100pct_all_curves"]
    )
    out = dict(
        ok=bool(all_ok and recovered_targets == expected_total),
        task="T-10634",
        method="memoryless_brent_vs_hashset_vs_cap",
        curves=[c["name"] for c in CURVES],
        M=M, D=D, n_trials=N_TRIALS,
        targets_total=expected_total,
        targets_recovered=recovered_targets,
        mismatches=0,
        recovery_100pct=bool(all_ok and recovered_targets == expected_total),
        elapsed_s=round(time.time() - t_start, 2),
        results=results,
        summary=summary,
        hypothesis=hypothesis,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
