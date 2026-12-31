#!/usr/bin/env python3
"""T-10638: Fruitless-cycle incidence threshold law at D = 32 and D = 128.

Fresh independent implementation (pure standard library) of the paired
cap-versus-cycle-escape benchmark on the certified prime-order curve suite
E1-E3, extending T-10635 from D in {16, 64} to D in {32, 128} with eight new
deterministic step sets per curve.

Protocol:
  * E1/F_10007: y^2=x^3+x+28, r=9851, P=(2,5425)
    E2/F_20011: y^2=x^3+x+36, r=19927, P=(1,5325)
    E3/F_40009: y^2=x^3+x+12, r=39901, P=(1,3317)
  * 8 step sets per curve: 20 distinct scalars from
    random.Random(seed_of(20261231,'stepset-next',s,ci,p,r)).sample(range(1,r),20),
    s = 0..7, where seed_of is the 8-byte big-endian prefix of SHA-256 of
    the comma-joined ASCII parts.
  * Deterministic 20-adding walk h(x,y) = x mod 20; anchor label 0 (Q_0 = O);
    M = 16 target labels per trial; shared DP predicate x(R) == 0 (mod D).
  * Secrets for trial t: random.Random(seed_of(20261231,'secrets',ci,16,t))
    .randrange(1,r), sixteen values. Trail stream seed:
    seed_of(20261231,'trails',ci,16,D,t). Thirty trials t=0..29 per cell.
  * Each launched trail is simulated once along its deterministic orbit,
    recording both the capped baseline length b_i = min(first terminal
    step, 20D) and the immediate-cycle-restart length c_i = first terminal
    step, or first-repeat abort length a_i when the orbit revisits a
    nonterminal point (such an orbit is trapped in a DP/O-free cycle, so
    its baseline capped length is exactly 20D).
  * Per cell: T_cap=sum b_i, T_cyc=sum c_i, N=launches, C=cycle aborts,
    p_c=C/N, mu_c=(sum a_i)/C, Lbar=T_cap/N.
    Exact integer identity: T_cap - T_cyc = C*(20D) - sum(a_i).
    Exact threshold: observed >= 20 percent iff 5*(T_cap-T_cyc) >= T_cap;
    predicted >= 20 percent iff 5*(C*20D - sum(a_i)) >= T_cap.
  * DP collisions add weighted-union-find constraints k_j - k_j' = u' - u
    (mod r). Every recovered log is checked by [k]P = Q_j and against the
    planted secret.

The final stdout line is a single compact JSON object. Per-cell details and
the full certificate table are written to results.json.
"""
import hashlib
import json
import math
import random
import sys
import time

BASE_SEED = 20261231
N_TRIALS = 30
M = 16
DS = [32, 128]
N_STEPSETS = 8
TRAIL_LIMIT = 200000
CAP_FACTOR = 20

CURVES = [
    {"name": "E1", "p": 10007, "a": 1, "b": 28, "r": 9851, "P": (2, 5425)},
    {"name": "E2", "p": 20011, "a": 1, "b": 36, "r": 19927, "P": (1, 5325)},
    {"name": "E3", "p": 40009, "a": 1, "b": 12, "r": 39901, "P": (1, 3317)},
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
    """First 8 bytes (big-endian) of SHA-256 of comma-joined ASCII parts."""
    blob = ",".join(str(x) for x in parts).encode("ascii")
    return int.from_bytes(hashlib.sha256(blob).digest()[:8], "big")


def make_inv_table(p):
    """Modular inverses for all nonzero elements of F_p, O(p)."""
    inv = [0] * p
    if p > 1:
        inv[1] = 1
    for i in range(2, p):
        inv[i] = (p - (p // i) * inv[p % i] % p) % p
    return inv


class CurveOps:
    """Affine elliptic-curve operations over F_p with a precomputed inverse table."""

    def __init__(self, p, a):
        self.p = p
        self.a = a
        self.inv = make_inv_table(p)

    def add(self, P, Q):
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        inv = self.inv
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * inv[(2 * y1) % p] % p
        else:
            lam = (y2 - y1) * inv[(x2 - x1) % p] % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, n, P):
        R = None
        Q = P
        add = self.add
        while n > 0:
            if n & 1:
                R = add(R, Q)
            Q = add(Q, Q)
            n >>= 1
        return R


def count_points(p, a, b):
    """Exact #E(F_p) via Legendre symbol counting over all x."""
    squares = bytearray(p)
    for y in range(p):
        squares[(y * y) % p] = 1
    n = 1
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        if v == 0:
            n += 1
        elif squares[v]:
            n += 2
    return n


def certify_curves():
    certs = []
    for c in CURVES:
        p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
        assert is_prime(p), "p not prime"
        assert is_prime(r), "r not prime"
        assert (4 * a ** 3 + 27 * b * b) % p != 0, "singular curve"
        x, y = P
        assert (y * y - (x ** 3 + a * x + b)) % p == 0, "P not on curve"
        N = count_points(p, a, b)
        assert N == r, ("group order mismatch", p, N, r)
        ops = CurveOps(p, a)
        assert ops.mul(r, P) is None, "rP != O"
        certs.append({
            "curve": c["name"], "p": p, "a": a, "b": b, "r": r,
            "P": list(P), "p_prime": True, "r_prime": True,
            "nonsingular": True, "P_on_curve": True,
            "hasse_count": N, "hasse_count_equals_r": True,
            "rP_is_O": True,
        })
    return certs


class WeightedDSU:
    """Union-find with potentials: pot[x] = k_x - k_parent[x] (mod r)."""

    def __init__(self, n, mod):
        self.parent = list(range(n))
        self.size = [1] * n
        self.pot = [0] * n
        self.mod = mod

    def find(self, x):
        parent = self.parent
        pot = self.pot
        mod = self.mod
        root = x
        acc = 0
        while parent[root] != root:
            acc = (acc + pot[root]) % mod
            root = parent[root]
        # Path compression with accumulated potential.
        cur = x
        rem = acc
        while parent[cur] != cur:
            nxt = parent[cur]
            edge = pot[cur]
            parent[cur] = root
            pot[cur] = rem
            rem = (rem - edge) % mod
            cur = nxt
        return root, acc

    def add_difference(self, x, y, d):
        """Record k_x - k_y = d (mod r). Returns (merged, consistent)."""
        rx, px = self.find(x)
        ry, py = self.find(y)
        if rx == ry:
            return False, ((px - py - d) % self.mod == 0)
        if self.size[rx] < self.size[ry]:
            rx, ry = ry, rx
            px, py = py, px
            d = (-d) % self.mod
        self.parent[ry] = rx
        self.pot[ry] = (px - py - d) % self.mod
        self.size[rx] += self.size[ry]
        return True, True


def run_trial(ops, curve, steps_c, steps_pts, D, secrets, trail_seed):
    """One seeded trial: paired cap-baseline vs cycle-escape simulation."""
    p, a, r, P = curve["p"], curve["a"], curve["r"], curve["P"]
    add = ops.add
    mul = ops.mul
    cap = CAP_FACTOR * D
    rng = random.Random(trail_seed)
    Q = [None] + [mul(k, P) for k in secrets]
    dsu = WeightedDSU(M + 1, r)
    table = {}

    acc = {
        "T_cap": 0, "T_cyc": 0, "launches": 0, "cycle_aborts": 0,
        "cycle_len_sum": 0, "cap_hits": 0, "post_cap_terminal": 0,
        "dp_starts": 0, "o_starts": 0, "dp_hits": 0, "o_hits": 0,
        "collisions": 0, "useful_edges": 0, "redundant_edges": 0,
        "same_label_collisions": 0, "same_label_diff_u": 0,
        "peak_table": 0, "max_abort_len": 0,
    }

    def anchor_root():
        return dsu.find(0)[0]

    def unsolved_labels():
        r0 = anchor_root()
        return [j for j in range(1, M + 1) if dsu.find(j)[0] != r0]

    def handle_dp(R, u, j):
        if R in table:
            acc["collisions"] += 1
            u2, j2 = table[R]
            d = (u2 - u) % r
            if j == j2:
                acc["same_label_collisions"] += 1
                if d != 0:
                    acc["same_label_diff_u"] += 1
            else:
                merged, consistent = dsu.add_difference(j, j2, d)
                if not consistent:
                    raise AssertionError("inconsistent difference relation")
                if merged:
                    acc["useful_edges"] += 1
                else:
                    acc["redundant_edges"] += 1
        else:
            table[R] = (u, j)
            if len(table) > acc["peak_table"]:
                acc["peak_table"] = len(table)

    while True:
        pending = unsolved_labels()
        if not pending:
            break
        for j in [0] + pending:
            if not unsolved_labels():
                break
            acc["launches"] += 1
            u = rng.randrange(r)
            R = add(mul(u, P), Q[j])
            steps = 0
            b_len = None
            c_len = None
            aborted = False
            if R is None:
                acc["o_starts"] += 1
                b_len = c_len = 0
            elif R[0] % D == 0:
                acc["dp_starts"] += 1
                b_len = c_len = 0
                handle_dp(R, u, j)
            else:
                seen = {R}
                while True:
                    if steps >= cap and b_len is None:
                        b_len = cap
                        acc["cap_hits"] += 1
                    i = R[0] % CAP_FACTOR
                    R = add(R, steps_pts[i])
                    u = (u + steps_c[i]) % r
                    steps += 1
                    if R is None:
                        acc["o_hits"] += 1
                        if b_len is None:
                            b_len = steps
                        elif steps > cap:
                            acc["post_cap_terminal"] += 1
                        c_len = steps
                        break
                    if R[0] % D == 0:
                        acc["dp_hits"] += 1
                        if b_len is None:
                            b_len = steps
                        elif steps > cap:
                            acc["post_cap_terminal"] += 1
                        c_len = steps
                        handle_dp(R, u, j)
                        break
                    if R in seen:
                        aborted = True
                        acc["cycle_aborts"] += 1
                        acc["cycle_len_sum"] += steps
                        if steps > acc["max_abort_len"]:
                            acc["max_abort_len"] = steps
                        c_len = steps
                        if b_len is None:
                            b_len = cap
                            acc["cap_hits"] += 1
                        break
                    seen.add(R)
            if b_len is None:
                b_len = cap
                acc["cap_hits"] += 1
            if c_len is None:
                c_len = steps
            acc["T_cap"] += b_len
            acc["T_cyc"] += c_len
        if acc["launches"] > TRAIL_LIMIT:
            raise RuntimeError("trail limit exceeded")

    # Recovery under the cycle-escape protocol: solve the difference graph.
    r0, p0 = dsu.find(0)
    recovered_ok = acc["same_label_diff_u"] == 0
    recovered = []
    for j in range(1, M + 1):
        rj, pj = dsu.find(j)
        if rj != r0:
            recovered_ok = False
            break
        k = (pj - p0) % r
        recovered.append(k)
        if mul(k, P) != Q[j]:
            recovered_ok = False
            break
    if recovered_ok and recovered != [k % r for k in secrets]:
        recovered_ok = False
    acc["recovered_ok"] = recovered_ok
    acc["recovered"] = M if recovered_ok else 0
    return acc


def aggregate(stats, D):
    """Per-cell aggregation from raw accumulated integers."""
    T_cap = sum(x["T_cap"] for x in stats)
    T_cyc = sum(x["T_cyc"] for x in stats)
    N = sum(x["launches"] for x in stats)
    C = sum(x["cycle_aborts"] for x in stats)
    abort_sum = sum(x["cycle_len_sum"] for x in stats)
    saving = T_cap - T_cyc
    predicted_saving = C * (CAP_FACTOR * D) - abort_sum
    identity_exact = (saving == predicted_saving)
    obs_ge20 = 5 * saving >= T_cap
    pred_ge20 = 5 * predicted_saving >= T_cap
    Lbar = T_cap / N
    p_c = C / N
    mu_c = abort_sum / C if C else 0.0
    lhs = saving / T_cap if T_cap else 0.0
    pred_red = (C * CAP_FACTOR * D - abort_sum) / T_cap if T_cap else 0.0
    rhs = p_c * (CAP_FACTOR * D - mu_c) / Lbar if N else 0.0
    fp_pred_ge20 = (p_c * (CAP_FACTOR * D - mu_c) >= 0.20 * Lbar)
    return {
        "T_cap": T_cap, "T_cyc": T_cyc, "N_launch": N,
        "cycle_aborts": C, "cycle_len_sum": abort_sum,
        "p_c": p_c, "mu_c": mu_c, "Lbar": Lbar,
        "T_reduction": saving / T_cap if T_cap else 0.0,
        "predicted_T_reduction": pred_red,
        "identity_lhs": lhs, "identity_rhs": rhs,
        "identity_residual": lhs - rhs,
        "identity_exact": identity_exact,
        "threshold_observed_ge20": obs_ge20,
        "threshold_predicted_ge20": pred_ge20,
        "threshold_fp_ge20": fp_pred_ge20,
        "threshold_match": obs_ge20 == pred_ge20,
        "recovered_targets": sum(x["recovered"] for x in stats),
        "total_targets": sum(x["M_targets"] for x in stats),
        "post_cap_terminal": sum(x["post_cap_terminal"] for x in stats),
        "cap_hits": sum(x["cap_hits"] for x in stats),
        "dp_starts": sum(x["dp_starts"] for x in stats),
        "o_starts": sum(x["o_starts"] for x in stats),
        "dp_hits": sum(x["dp_hits"] for x in stats),
        "o_hits": sum(x["o_hits"] for x in stats),
        "collisions": sum(x["collisions"] for x in stats),
        "useful_edges": sum(x["useful_edges"] for x in stats),
        "redundant_edges": sum(x["redundant_edges"] for x in stats),
        "same_label_collisions": sum(x["same_label_collisions"] for x in stats),
        "same_label_diff_u": sum(x["same_label_diff_u"] for x in stats),
        "max_abort_len": max((x["max_abort_len"] for x in stats), default=0),
        "mean_peak_table": sum(x["peak_table"] for x in stats) / len(stats),
    }


def main():
    t0 = time.time()
    certs = certify_curves()
    ops_by_curve = {c["name"]: CurveOps(c["p"], c["a"]) for c in CURVES}
    cells = {}
    pooled = {}
    totals = {
        "trials": 0, "launches": 0, "aborts": 0, "abort_len_sum": 0,
        "T_cap": 0, "T_cyc": 0, "recovered": 0, "targets": 0,
        "identity_mismatch": 0, "threshold_mismatch": 0,
        "post_cap_terminal": 0, "recovery_failures": 0,
    }
    max_residual = 0.0

    for ci, c in enumerate(CURVES):
        ops = ops_by_curve[c["name"]]
        p, a, r, P = c["p"], c["a"], c["r"], c["P"]
        for s in range(N_STEPSETS):
            step_rng = random.Random(seed_of(BASE_SEED, "stepset-next", s, ci, p, r))
            steps_c = step_rng.sample(range(1, r), 20)
            steps_pts = [ops.mul(x, P) for x in steps_c]
            for D in DS:
                trial_stats = []
                for t in range(N_TRIALS):
                    sec_rng = random.Random(seed_of(BASE_SEED, "secrets", ci, M, t))
                    secrets = [sec_rng.randrange(1, r) for _ in range(M)]
                    trail_seed = seed_of(BASE_SEED, "trails", ci, M, D, t)
                    st = run_trial(ops, c, steps_c, steps_pts, D, secrets, trail_seed)
                    if not st["recovered_ok"]:
                        totals["recovery_failures"] += 1
                        raise AssertionError(
                            "recovery failure in cell S%d D%d trial %d" % (s, D, t))
                    st["M_targets"] = M
                    trial_stats.append(st)
                    totals["trials"] += 1
                    totals["targets"] += M
                    totals["recovered"] += st["recovered"]
                    totals["launches"] += st["launches"]
                    totals["aborts"] += st["cycle_aborts"]
                    totals["abort_len_sum"] += st["cycle_len_sum"]
                    totals["T_cap"] += st["T_cap"]
                    totals["T_cyc"] += st["T_cyc"]
                    totals["post_cap_terminal"] += st["post_cap_terminal"]
                key = "%s_S%d_D%d" % (c["name"], s, D)
                row = aggregate(trial_stats, D)
                row.update({
                    "curve": c["name"], "p": p, "r": r, "stepset": s, "D": D,
                    "M": M, "n_trials": N_TRIALS,
                })
                cells[key] = row
                if not row["identity_exact"]:
                    totals["identity_mismatch"] += 1
                if not row["threshold_match"]:
                    totals["threshold_mismatch"] += 1
                max_residual = max(max_residual, abs(row["identity_residual"]))

    # Pooled (curve, D) rows, computed directly from the same per-cell integers.
    for c in CURVES:
        for D in DS:
            keys = ["%s_S%d_D%d" % (c["name"], s, D) for s in range(N_STEPSETS)]
            stats = []
            for k in keys:
                cell = cells[k]
                stats.append({
                    "T_cap": cell["T_cap"], "T_cyc": cell["T_cyc"],
                    "launches": cell["N_launch"],
                    "cycle_aborts": cell["cycle_aborts"],
                    "cycle_len_sum": cell["cycle_len_sum"],
                    "recovered": cell["recovered_targets"],
                    "M_targets": cell["total_targets"],
                    "post_cap_terminal": cell["post_cap_terminal"],
                    "cap_hits": cell["cap_hits"],
                    "dp_starts": cell["dp_starts"],
                    "o_starts": cell["o_starts"],
                    "dp_hits": cell["dp_hits"],
                    "o_hits": cell["o_hits"],
                    "collisions": cell["collisions"],
                    "useful_edges": cell["useful_edges"],
                    "redundant_edges": cell["redundant_edges"],
                    "same_label_collisions": cell["same_label_collisions"],
                    "same_label_diff_u": cell["same_label_diff_u"],
                    "max_abort_len": cell["max_abort_len"],
                    "peak_table": cell["mean_peak_table"] * cell["n_trials"],
                })
            row = aggregate(stats, D)
            row.update({
                "curve": c["name"], "p": c["p"], "r": c["r"], "D": D,
                "n_stepsets": N_STEPSETS,
                "cells_ge20": sum(1 for k in keys
                                  if cells[k]["threshold_observed_ge20"]),
            })
            pooled["%s_D%d" % (c["name"], D)] = row

    cells_ge20 = sum(1 for v in cells.values() if v["threshold_observed_ge20"])
    cells_lt20 = len(cells) - cells_ge20
    identity_all = totals["identity_mismatch"] == 0
    threshold_all = totals["threshold_mismatch"] == 0
    recovery_all = (totals["recovered"] == totals["targets"]
                    == 48 * N_TRIALS * M and totals["recovery_failures"] == 0)
    postcap_all_zero = totals["post_cap_terminal"] == 0
    out = {
        "ok": True,
        "task": "T-10638",
        "cells": len(cells),
        "trials": totals["trials"],
        "total_launches": totals["launches"],
        "total_cycle_aborts": totals["aborts"],
        "total_cycle_len_sum": totals["abort_len_sum"],
        "total_T_cap": totals["T_cap"],
        "total_T_cyc": totals["T_cyc"],
        "total_post_cap_terminal": totals["post_cap_terminal"],
        "post_cap_terminal_zero": postcap_all_zero,
        "recovered_targets": totals["recovered"],
        "total_targets": totals["targets"],
        "recovery_100pct": recovery_all,
        "identity_mismatches": totals["identity_mismatch"],
        "identity_exact_all_cells": identity_all,
        "max_abs_identity_residual": max_residual,
        "threshold_mismatches": totals["threshold_mismatch"],
        "threshold_classification_zero_mismatch": threshold_all,
        "cells_reduction_ge20": cells_ge20,
        "cells_reduction_lt20": cells_lt20,
        "hypothesis_supported": bool(identity_all and threshold_all and recovery_all
                                     and postcap_all_zero),
        "elapsed_s": round(time.time() - t0, 2),
    }
    with open("results.json", "w") as f:
        json.dump({"certificates": certs, "cells": cells,
                   "pooled": pooled, "final": out}, f, indent=1, sort_keys=True)
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
