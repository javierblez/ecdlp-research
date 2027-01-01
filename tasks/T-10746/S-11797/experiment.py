#!/usr/bin/env python3
"""T-10746: Map D-dependence of fruitless-cycle incidence and the 20 percent
threshold on E1-E3 at D in {24, 48, 96}.

Fresh independent implementation (pure standard library) of the paired
cap-versus-cycle-escape benchmark on the certified prime-order curve suite
E1-E3, following the protocol of T-10638 extended to D in {24, 48, 96} with
three new deterministic 'stepset-dense' step sets per curve.

Protocol:
  * E1/F_10007: y^2=x^3+x+28, r=9851, P=(2,5425)
    E2/F_20011: y^2=x^3+x+36, r=19927, P=(1,5325)
    E3/F_40009: y^3=x^3+x+12, r=39901, P=(1,3317)
  * 3 step sets per curve: 20 distinct scalars from
    random.Random(seed_of(20261231,'stepset-dense',s,ci,p,r)).sample(range(1,r),20),
    s = 0..2, where seed_of is the 8-byte big-endian prefix of SHA-256 of the
    comma-joined ASCII parts.
  * Deterministic 20-adding walk h(x,y) = x mod 20; anchor label 0 (Q_0 = O);
    M = 16 target labels per trial; shared DP predicate x(R) == 0 (mod D).
  * Secrets for trial t: random.Random(seed_of(20261231,'secrets',ci,16,t))
    .randrange(1,r), sixteen values. Trail stream seed:
    seed_of(20261231,'trails',ci,16,D,t). Thirty trials t=0..29 per cell.
  * Each launched trail is simulated once along its deterministic orbit,
    recording both the capped baseline length b_i = min(first terminal
    step (O or DP), 20D) and the immediate-cycle-restart length c_i = first
    terminal step, or first-repeat abort length a_i when the orbit revisits a
    nonterminal point (such an orbit is trapped in a DP/O-free cycle, so its
    baseline capped length is exactly 20D).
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
DS = [24, 48, 96]
N_STEPSETS = 3
CAP_FACTOR = 20
TRAIL_LIMIT = 400000

CURVES = [
    {"name": "E1", "p": 10007, "a": 1, "b": 28, "r": 9851, "P": (2, 5425)},
    {"name": "E2", "p": 20011, "a": 1, "b": 36, "r": 19927, "P": (1, 5325)},
    {"name": "E3", "p": 40009, "a": 1, "b": 12, "r": 39901, "P": (1, 3317)},
]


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
        x, y = P
        ops = CurveOps(p, a)
        certs.append({
            "curve": c["name"], "p": p, "a": a, "b": b, "r": r,
            "P": list(P),
            "p_prime": True,
            "r_prime": True,
            "nonsingular": (4 * a ** 3 + 27 * b * b) % p != 0,
            "P_on_curve": (y * y - (x ** 3 + a * x + b)) % p == 0,
            "hasse_count": count_points(p, a, b),
            "rP_is_O": ops.mul(r, P) is None,
        })
    for c in certs:
        assert c["nonsingular"], "singular curve"
        assert c["P_on_curve"], "P not on curve"
        assert c["hasse_count"] == c["r"], ("group order mismatch", c["curve"])
        assert c["rP_is_O"], "rP != O"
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
    recovered = []
    for j in range(1, M + 1):
        rj, pj = dsu.find(j)
        if rj != r0:
            raise AssertionError("unrecovered label")
        k = (pj - p0) % r
        if mul(k, P) != Q[j]:
            raise AssertionError("kP != Q")
        if k != secrets[j - 1] % r:
            raise AssertionError("secret mismatch")
        recovered.append(k)
    return acc, recovered


def main():
    t0 = time.time()
    certs = certify_curves()
    cells = {}
    total = {
        "T_cap": 0, "T_cyc": 0, "launches": 0, "cycle_aborts": 0,
        "cycle_len_sum": 0, "cap_hits": 0, "post_cap_terminal": 0,
        "recovered": 0, "targets": 0,
    }
    identity_mismatches = 0
    threshold_mismatches = 0
    recovered_targets = 0
    total_targets = 0

    for ci, curve in enumerate(CURVES):
        p, r = curve["p"], curve["r"]
        for s in range(N_STEPSETS):
            step_rng = random.Random(seed_of(BASE_SEED, "stepset-dense", s, ci, p, r))
            steps_c = step_rng.sample(range(1, r), 20)
            ops = CurveOps(curve["p"], curve["a"])
            steps_pts = [ops.mul(x, curve["P"]) for x in steps_c]
            for D in DS:
                cell_T_cap = 0
                cell_T_cyc = 0
                cell_launches = 0
                cell_cycle_aborts = 0
                cell_cycle_len_sum = 0
                cell_cap_hits = 0
                cell_post_cap = 0
                cell_recovered = 0
                cell_targets = 0
                for t in range(N_TRIALS):
                    sec_rng = random.Random(seed_of(BASE_SEED, "secrets", ci, M, t))
                    secrets = [sec_rng.randrange(1, r) for _ in range(M)]
                    trail_seed = seed_of(BASE_SEED, "trails", ci, M, D, t)
                    acc, recovered = run_trial(
                        ops, curve, steps_c, steps_pts, D, secrets, trail_seed)
                    cell_T_cap += acc["T_cap"]
                    cell_T_cyc += acc["T_cyc"]
                    cell_launches += acc["launches"]
                    cell_cycle_aborts += acc["cycle_aborts"]
                    cell_cycle_len_sum += acc["cycle_len_sum"]
                    cell_cap_hits += acc["cap_hits"]
                    cell_post_cap += acc["post_cap_terminal"]
                    cell_recovered += len(recovered)
                    cell_targets += M
                saving = cell_T_cap - cell_T_cyc
                pred_saving = cell_cycle_aborts * (20 * D) - cell_cycle_len_sum
                identity_ok = (saving == pred_saving)
                obs_ge20 = (5 * saving >= cell_T_cap)
                pred_ge20 = (5 * pred_saving >= cell_T_cap)
                threshold_ok = (obs_ge20 == pred_ge20)
                p_c = (cell_cycle_aborts / cell_launches) if cell_launches else 0.0
                mu_c = (cell_cycle_len_sum / cell_cycle_aborts) if cell_cycle_aborts else 0.0
                Lbar = (cell_T_cap / cell_launches) if cell_launches else 0.0
                obs_red = (saving / cell_T_cap) if cell_T_cap else 0.0
                pred_red = (pred_saving / cell_T_cap) if cell_T_cap else 0.0
                key = "%s_S%d_D%d" % (curve["name"], s, D)
                cells[key] = {
                    "D": D, "curve": curve["name"], "stepset": s,
                    "n_trials": N_TRIALS, "M": M,
                    "N_launch": cell_launches, "T_cap": cell_T_cap,
                    "T_cyc": cell_T_cyc, "cycle_aborts": cell_cycle_aborts,
                    "cycle_len_sum": cell_cycle_len_sum,
                    "cap_hits": cell_cap_hits, "post_cap_terminal": cell_post_cap,
                    "p_c": p_c, "mu_c": mu_c, "Lbar": Lbar,
                    "saving": saving, "pred_saving": pred_saving,
                    "observed_T_reduction": obs_red,
                    "predicted_T_reduction": pred_red,
                    "observed_ge20": obs_ge20,
                    "predicted_ge20": pred_ge20,
                    "identity_exact": identity_ok,
                    "threshold_match": threshold_ok,
                    "threshold_observed_ge20": obs_ge20,
                    "threshold_predicted_ge20": pred_ge20,
                    "recovered_targets": cell_recovered,
                    "total_targets": cell_targets,
                }
                total["T_cap"] += cell_T_cap
                total["T_cyc"] += cell_T_cyc
                total["launches"] += cell_launches
                total["cycle_aborts"] += cell_cycle_aborts
                total["cycle_len_sum"] += cell_cycle_len_sum
                total["cap_hits"] += cell_cap_hits
                total["post_cap_terminal"] += cell_post_cap
                total["recovered"] += cell_recovered
                total["targets"] += cell_targets
                recovered_targets += cell_recovered
                total_targets += cell_targets
                if not identity_ok:
                    identity_mismatches += 1
                if not threshold_ok:
                    threshold_mismatches += 1

    cells_ge20 = sum(1 for row in cells.values() if row["observed_ge20"])
    cells_lt20 = len(cells) - cells_ge20
    final = {
        "task": "T-10746",
        "curves": certs,
        "cells": cells,
        "final": {
            "cells": len(cells),
            "cells_reduction_ge20": cells_ge20,
            "cells_reduction_lt20": cells_lt20,
            "elapsed_s": round(time.time() - t0, 4),
            "identity_exact_all_cells": identity_mismatches == 0,
            "identity_mismatches": identity_mismatches,
            "threshold_classification_zero_mismatch": threshold_mismatches == 0,
            "threshold_mismatches": threshold_mismatches,
            "recovery_100pct": recovered_targets == total_targets,
            "post_cap_terminal_zero": total["post_cap_terminal"] == 0,
            "recovered_targets": recovered_targets,
            "total_targets": total_targets,
            "total_launches": total["launches"],
            "total_cycle_aborts": total["cycle_aborts"],
            "total_cycle_len_sum": total["cycle_len_sum"],
            "total_T_cap": total["T_cap"],
            "total_T_cyc": total["T_cyc"],
            "total_post_cap_terminal": total["post_cap_terminal"],
            "ok": (identity_mismatches == 0 and threshold_mismatches == 0
                   and recovered_targets == total_targets
                   and total["post_cap_terminal"] == 0),
        },
        "pooled": {},
    }
    # Pooled (curve, D) rows.
    for curve in CURVES:
        for D in DS:
            keys = ["%s_S%d_D%d" % (curve["name"], s, D) for s in range(N_STEPSETS)]
            prow = {
                "D": D, "curve": curve["name"], "n_stepsets": N_STEPSETS,
                "N_launch": sum(cells[k]["N_launch"] for k in keys),
                "T_cap": sum(cells[k]["T_cap"] for k in keys),
                "T_cyc": sum(cells[k]["T_cyc"] for k in keys),
                "cycle_aborts": sum(cells[k]["cycle_aborts"] for k in keys),
                "cycle_len_sum": sum(cells[k]["cycle_len_sum"] for k in keys),
                "cap_hits": sum(cells[k]["cap_hits"] for k in keys),
                "post_cap_terminal": sum(cells[k]["post_cap_terminal"] for k in keys),
                "cells_ge20": sum(1 for k in keys if cells[k]["observed_ge20"]),
                "recovered_targets": sum(cells[k]["recovered_targets"] for k in keys),
                "total_targets": sum(cells[k]["total_targets"] for k in keys),
                "identity_exact": all(cells[k]["identity_exact"] for k in keys),
                "threshold_match": all(cells[k]["threshold_match"] for k in keys),
            }
            prow["p_c"] = prow["cycle_aborts"] / prow["N_launch"] if prow["N_launch"] else 0.0
            prow["mu_c"] = (prow["cycle_len_sum"] / prow["cycle_aborts"]
                            if prow["cycle_aborts"] else 0.0)
            prow["Lbar"] = prow["T_cap"] / prow["N_launch"] if prow["N_launch"] else 0.0
            saving = prow["T_cap"] - prow["T_cyc"]
            pred_saving = prow["cycle_aborts"] * (20 * D) - prow["cycle_len_sum"]
            prow["observed_T_reduction"] = saving / prow["T_cap"] if prow["T_cap"] else 0.0
            prow["predicted_T_reduction"] = pred_saving / prow["T_cap"] if prow["T_cap"] else 0.0
            final_obs = 5 * saving >= prow["T_cap"]
            final_pred = 5 * pred_saving >= prow["T_cap"]
            prow["threshold_observed_ge20"] = final_obs
            prow["threshold_predicted_ge20"] = final_pred
            prow["threshold_match"] = (final_obs == final_pred)
            prow["identity_exact"] = (saving == pred_saving)
            final["pooled"]["%s_D%d" % (curve["name"], D)] = prow

    with open("results.json", "w") as f:
        json.dump(final, f, indent=1)

    out = dict(final["final"])
    out["cells_reduction_ge20"] = cells_ge20
    out["cells_reduction_lt20"] = cells_lt20
    out["identity_exact_all_cells"] = identity_mismatches == 0
    out["threshold_classification_zero_mismatch"] = threshold_mismatches == 0
    print(json.dumps(out))


if __name__ == "__main__":
    main()
