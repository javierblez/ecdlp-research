#!/usr/bin/env python3
"""Independent verification for T-10638 results.json.

Checks:
  1. All 48 cells satisfy the exact integer coupling identity
     T_cap - T_cyc == C*(20D) - cycle_len_sum and the exact threshold
     classification 5*(T_cap - T_cyc) >= T_cap iff 5*(C*20D - abort_sum) >= T_cap.
  2. Every cell recovered 480/480 targets and had zero post-cap terminals.
  3. Pooled (curve, D) rows match re-aggregation of the 48 per-cell rows and
     global totals.
  4. Six representative cells are re-simulated with two separate protocol
     implementations (a capped-baseline walker and an immediate-cycle-restart
     walker, not the paired simulator) and must reproduce N, C, T_cap, T_cyc,
     abort-length sum, and 2880 target recoveries.
"""
import hashlib
import json
import random
import sys

BASE_SEED = 20261231
M = 16
N_TRIALS = 30
DS = [32, 128]
CURVES = [
    {"name": "E1", "p": 10007, "a": 1, "b": 28, "r": 9851, "P": (2, 5425)},
    {"name": "E2", "p": 20011, "a": 1, "b": 36, "r": 19927, "P": (1, 5325)},
    {"name": "E3", "p": 40009, "a": 1, "b": 12, "r": 39901, "P": (1, 3317)},
]
# Cells re-simulated independently: step sets S0 and S4 for each curve and D.
RECHECK = [(ci, c["name"], s, D)
           for ci, c in enumerate(CURVES) for s in (0, 4) for D in DS]


def seed_of(*parts):
    blob = ",".join(str(x) for x in parts).encode("ascii")
    return int.from_bytes(hashlib.sha256(blob).digest()[:8], "big")


def inv_table(p):
    inv = [0] * p
    inv[1] = 1
    for i in range(2, p):
        inv[i] = (p - (p // i) * inv[p % i] % p) % p
    return inv


class EC:
    def __init__(self, p, a):
        self.p = p
        self.a = a
        self.inv = inv_table(p)

    def add(self, P, Q):
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * self.inv[(2 * y1) % p] % p
        else:
            lam = (y2 - y1) * self.inv[(x2 - x1) % p] % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, n, P):
        R = None
        Q = P
        while n > 0:
            if n & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            n >>= 1
        return R


class DSU:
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

    def add_difference(self, x, y, d):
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


def setup_cell(curve, s, D):
    ec = EC(curve["p"], curve["a"])
    p, r = curve["p"], curve["r"]
    step_rng = random.Random(seed_of(BASE_SEED, "stepset-next", s,
                                     CURVES.index(curve), p, r))
    steps_c = step_rng.sample(range(1, r), 20)
    steps_pts = [ec.mul(x, curve["P"]) for x in steps_c]
    return ec, steps_c, steps_pts


def simulate_separate(curve, s, D, mode):
    """Separate protocol simulator: mode='cap' or mode='cycle'.

    Returns (T, launches, cycle_aborts, cycle_len_sum, post_cap_terminal,
             recovered, targets).
    """
    assert mode in ("cap", "cycle")
    ec, steps_c, steps_pts = setup_cell(curve, s, D)
    p, a, r, P = curve["p"], curve["a"], curve["r"], curve["P"]
    add = ec.add
    mul = ec.mul
    cap = 20 * D
    total_T = 0
    total_launch = 0
    total_aborts = 0
    total_abort_sum = 0
    installed_post_cap = 0
    total_recovered = 0
    total_targets = 0
    for t in range(N_TRIALS):
        sec_rng = random.Random(seed_of(BASE_SEED, "secrets", CURVES.index(curve), M, t))
        secrets = [sec_rng.randrange(1, r) for _ in range(M)]
        rng = random.Random(seed_of(BASE_SEED, "trails", CURVES.index(curve), M, D, t))
        Q = [None] + [mul(k, P) for k in secrets]
        dsu = DSU(M + 1, r)
        table = {}
        total_targets += M

        def handle_dp(R, u, j):
            nonlocal installed_post_cap
            if R in table:
                u2, j2 = table[R]
                d = (u2 - u) % r
                if j != j2:
                    merged, ok = dsu.add_difference(j, j2, d)
                    if not ok:
                        raise AssertionError("inconsistent DSU")
            else:
                table[R] = (u, j)

        while True:
            r0 = dsu.find(0)[0]
            pending = [j for j in range(1, M + 1) if dsu.find(j)[0] != r0]
            if not pending:
                break
            for j in [0] + pending:
                r0 = dsu.find(0)[0]
                if all(dsu.find(jj)[0] == r0 for jj in range(1, M + 1)):
                    break
                total_launch += 1
                u = rng.randrange(r)
                R = add(mul(u, P), Q[j])
                steps = 0
                if R is None:
                    length = 0
                elif R[0] % D == 0:
                    length = 0
                    handle_dp(R, u, j)
                else:
                    seen = {R}
                    while True:
                        i = R[0] % 20
                        R = add(R, steps_pts[i])
                        u = (u + steps_c[i]) % r
                        steps += 1
                        if R is None or R[0] % D == 0:
                            if R is not None:
                                handle_dp(R, u, j)
                            length = steps
                            if mode == "cycle" and steps > cap:
                                installed_post_cap += 1
                            break
                        if mode == "cap":
                            if steps >= cap:
                                length = cap
                                break
                        else:
                            if R in seen:
                                total_aborts += 1
                                total_abort_sum += steps
                                length = steps
                                break
                            seen.add(R)
                total_T += length
        # Recover all labels.
        r0, p0 = dsu.find(0)
        for j in range(1, M + 1):
            rj, pj = dsu.find(j)
            if rj != r0:
                raise AssertionError("unrecovered label")
            k = (pj - p0) % r
            if mul(k, P) != Q[j]:
                raise AssertionError("kP != Q")
            if k != secrets[j - 1] % r:
                raise AssertionError("secret mismatch")
            total_recovered += 1
    return {
        "T": total_T, "launches": total_launch,
        "cycle_aborts": total_aborts, "cycle_len_sum": total_abort_sum,
        "post_cap_terminal": installed_post_cap,
        "recovered": total_recovered, "targets": total_targets,
    }


def main():
    with open("results.json") as f:
        data = json.load(f)
    cells = data["cells"]
    pooled = data["pooled"]
    certs = data["certificates"]
    assert len(certs) == 3
    assert all(c["p_prime"] and c["r_prime"] and c["nonsingular"]
               and c["P_on_curve"] and c["hasse_count_equals_r"]
               and c["rP_is_O"] for c in certs)
    assert len(cells) == 48

    bad_identity = []
    bad_threshold = []
    bad_recovery = []
    max_abs_res = 0.0
    for key, row in sorted(cells.items()):
        D = row["D"]
        saving = row["T_cap"] - row["T_cyc"]
        pred_saving = row["cycle_aborts"] * (20 * D) - row["cycle_len_sum"]
        if saving != pred_saving:
            bad_identity.append(key)
        obs = 5 * saving >= row["T_cap"]
        pred = 5 * pred_saving >= row["T_cap"]
        if obs != pred:
            bad_threshold.append(key)
        if row["recovered_targets"] != 480 or row["total_targets"] != 480:
            bad_recovery.append(key)
        if row["post_cap_terminal"] != 0:
            bad_recovery.append(key)
        res = abs(saving / row["T_cap"]
                  - row["p_c"] * (20 * D - row["mu_c"]) / row["Lbar"])
        max_abs_res = max(max_abs_res, res)
    assert not bad_identity, ("identity mismatches", bad_identity)
    assert not bad_threshold, ("threshold mismatches", bad_threshold)
    assert not bad_recovery, ("recovery/postcap issues", bad_recovery)

    # Pooled and global consistency.
    total_T_cap = sum(r["T_cap"] for r in cells.values())
    total_T_cyc = sum(r["T_cyc"] for r in cells.values())
    total_N = sum(r["N_launch"] for r in cells.values())
    total_C = sum(r["cycle_aborts"] for r in cells.values())
    total_abort_sum = sum(r["cycle_len_sum"] for r in cells.values())
    assert total_T_cap == data["final"]["total_T_cap"]
    assert total_T_cyc == data["final"]["total_T_cyc"]
    assert total_N == data["final"]["total_launches"]
    assert total_C == data["final"]["total_cycle_aborts"]
    assert total_abort_sum == data["final"]["total_cycle_len_sum"]
    for curve in CURVES:
        for D in DS:
            keys = ["%s_S%d_D%d" % (curve["name"], s, D) for s in range(8)]
            prow = pooled["%s_D%d" % (curve["name"], D)]
            assert prow["T_cap"] == sum(cells[k]["T_cap"] for k in keys)
            assert prow["T_cyc"] == sum(cells[k]["T_cyc"] for k in keys)
            assert prow["N_launch"] == sum(cells[k]["N_launch"] for k in keys)
            assert prow["cycle_aborts"] == sum(cells[k]["cycle_aborts"] for k in keys)
            assert prow["cycle_len_sum"] == sum(cells[k]["cycle_len_sum"] for k in keys)
            assert prow["recovered_targets"] == 8 * 480
            assert prow["identity_exact"]

    # Independent separate-protocol reruns on 12 representative cells.
    rerun_ok = 0
    rerun_targets = 0
    for ci, cname, s, D in RECHECK:
        curve = CURVES[ci]
        key = "%s_S%d_D%d" % (cname, s, D)
        row = cells[key]
        base = simulate_separate(curve, s, D, "cap")
        cyc = simulate_separate(curve, s, D, "cycle")
        assert base["T"] == row["T_cap"], (key, "T_cap mismatch", base["T"], row["T_cap"])
        assert cyc["T"] == row["T_cyc"], (key, "T_cyc mismatch", cyc["T"], row["T_cyc"])
        assert base["launches"] == row["N_launch"] == cyc["launches"]
        assert cyc["cycle_aborts"] == row["cycle_aborts"]
        assert cyc["cycle_len_sum"] == row["cycle_len_sum"]
        assert base["post_cap_terminal"] == 0 and cyc["post_cap_terminal"] == 0
        assert base["recovered"] == base["targets"] == 480
        assert cyc["recovered"] == cyc["targets"] == 480
        rerun_ok += 1
        rerun_targets += cyc["recovered"]

    out = {
        "ok": True,
        "cells_checked": len(cells),
        "identity_mismatches": 0,
        "threshold_mismatches": 0,
        "pooled_consistency": True,
        "global_totals_consistent": True,
        "max_abs_identity_residual": max_abs_res,
        "rerun_cells_separate_protocols": rerun_ok,
        "rerun_targets_checked": rerun_targets,
        "recovered_targets": sum(r["recovered_targets"] for r in cells.values()),
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
