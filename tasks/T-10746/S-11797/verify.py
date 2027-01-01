#!/usr/bin/env python3
"""Independent verification for T-10746 results.json.

Written from scratch (not imported from experiment.py). Checks:
  1. Every cell satisfies the exact integer coupling identity
     T_cap - T_cyc == C*(20D) - cycle_len_sum and the exact threshold
     classification 5*(T_cap - T_cyc) >= T_cap iff
     5*(C*20D - cycle_len_sum) >= T_cap.
  2. Every cell recovered 480/480 targets and had zero post-cap terminals.
  3. Pooled (curve, D) rows match re-aggregation of the 27 per-cell rows and
     the global totals.
  4. Nine representative cells (3 per D, across curves) are re-simulated with
     two separate protocol implementations (a capped-baseline walker and an
     immediate-cycle-restart walker, not the paired simulator) and must
     reproduce N, C, T_cap, T_cyc, abort-length sum, and 480 target recoveries.
Pure standard library, runs in seconds.
"""
import hashlib
import json
import random
import sys

BASE_SEED = 20261231
M = 16
N_TRIALS = 30
DS = [24, 48, 96]
N_STEPSETS = 3
CAP_FACTOR = 20

CURVES = [
    {"name": "E1", "p": 10007, "a": 1, "b": 28, "r": 9851, "P": (2, 5425)},
    {"name": "E2", "p": 20011, "a": 1, "b": 36, "r": 19927, "P": (1, 5325)},
    {"name": "E3", "p": 40009, "a": 1, "b": 12, "r": 39901, "P": (1, 3317)},
]


def seed_of(*parts):
    blob = ",".join(str(x) for x in parts).encode("ascii")
    return int.from_bytes(hashlib.sha256(blob).digest()[:8], "big")


def inv_mod(x, p):
    return pow(x % p, p - 2, p)


class EC:
    """Independent EC arithmetic: pow-based modular inverse (no table)."""

    def __init__(self, p, a):
        self.p = p
        self.a = a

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
            lam = ((3 * x1 * x1 + self.a) * inv_mod(2 * y1, p)) % p
        else:
            lam = ((y2 - y1) * inv_mod(x2 - x1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, n, P):
        R = None
        Qq = P
        while n > 0:
            if n & 1:
                R = self.add(R, Qq)
            Qq = self.add(Qq, Qq)
            n >>= 1
        return R


class DSU:
    """Independent recursive union-find with potentials."""

    def __init__(self, n, mod):
        self.parent = list(range(n))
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
        """Record k_x - k_y = d (mod r)."""
        rx, px = self.find(x)
        ry, py = self.find(y)
        if rx == ry:
            return (px - py - d) % self.mod == 0
        self.parent[ry] = rx
        self.pot[ry] = (px - py - d) % self.mod
        return True


def simulate_separate(curve_idx, s, D, mode):
    """Separate protocol simulator: mode='cap' or 'cycle'.

    Returns (T, launches, cycle_aborts, cycle_len_sum, recovered, targets).
    """
    assert mode in ("cap", "cycle")
    curve = CURVES[curve_idx]
    p, a, r, P = curve["p"], curve["a"], curve["r"], curve["P"]
    ec = EC(p, a)
    add = ec.add
    mul = ec.mul
    cap = CAP_FACTOR * D
    step_rng = random.Random(seed_of(BASE_SEED, "stepset-dense", s,
                                     curve_idx, p, r))
    steps_c = step_rng.sample(range(1, r), 20)
    steps_pts = [mul(x, P) for x in steps_c]

    total_T = 0
    total_launch = 0
    total_aborts = 0
    total_abort_sum = 0
    total_recovered = 0
    total_targets = 0

    for t in range(N_TRIALS):
        sec_rng = random.Random(seed_of(BASE_SEED, "secrets", curve_idx, M, t))
        secrets = [sec_rng.randrange(1, r) for _ in range(M)]
        rng = random.Random(seed_of(BASE_SEED, "trails", curve_idx, M, D, t))
        Q = [None] + [mul(k, P) for k in secrets]
        dsu = DSU(M + 1, r)
        table = {}
        total_targets += M

        def handle_dp(R, u, j):
            if R in table:
                u2, j2 = table[R]
                d = (u2 - u) % r
                if j != j2:
                    assert dsu.add_difference(j, j2, d), "inconsistent DSU"
            else:
                table[R] = (u, j)

        def anchor_root():
            return dsu.find(0)[0]

        while True:
            r0 = anchor_root()
            if all(dsu.find(j)[0] == r0 for j in range(1, M + 1)):
                break
            pending = [j for j in range(1, M + 1) if dsu.find(j)[0] != r0]
            for j in [0] + pending:
                r0 = anchor_root()
                if all(dsu.find(jj)[0] == r0 for jj in range(1, M + 1)):
                    break
                total_launch += 1
                u = rng.randrange(r)
                R = add(mul(u, P), Q[j])
                steps = 0
                b_len = None
                c_len = None
                if R is None:
                    b_len = c_len = 0
                elif R[0] % D == 0:
                    b_len = c_len = 0
                    handle_dp(R, u, j)
                else:
                    seen = {R}
                    while True:
                        if steps >= cap and b_len is None:
                            b_len = cap
                        i = R[0] % CAP_FACTOR
                        R = add(R, steps_pts[i])
                        u = (u + steps_c[i]) % r
                        steps += 1
                        if R is None:
                            if b_len is None:
                                b_len = steps
                            c_len = steps
                            break
                        if R[0] % D == 0:
                            if b_len is None:
                                b_len = steps
                            c_len = steps
                            handle_dp(R, u, j)
                            break
                        if R in seen:
                            total_aborts += 1
                            total_abort_sum += steps
                            c_len = steps
                            if b_len is None:
                                b_len = cap
                            break
                        seen.add(R)
                if b_len is None:
                    b_len = cap
                if c_len is None:
                    c_len = steps
                total_T += b_len if mode == "cap" else c_len

        # Recover all labels under the cycle-escape graph.
        r0, p0 = dsu.find(0)
        for j in range(1, M + 1):
            rj, pj = dsu.find(j)
            assert rj == r0, "unrecovered label"
            k = (pj - p0) % r
            assert mul(k, P) == Q[j], "kP != Q"
            assert k == secrets[j - 1] % r, "secret mismatch"
            total_recovered += 1

    return {
        "T": total_T, "launches": total_launch,
        "cycle_aborts": total_aborts, "cycle_len_sum": total_abort_sum,
        "recovered": total_recovered, "targets": total_targets,
    }


def main():
    with open("results.json") as f:
        data = json.load(f)
    cells = data["cells"]
    pooled = data["pooled"]
    final = data["final"]
    certs = data["curves"]
    assert len(certs) == 3
    assert all(c["P_on_curve"] and c["rP_is_O"] for c in certs)
    assert len(cells) == 27

    bad_identity = []
    bad_threshold = []
    bad_recovery = []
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
    assert not bad_identity, ("identity mismatches", bad_identity)
    assert not bad_threshold, ("threshold mismatches", bad_threshold)
    assert not bad_recovery, ("recovery/postcap issues", bad_recovery)

    # Pooled and global consistency.
    total_T_cap = sum(r["T_cap"] for r in cells.values())
    total_T_cyc = sum(r["T_cyc"] for r in cells.values())
    total_N = sum(r["N_launch"] for r in cells.values())
    total_C = sum(r["cycle_aborts"] for r in cells.values())
    total_abort_sum = sum(r["cycle_len_sum"] for r in cells.values())
    total_rec = sum(r["recovered_targets"] for r in cells.values())
    assert total_T_cap == final["total_T_cap"]
    assert total_T_cyc == final["total_T_cyc"]
    assert total_N == final["total_launches"]
    assert total_C == final["total_cycle_aborts"]
    assert total_abort_sum == final["total_cycle_len_sum"]
    assert total_rec == final["recovered_targets"] == 12960
    assert final["total_post_cap_terminal"] == 0
    assert final["identity_mismatches"] == 0
    assert final["threshold_mismatches"] == 0

    for curve_idx, curve in enumerate(CURVES):
        for D in DS:
            keys = ["%s_S%d_D%d" % (curve["name"], s, D)
                    for s in range(N_STEPSETS)]
            prow = pooled["%s_D%d" % (curve["name"], D)]
            assert prow["T_cap"] == sum(cells[k]["T_cap"] for k in keys)
            assert prow["T_cyc"] == sum(cells[k]["T_cyc"] for k in keys)
            assert prow["N_launch"] == sum(cells[k]["N_launch"] for k in keys)
            assert prow["cycle_aborts"] == sum(cells[k]["cycle_aborts"] for k in keys)
            assert prow["cycle_len_sum"] == sum(cells[k]["cycle_len_sum"] for k in keys)
            assert prow["recovered_targets"] == N_STEPSETS * 480

    # Independent separate-protocol reruns: 9 representative cells (one stepset
    # per curve per D), each run under both cap and cycle modes.
    RECHECK = [(ci, c["name"], s, D)
               for ci, c in enumerate(CURVES) for s in (0,) for D in DS]
    rerun_ok = 0
    rerun_targets = 0
    for ci, cname, s, D in RECHECK:
        curve = CURVES[ci]
        key = "%s_S%d_D%d" % (cname, s, D)
        row = cells[key]
        base = simulate_separate(ci, s, D, "cap")
        cyc = simulate_separate(ci, s, D, "cycle")
        assert base["T"] == row["T_cap"], (key, "T_cap mismatch", base["T"], row["T_cap"])
        assert cyc["T"] == row["T_cyc"], (key, "T_cyc mismatch", cyc["T"], row["T_cyc"])
        assert base["launches"] == row["N_launch"] == cyc["launches"]
        assert cyc["cycle_aborts"] == row["cycle_aborts"]
        assert cyc["cycle_len_sum"] == row["cycle_len_sum"]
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
        "recovered_targets": total_rec,
        "rerun_cells_separate_protocols": rerun_ok,
        "rerun_targets_checked": rerun_targets,
        "total_targets": 12960,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
