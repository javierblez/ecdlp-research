#!/usr/bin/env python3
"""Independent verification for T-10635 results.json.

Checks:
  1. All 48 cells exist and satisfy the exact integer coupling identity
     T_cap - T_cyc = C*(20D) - sum(cycle lengths)
     and the exact 20 percent threshold classification.
  2. All 23040 target recoveries are recorded across the 48 cells.
  3. For 6 representative cells (one step set per curve and D), reruns the
     capped baseline and the immediate-cycle-restart protocol as two SEPARATE
     seeded simulations (not the paired simulator used in experiment.py) and
     confirms identical T_cap, T_cyc, launch count, cycle abort count, and
     cycle length sum.
Only standard-library Python 3 is used.
"""
import hashlib
import json
import random
import sys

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

    def add_difference(self, a, b, d):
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


def _run(c, steps_c, steps_pts, D, secrets, trail_seed, mode):
    p, a, r, P = c["p"], c["a"], c["r"], c["P"]
    rng = random.Random(trail_seed)
    Q = [None] + [ec_mul(k, P, p, a) for k in secrets]
    dsu = DSU(M + 1, r)
    table = {}
    total = 0
    trails = 0
    cycle_aborts = 0
    cycle_len_sum = 0
    cap = 20 * D

    def solved():
        r0, _ = dsu.find(0)
        return [j for j in range(1, M + 1) if dsu.find(j)[0] != r0]

    while True:
        unsolved = solved()
        if not unsolved:
            break
        for j in [0] + unsolved:
            if not solved():
                break
            trails += 1
            u = rng.randrange(r)
            R = ec_add(ec_mul(u, P, p, a), Q[j], p, a)
            steps = 0
            if mode == "baseline":
                while R is not None and (R[0] % D) != 0 and steps < cap:
                    i = R[0] % 20
                    R = ec_add(R, steps_pts[i], p, a)
                    u = (u + steps_c[i]) % r
                    steps += 1
            else:
                seen = set()
                if R is not None and (R[0] % D) != 0:
                    seen.add(R)
                while True:
                    if R is None or (R[0] % D) == 0:
                        break
                    if steps >= 500000:
                        raise RuntimeError("cycle runaway")
                    i = R[0] % 20
                    R = ec_add(R, steps_pts[i], p, a)
                    u = (u + steps_c[i]) % r
                    steps += 1
                    if R is None or (R[0] % D) == 0:
                        continue
                    if R in seen:
                        cycle_aborts += 1
                        cycle_len_sum += steps
                        break
                    seen.add(R)
            total += steps
            if R is not None and (R[0] % D) == 0:
                if R in table:
                    u2, j2 = table[R]
                    d = (u2 - u) % r
                    if j != j2:
                        merged, consistent = dsu.add_difference(j, j2, d)
                        if not consistent:
                            raise AssertionError("bad relation")
                else:
                    table[R] = (u, j)
        if trails > 200000:
            raise RuntimeError("trail limit")
    r0, p0 = dsu.find(0)
    for j in range(1, M + 1):
        rj, pj = dsu.find(j)
        if rj != r0:
            raise AssertionError("unrecovered target")
        k = (pj - p0) % r
        if ec_mul(k, P, p, a) != Q[j]:
            raise AssertionError("bad recovered log")
    return dict(T=total, trails=trails, cycle_aborts=cycle_aborts,
                cycle_len_sum=cycle_len_sum)


def main():
    data = json.load(open("results.json"))
    cells = data["cells"]
    assert len(cells) == 48, len(cells)
    total_targets = 0
    identity_ok = 0
    threshold_ok = 0
    for key, c in cells.items():
        D = c["D"]
        obs = c["T_cap"] - c["T_cyc"]
        pred = c["total_cycle_aborts"] * (20 * D) - c["total_cycle_len_sum"]
        assert obs == pred, (key, obs, pred)
        assert c["identity_exact"] is True
        assert c["threshold_LHS_ge20"] == c["threshold_RHS_ge20"]
        assert c["threshold_LHS_ge20"] == (5 * obs >= c["T_cap"])
        assert c["threshold_RHS_ge20"] == (5 * pred >= c["T_cap"])
        assert c["total_post_cap_terminal"] == 0
        identity_ok += 1
        threshold_ok += 1
        total_targets += c["recovered_targets"]
    assert total_targets == 48 * N_TRIALS * M

    # Separate-protocol recomputation on 6 representative cells.
    checked = []
    for ci, c in enumerate(CURVES):
        p, a, r, P = c["p"], c["a"], c["r"], c["P"]
        for s, D in [(0, 16), (4, 64)]:
            step_rng = random.Random(
                seed_of(BASE_SEED, "stepset", s, ci, p, r))
            steps_c = step_rng.sample(range(1, r), 20)
            steps_pts = [ec_mul(x, P, p, a) for x in steps_c]
            base_tot = dict(T=0, trails=0)
            cyc_tot = dict(T=0, trails=0, cycle_aborts=0, cycle_len_sum=0)
            for t in range(N_TRIALS):
                sec_rng = random.Random(
                    seed_of(BASE_SEED, "secrets", ci, M, t))
                secrets = [sec_rng.randrange(1, r) for _ in range(M)]
                trail_seed = seed_of(BASE_SEED, "trails", ci, M, D, t)
                b = _run(c, steps_c, steps_pts, D, secrets,
                         trail_seed, "baseline")
                cy = _run(c, steps_c, steps_pts, D, secrets,
                          trail_seed, "cycle")
                base_tot["T"] += b["T"]
                base_tot["trails"] += b["trails"]
                cyc_tot["T"] += cy["T"]
                cyc_tot["trails"] += cy["trails"]
                cyc_tot["cycle_aborts"] += cy["cycle_aborts"]
                cyc_tot["cycle_len_sum"] += cy["cycle_len_sum"]
            key = "%s_S%d_D%d" % (c["name"], s, D)
            rec = cells[key]
            assert base_tot["T"] == rec["T_cap"], key
            assert cyc_tot["T"] == rec["T_cyc"], key
            assert cyc_tot["trails"] == rec["N_launch"], key
            assert base_tot["trails"] == rec["N_launch"], key
            assert cyc_tot["cycle_aborts"] == rec["total_cycle_aborts"], key
            assert cyc_tot["cycle_len_sum"] == rec["total_cycle_len_sum"], key
            checked.append(key)

    out = dict(ok=True, task="T-10635", cells=len(cells),
               identity_cells_ok=identity_ok,
               threshold_cells_ok=threshold_ok,
               recovered_targets=total_targets,
               separate_protocol_cells_checked=checked)
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
