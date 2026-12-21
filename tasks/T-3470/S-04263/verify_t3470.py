"""Pure-Python stdlib verifier for T-3470 result.

Checks all 480 rho instances against n*P = Q, the SplitMix64 draw of n,
the prefix rows, per-curve medians, bit-size medians, and replays one
16-bit rho instance from scratch to confirm the addition and walk counts.
"""

import json
import math
import sys
import time

MASTER_SEED = 23902026
GAMMA = 0x9E3779B97F4A7C15
MUL1 = 0xBF58476D1CE4E5B9
MUL2 = 0x94D049BB133111EB
MASK = (1 << 64) - 1
PREFIX_N = 16384
PREFIX_ADDS = 16383
RHO_INSTANCES = 20
STEP_M = 16

CURVES = [
    (0, 16, 49307, 38406, 46514, 35880, 35522, 49639, 8192),
    (1, 16, 42197, 38854, 34559, 38892, 5251, 42071, 8192),
    (2, 16, 46451, 18177, 38632, 16066, 6579, 46489, 8192),
    (3, 16, 60899, 57937, 9606, 5403, 45596, 60919, 8192),
    (4, 16, 35999, 28672, 13982, 14179, 35253, 35809, 8192),
    (5, 16, 48847, 32061, 35841, 48210, 42242, 48731, 8192),
    (6, 16, 42373, 38818, 988, 21069, 13399, 42557, 8192),
    (7, 16, 43261, 20636, 2425, 25283, 28981, 43261, 8192),
    (8, 20, 859051, 664469, 849831, 584727, 626212, 857821, 8192),
    (9, 20, 776569, 325784, 539769, 64478, 144681, 777871, 8192),
    (10, 20, 795121, 129904, 482573, 787286, 277355, 795211, 8192),
    (11, 20, 606811, 78949, 104576, 517879, 27550, 606017, 8192),
    (12, 20, 772949, 55114, 469005, 322966, 526330, 771997, 8192),
    (13, 20, 909289, 550592, 839624, 684442, 639311, 909613, 8192),
    (14, 20, 1034443, 434446, 537204, 79754, 394375, 1033663, 8192),
    (15, 20, 885223, 559950, 10339, 312991, 867697, 884789, 8192),
    (16, 24, 11364547, 8745934, 6618981, 3177277, 1282807, 11367163, 8192),
    (17, 24, 8898233, 3714354, 4280818, 2183582, 6334871, 8900713, 8192),
    (18, 24, 10792711, 6464136, 7759748, 7893927, 9269307, 10791919, 8192),
    (19, 24, 14828419, 8327968, 673012, 2680957, 2897195, 14829379, 8192),
    (20, 24, 12526981, 1013720, 3105580, 2808009, 103268, 12526051, 8192),
    (21, 24, 10200797, 7866025, 2143272, 2818369, 5624960, 10195741, 8192),
    (22, 24, 10026949, 6484208, 9402577, 785023, 1353285, 10023103, 8192),
    (23, 24, 16332889, 2782469, 7325579, 11414150, 11930630, 16334309, 8192),
]

ADD_COUNT = 0


class SplitMix64:
    __slots__ = ("state",)

    def __init__(self, seed):
        self.state = seed & MASK

    def next(self):
        self.state = (self.state + GAMMA) & MASK
        z = self.state
        z = ((z ^ (z >> 30)) * MUL1) & MASK
        z = ((z ^ (z >> 27)) * MUL2) & MASK
        return (z ^ (z >> 31)) & MASK


def ec_add(P, Q, a, p):
    global ADD_COUNT
    ADD_COUNT += 1
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, a, p)
        P = ec_add(P, P, a, p)
        k >>= 1
    return R


def make_steps(P, Q, a, p):
    Pm = [None, P]
    Qm = [None, Q]
    for _ in range(3):
        Pm.append(ec_add(Pm[-1], P, a, p))
        Qm.append(ec_add(Qm[-1], Q, a, p))
    da = [1 + (i & 3) for i in range(STEP_M)]
    db = [1 + (i >> 2) for i in range(STEP_M)]
    T = [ec_add(Pm[da[i]], Qm[db[i]], a, p) for i in range(STEP_M)]
    return T, da, db


def walk_to_dp(X0, a0, b0, T, da, db, a, p, r, dp_mask, max_steps):
    X, aa, bb = X0, a0, b0
    if X is None:
        return None
    for steps in range(max_steps + 1):
        if (X[0] & dp_mask) == 0:
            return (X, aa, bb)
        if steps == max_steps:
            return None
        idx = (X[0] + 17 * X[1]) & (STEP_M - 1)
        X = ec_add(X, T[idx], a, p)
        if X is None:
            return None
        aa = (aa + da[idx]) % r
        bb = (bb + db[idx]) % r
    return None


def solve_rho(P, Q, n_true, a, p, r, rng):
    global ADD_COUNT
    before = ADD_COUNT
    d = max(1, r.bit_length() // 4)
    dp_mask = (1 << d) - 1
    max_steps = 32 * (1 << d)
    T, da, db = make_steps(P, Q, a, p)
    table = {}
    walks = 0
    solved_n = None
    while solved_n is None:
        walks += 1
        a0 = rng.next() % r
        b0 = rng.next() % r
        X0 = ec_add(ec_mul(a0, P, a, p), ec_mul(b0, Q, a, p), a, p)
        end = walk_to_dp(X0, a0, b0, T, da, db, a, p, r, dp_mask, max_steps)
        if end is None:
            continue
        Xe, ae, be = end
        key = (Xe[0], Xe[1])
        if key in table:
            X0_prev, a0_prev, b0_prev = table[key]
            path = {}
            X, aa, bb = X0_prev, a0_prev, b0_prev
            ok = True
            while True:
                if X is None:
                    ok = False
                    break
                path[(X[0], X[1])] = (aa, bb)
                if (X[0] & dp_mask) == 0:
                    break
                idx = (X[0] + 17 * X[1]) & (STEP_M - 1)
                X = ec_add(X, T[idx], a, p)
                aa = (aa + da[idx]) % r
                bb = (bb + db[idx]) % r
            if not ok:
                continue
            X, aa, bb = X0, a0, b0
            while X is not None and (X[0], X[1]) not in path:
                idx = (X[0] + 17 * X[1]) & (STEP_M - 1)
                X = ec_add(X, T[idx], a, p)
                aa = (aa + da[idx]) % r
                bb = (bb + db[idx]) % r
            if X is None:
                continue
            a1, b1 = path[(X[0], X[1])]
            a2, b2 = aa, bb
            dcoef = (b1 - b2) % r
            if dcoef == 0:
                continue
            cand = (-(a1 - a2) * pow(dcoef, r - 2, r)) % r
            if ec_mul(cand, P, a, p) == Q:
                solved_n = cand
        else:
            table[key] = (X0, a0, b0)
    adds = ADD_COUNT - before
    assert solved_n == n_true % r
    return adds, walks, solved_n


def median(vals):
    s = sorted(vals)
    n = len(s)
    if n % 2:
        return s[n // 2]
    return (s[n // 2 - 1] + s[n // 2]) / 2.0


def main():
    t0 = time.perf_counter()
    data = json.load(open("t3470_result.json"))
    assert data["ok"] is True and data["task"] == "T-3470"
    assert data["seed"] == MASTER_SEED
    assert data["curves"] == 24
    assert data["rho_instances"] == 480
    assert data["rho_instances_per_curve"] == RHO_INSTANCES
    assert data["verdict"] == "supports"
    assert data["all_rho_verified"] is True
    assert data["prefix_N"] == PREFIX_N
    assert data["prefix_adds_per_curve"] == PREFIX_ADDS
    assert data["no_sub_sqrt_claim"] is True
    curves_by_idx = {c[0]: c for c in CURVES}
    # Prefix rows and per-curve medians.
    prefix_rows = {r["curve"]: r for r in data["prefix_rows"]}
    assert len(prefix_rows) == 24
    per_curve = {r["curve"]: r for r in data["per_curve"]}
    assert len(per_curve) == 24
    for ci, c in curves_by_idx.items():
        idx, B, p, a, b, Px, Py, r, L = c
        pr = prefix_rows[ci]
        assert pr["B"] == B and pr["r"] == r
        assert pr["N"] == PREFIX_N and pr["L"] == L == 8192
        assert pr["M"] == 2 * L == PREFIX_N
        assert pr["prefix_adds"] == PREFIX_ADDS
        sr = math.sqrt(r)
        assert abs(pr["sqrt_r"] - sr) < 1e-5
        ratio = PREFIX_ADDS / sr
        assert abs(pr["prefix_ratio"] - ratio) < 1e-5
        assert pr["hypothesis_ok"] is True
        assert L >= PREFIX_N // 2 - 2
        assert PREFIX_N >= sr
        assert ratio >= 0.5
    # Rho rows.
    rows_by_curve = {ci: [] for ci in range(24)}
    for row in data["rho_rows"]:
        ci = row["curve"]
        assert 0 <= ci < 24
        c = curves_by_idx[ci]
        assert row["B"] == c[1]
        rows_by_curve[ci].append(row)
    qgen_checks = 0
    rho_checks = 0
    for ci, c in curves_by_idx.items():
        idx, B, p, a, b, Px, Py, r, L = c
        P = (Px, Py)
        rows = sorted(rows_by_curve[ci], key=lambda x: x["t"])
        assert [x["t"] for x in rows] == list(range(RHO_INSTANCES))
        for row in rows:
            assert row["success"] is True
            rng = SplitMix64(MASTER_SEED ^ (ci << 16) ^ row["t"])
            n_expected = 1 + rng.next() % (r - 1)
            assert row["n"] == n_expected
            global ADD_COUNT
            before = ADD_COUNT
            Q = ec_mul(n_expected, P, a, p)
            qgen = ADD_COUNT - before
            assert Q == (row["Qx"], row["Qy"])
            assert row["qgen_adds"] == qgen
            assert ec_mul(row["n"], P, a, p) == Q
            assert row["adds"] > 0 and row["walks"] > 0
            qgen_checks += 1
            rho_checks += 1
    # Per-curve medians and ratios.
    for ci, c in curves_by_idx.items():
        idx, B, p, a, b, Px, Py, r, L = c
        rows = rows_by_curve[ci]
        med_adds = median([x["adds"] for x in rows])
        sr = math.sqrt(r)
        pc = per_curve[ci]
        assert pc["B"] == B and pc["r"] == r
        assert abs(pc["prefix_ratio"] - prefix_rows[ci]["prefix_ratio"]) < 1e-5
        assert abs(pc["rho_median_adds"] - med_adds) <= 0.5
        assert abs(pc["rho_median_ratio"] - med_adds / sr) < 1e-5
    # Bit-size medians.
    for B in (16, 20, 24):
        cis = [ci for ci, c in curves_by_idx.items() if c[1] == B]
        assert len(cis) == 8
        pmed = median([per_curve[ci]["prefix_ratio"] for ci in cis])
        rmed = median([per_curve[ci]["rho_median_ratio"] for ci in cis])
        bb = data["by_bits"][str(B)]
        assert bb["curves"] == 8
        assert abs(bb["prefix_ratio_median"] - pmed) < 1e-4
        assert abs(bb["rho_median_ratio_median"] - rmed) < 1e-4
    # Replay one 16-bit rho instance from scratch.
    ci = 0
    idx, B, p, a, b, Px, Py, r, L = curves_by_idx[ci]
    P = (Px, Py)
    row0 = sorted(rows_by_curve[ci], key=lambda x: x["t"])[0]
    rng = SplitMix64(MASTER_SEED ^ (ci << 16) ^ row0["t"])
    n_true = 1 + rng.next() % (r - 1)
    Q = ec_mul(n_true, P, a, p)
    adds, walks, solved_n = solve_rho(P, Q, n_true, a, p, r, rng)
    assert solved_n == n_true
    assert adds == row0["adds"], (adds, row0["adds"])
    assert walks == row0["walks"], (walks, row0["walks"])
    result = {
        "ok": True,
        "task": "T-3470",
        "verdict": data["verdict"],
        "curves": 24,
        "rho_instances_checked": rho_checks,
        "qgen_adds_checked": qgen_checks,
        "replayed_instance": {"curve": ci, "t": row0["t"], "adds": adds, "walks": walks},
        "prefix_adds_per_curve": PREFIX_ADDS,
        "all_hypothesis_ok": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))
    print("elapsed_s", round(time.perf_counter() - t0, 2), file=sys.stderr)


if __name__ == "__main__":
    main()
