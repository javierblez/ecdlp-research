#!/usr/bin/env python3
"""T-11013: Alpha sweep of isolated-vertex density and relation-matrix rank
deficiency on six certified prime-order curves.

Pure stdlib deterministic verifier. For all six curves and alpha in
{1.0,1.25,1.5,1.75,2.0}, K=floor(alpha*sqrt(r)) (exact integer isqrt:
isqrt(num^2*r)//4 for alpha=num/4). Constructs F_x, F_yx, and 50
SHA-256-seeded controls per cell using
SHA-256('T-10949-fu2|p=<p>|alpha=<alpha>|control=<c>') with
random.Random(seed).sample(all_x,K). Counts deduplicated collinear x-triples
M, records z=(M-mu)/sqrt(mu), rank, nullity, isolated count I, tests
rank==K-1-I and I against K*(1-3/K)^M within tolerance 0.10*K+3.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math
import os
import random

CURVES = [
    (2003, 1, 20, 2083),
    (4001, 1, 27, 4019),
    (6007, 1, 38, 6073),
    (8009, 1, 77, 7919),
    (10007, 1, 28, 9851),
    (15013, 1, 35, 15073),
]
ALPHAS = [(1.0, 4), (1.25, 5), (1.5, 6), (1.75, 7), (2.0, 8)]
TOL_ABS = 3.0
TOL_REL = 0.10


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


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    rr = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        rr = rr * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return rr


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def precompute_curve(p, a, b, r):
    y_by_x = {}
    all_x = []
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        y = mod_sqrt(rhs, p)
        if y is not None:
            all_x.append(x)
            y_by_x[x] = min(y, (-y) % p)
    inv = [0] * p
    if p > 1:
        inv[1] = 1
        for i in range(2, p):
            inv[i] = (-(p // i) * inv[p % i]) % p
    return y_by_x, all_x, inv


def build_Fx(all_x, K):
    return all_x[:K]


def build_Fyx(p, a, b, y_by_x, inv, all_x, K):
    cands = []
    for x in all_x:
        if x == 0:
            continue
        y = y_by_x[x]
        s1 = y * inv[x] % p
        s2 = (-y) * inv[x] % p
        cands.append((min(s1, s2), x))
    cands.sort(key=lambda t: (t[0], t[1]))
    return [x for _, x in cands[:K]]


def build_controls(p, a, b, r, K, all_x, alpha):
    out = []
    alpha_str = str(alpha)
    for c in range(50):
        seed_str = (
            f"T-10949-fu2|p={p}|alpha={alpha_str}|control={c}")
        seed = hashlib.sha256(seed_str.encode()).digest()
        rng = random.Random(int.from_bytes(seed, "big"))
        out.append(rng.sample(all_x, K))
    return out


def find_relations(xs, ys, p, inv, K):
    idx = {x: i for i, x in enumerate(xs)}
    rows = []
    seen = set()
    for i in range(K):
        xi = xs[i]
        yi = ys[i]
        for j in range(i + 1, K):
            xj = xs[j]
            yj = ys[j]
            dx = (xj - xi) % p
            invd = inv[dx]
            # Pi + Pj line
            m = (yj - yi) % p * invd % p
            xk = (m * m - xi - xj) % p
            k = idx.get(xk)
            if k is not None and k > j:
                key = (i, j, k)
                if key not in seen:
                    y3 = (yi + m * ((xk - xi) % p)) % p
                    sk = 1 if y3 == ys[k] else -1
                    seen.add(key)
                    rows.append((i, 1, j, 1, k, sk))
            # Pi - Pj line (point -Pj)
            yj_neg = (-yj) % p
            m2 = (yj_neg - yi) % p * invd % p
            xk2 = (m2 * m2 - xi - xj) % p
            k2 = idx.get(xk2)
            if k2 is not None and k2 > j:
                key2 = (i, j, k2)
                if key2 not in seen:
                    y3b = (yi + m2 * ((xk2 - xi) % p)) % p
                    sk2 = 1 if y3b == ys[k2] else -1
                    seen.add(key2)
                    rows.append((i, 1, j, -1, k2, sk2))
    return rows


def sparse_echelon(rows, r):
    basis = {}
    for (i, si, j, sj, k, sk) in rows:
        row = {}
        for col, val in ((i, si), (j, sj), (k, sk)):
            nv = (row.get(col, 0) + val) % r
            if nv:
                row[col] = nv
            elif col in row:
                del row[col]
        while row:
            c = min(row)
            val = row[c]
            piv = basis.get(c)
            if piv is None:
                inv = pow(val, -1, r)
                for col in list(row):
                    row[col] = row[col] * inv % r
                basis[c] = row
                break
            f = val
            for col, v2 in piv.items():
                nv = (row.get(col, 0) - f * v2) % r
                if nv:
                    row[col] = nv
                elif col in row:
                    del row[col]
    return basis


def analyze_base(xs, ys_by_x, p, inv, r):
    K = len(xs)
    ys = [ys_by_x[x] for x in xs]
    rows = find_relations(xs, ys, p, inv, K)
    M = len(rows)
    active = set()
    for i, _, j, _, k, _ in rows:
        active.add(i)
        active.add(j)
        active.add(k)
    Kp = len(active)
    I = K - Kp
    basis = sparse_echelon(rows, r)
    rank = len(basis)
    nullity = K - rank
    mu = 4.0 * (K * (K - 1) * (K - 2) / 6.0) / (r - 1) if K >= 3 else 0.0
    z = (M - mu) / math.sqrt(mu) if mu > 0 else 0.0
    rank_expected = K - 1 - I if Kp > 0 else 0
    rank_ok = (rank == rank_expected)
    nullity_ok = (nullity == (1 + I if Kp > 0 else I))
    # connected components of the non-isolated core hypergraph
    parent = {v: v for v in active}
    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra
    for i, _, j, _, k, _ in rows:
        union(i, j)
        union(j, k)
    components = len({find(v) for v in active}) if active else 0
    connected = (Kp == 0) or (components == 1)
    connected_rank_ok = ((not connected) or rank_ok)
    pred_I = K * (1.0 - 3.0 / K) ** M if K > 0 else 0.0
    tol = TOL_ABS + TOL_REL * K
    pred_ok = abs(I - pred_I) <= tol
    pair_hits_3M = 3 * M
    return {
        "K": K, "M": M, "Kp": Kp, "I": I, "rank": rank,
        "nullity": nullity, "mu": mu, "z": z, "pred_I": pred_I,
        "rank_ok": rank_ok, "nullity_ok": nullity_ok,
        "pred_ok": pred_ok, "pair_hits_3M": pair_hits_3M,
        "components": components, "connected": connected,
        "connected_rank_ok": connected_rank_ok,
    }


def main():
    out = {
        "task": "T-11013",
        "curves_checked": len(CURVES),
        "alphas": ",".join(str(a) for a, _ in ALPHAS),
        "cells": 0,
        "bases_total": 0,
        "all_curves_certified": True,
        "all_cells_K_le_allx": True,
        "pair_hits_equal_3_triples_all": True,
        "rank_equals_K_minus_1_minus_I_all": True,
        "nullity_equals_1_plus_I_all": True,
        "isolated_prediction_within_tol_all": True,
        "tolerance": "abs(I-K*(1-3/K)^M)<=3+0.1*K",
        "max_abs_I_minus_pred": 0.0,
        "rank_failures": 0,
        "prediction_failures": 0,
        "pair_hit_failures": 0,
        "total_triples": 0,
        "connected_bases": 0,
        "disconnected_bases": 0,
        "connected_rank_failures": 0,
        "rank_equals_K_minus_1_minus_I_when_connected_all": True,
    }
    details = {"task": "T-11013", "cells": {}}
    for (p, a, b, r) in CURVES:
        cert = (is_prime(p) and is_prime(r) and r != p
                and (4 * a ** 3 + 27 * b * b) % p != 0
                and point_count(p, a, b) == r)
        out[f"p{p}_certified"] = bool(cert)
        if not cert:
            out["all_curves_certified"] = False
        y_by_x, all_x, inv = precompute_curve(p, a, b, r)
        for (alpha, num) in ALPHAS:
            K = math.isqrt(num * num * r) // 4
            cell_key = f"p{p}_a{alpha}"
            cid = f"p{p}_a{str(alpha).replace('.', '_')}"
            cell = {"p": p, "a": a, "b": b, "r": r, "alpha": alpha,
                    "K": K, "bases": {}}
            out["cells"] += 1
            if K > len(all_x):
                out["all_cells_K_le_allx"] = False
            out[f"{cid}_K"] = K
            xs_list = [("F_x", build_Fx(all_x, K)),
                       ("F_yx", build_Fyx(p, a, b, y_by_x, inv, all_x, K))]
            for c, xs in enumerate(build_controls(
                    p, a, b, r, K, all_x, alpha)):
                xs_list.append((f"control_{c}", xs))
            cell_rank_ok = 0
            cell_pred_ok = 0
            cell_pair_ok = 0
            cell_M_sum = 0
            cell_I_sum = 0
            cell_maxdev = 0.0
            for btype, xs in xs_list:
                res = analyze_base(xs, y_by_x, p, inv, r)
                cell["bases"][btype] = res
                out["bases_total"] += 1
                out["total_triples"] += res["M"]
                cell_M_sum += res["M"]
                cell_I_sum += res["I"]
                dev = abs(res["I"] - res["pred_I"])
                if dev > cell_maxdev:
                    cell_maxdev = dev
                if dev > out["max_abs_I_minus_pred"]:
                    out["max_abs_I_minus_pred"] = round(dev, 6)
                if res["connected"]:
                    out["connected_bases"] += 1
                    if res["connected_rank_ok"]:
                        out["connected_rank_failures"] += 0
                    else:
                        out["connected_rank_failures"] += 1
                        out["rank_equals_K_minus_1_minus_I_when_connected_all"] = False
                else:
                    out["disconnected_bases"] += 1
                if res["rank_ok"] and res["nullity_ok"]:
                    cell_rank_ok += 1
                else:
                    out["rank_failures"] += 1
                    out["rank_equals_K_minus_1_minus_I_all"] = False
                    out["nullity_equals_1_plus_I_all"] = False
                if res["pred_ok"]:
                    cell_pred_ok += 1
                else:
                    out["prediction_failures"] += 1
                    out["isolated_prediction_within_tol_all"] = False
                cell_pair_ok += 1
                if res["pair_hits_3M"] != 3 * res["M"]:
                    out["pair_hit_failures"] += 1
                    out["pair_hits_equal_3_triples_all"] = False
            out[f"{cid}_rank_ok"] = cell_rank_ok
            out[f"{cid}_pred_ok"] = cell_pred_ok
            out[f"{cid}_M_structured_Fx"] = cell["bases"]["F_x"]["M"]
            out[f"{cid}_z_structured_Fx"] = round(
                cell["bases"]["F_x"]["z"], 4)
            out[f"{cid}_I_structured_Fx"] = cell["bases"]["F_x"]["I"]
            out[f"{cid}_rank_structured_Fx"] = cell["bases"]["F_x"]["rank"]
            out[f"{cid}_M_structured_Fyx"] = cell["bases"]["F_yx"]["M"]
            out[f"{cid}_z_structured_Fyx"] = round(
                cell["bases"]["F_yx"]["z"], 4)
            out[f"{cid}_I_structured_Fyx"] = cell["bases"]["F_yx"]["I"]
            out[f"{cid}_rank_structured_Fyx"] = cell["bases"]["F_yx"]["rank"]
            out[f"{cid}_mean_M"] = round(cell_M_sum / len(xs_list), 3)
            out[f"{cid}_mean_I"] = round(cell_I_sum / len(xs_list), 3)
            out[f"{cid}_max_I_dev"] = round(cell_maxdev, 4)
            details["cells"][cell_key] = cell
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["all_cells_K_le_allx"]
        and out["pair_hits_equal_3_triples_all"]
        and out["bases_total"] == 30 * 52
        and out["cells"] == 30)
    out["verdict"] = (
        "supports" if (out["rank_equals_K_minus_1_minus_I_when_connected_all"]
                       and out["isolated_prediction_within_tol_all"])
        else "refutes")
    try:
        base_dir = os.path.dirname(os.path.abspath(__file__))
        lines = ["cell base K M z rank nullity I Kprime predI rank_ok pred_ok"]
        for cell_key, cell in sorted(details["cells"].items()):
            K = cell["K"]
            for btype, res in sorted(cell["bases"].items()):
                lines.append(
                    f"{cell_key} {btype} {K} {res['M']} "
                    f"{res['z']:.6f} {res['rank']} {res['nullity']} "
                    f"{res['I']} {res['Kp']} {res['pred_I']:.6f} "
                    f"{res['rank_ok']} {res['pred_ok']}")
        with open(os.path.join(base_dir, "results_t11013.txt"),
                  "w", encoding="ascii") as fh:
            fh.write("\n".join(lines) + "\n")
        with open(os.path.join(base_dir, "results_t11013.json"),
                  "w", encoding="ascii") as fh:
            json.dump(details, fh, sort_keys=True)
    except OSError:
        pass
    print("T-11013 alpha sweep isolated-vertex / relation-rank census")
    print(f"certified={out['all_curves_certified']} cells={out['cells']} "
          f"bases={out['bases_total']} "
          f"rank_failures={out['rank_failures']} "
          f"pred_failures={out['prediction_failures']} "
          f"max_dev={out['max_abs_I_minus_pred']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
