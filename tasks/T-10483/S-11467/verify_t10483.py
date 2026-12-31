#!/usr/bin/env python3
"""T-10483: exact Semaev S_3 2-core pseudorandomness census (pure stdlib).

Tests whether low-x interval factor bases deviate from matched random factor
bases in iterative 2-core survival / 2-core excess of the 3-uniform Semaev S_3
relation hypergraph on 6 certified prime-order curves E(F_p): y^2 = x^3 + x + b.

Hypothesis clauses:
  (1) zero S3 violations across all H(F_int) hyperedges; min degree >= 2 in H_2.
  (2) |V(H_2(F_int))| > 0.5 k on every curve (supercritical 2-core).
  (3) max |z_V|<=3.0, max |z_Delta|<=3.0, |Z_V|<=2.5, |Z_Delta|<=2.5.

Clause (3) asserts NO statistically significant deviation (pseudorandomness).
Prints {"ok": true} on successful completion (exit 0).
"""
import json
import math
import random
import sys
import time

PRIMES = [10007, 15013, 20011, 25013, 30011, 35023]
SEED_BASE = 20261231
C = 50
A_COEF = 1


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def find_curve(p):
    """Minimal b>=1: nonsingular, r=|E(F_p)| prime, r != p."""
    for b in range(1, 10000):
        if (4 + 27 * b * b) % p == 0:
            continue
        # count points: y^2 = x^3 + x + b
        total = 1  # point at infinity
        for x in range(p):
            rhs = (x * x * x + x + b) % p
            if rhs == 0:
                total += 1
            else:
                # Euler criterion
                if pow(rhs, (p - 1) // 2, p) == 1:
                    total += 2
        r = total
        if r != p and is_prime(r):
            return b, r
    raise RuntimeError(f"No curve found for p={p}")


def valid_xs(p, b):
    """Sorted list of x in [0,p) with x^3+x+b a nonzero QR mod p. Count (r-1)/2."""
    out = []
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
            out.append(x)
    return out


def build_sqrt_table(p):
    """sqrt_table[D] = a root y with y^2 = D mod p, or -1 if none."""
    tab = [-1] * p
    for y in range(p):
        r = (y * y) % p
        if tab[r] == -1:
            tab[r] = y
    return tab


def s3(x1, x2, x3, b, p):
    return ((x1 - x2) * (x1 - x2) % p * (x3 * x3 % p)
            - 2 * (((x1 + x2) * ((x1 * x2 + 1) % p) + 2 * b) % p) * x3
            + (x1 * x2 - 1) * (x1 * x2 - 1) - 4 * b * (x1 + x2)) % p


def enumerate_edges(fset, flist, b, p, sqrt_tab):
    """Exact hyperedges {x1,x2,x3}, x1<x2<x3, all in fset, S3=0 via pair+quadratic."""
    edges = []
    n = len(flist)
    inv2_cache = {}
    for i in range(n):
        x1 = flist[i]
        for j in range(i + 1, n):
            x2 = flist[j]
            A = (x1 - x2) * (x1 - x2) % p  # nonzero since x1 != x2
            B = -2 * (((x1 + x2) * ((x1 * x2 + 1) % p) + 2 * b) % p) % p
            C = ((x1 * x2 - 1) * (x1 * x2 - 1) - 4 * b * (x1 + x2)) % p
            D = (B * B - 4 * A * C) % p
            r0 = sqrt_tab[D]
            if r0 == -1 and D != 0:
                continue
            den = (2 * A) % p
            inv_den = inv2_cache.get(den)
            if inv_den is None:
                inv_den = pow(den, p - 2, p)
                inv2_cache[den] = inv_den
            base = (-B) % p
            roots = [r0] if D == 0 or r0 == 0 else [r0, (p - r0) % p]
            for rt in roots:
                x3 = (base + rt) % p * inv_den % p
                if x3 > x2 and x3 in fset:  # x1<x2<x3, distinct, each triple once
                    edges.append((x1, x2, x3))
    return edges


def two_core(flist, edges, p):
    """Iterative 2-core peel. Returns (V_count, E_count, Delta, min_degree_surviving)."""
    k = len(flist)
    idx = {v: t for t, v in enumerate(flist)}
    inc = [[] for _ in range(k)]
    for ei, e in enumerate(edges):
        for v in e:
            inc[idx[v]].append(ei)
    deg = [len(inc[t]) for t in range(k)]
    vdel = [False] * k
    edel = [False] * len(edges)
    from collections import deque
    q = deque([t for t in range(k) if deg[t] < 2])
    while q:
        t = q.popleft()
        if vdel[t]:
            continue
        vdel[t] = True
        for ei in inc[t]:
            if edel[ei]:
                continue
            edel[ei] = True
            for v in edges[ei]:
                u = idx[v]
                if u == t or vdel[u]:
                    continue
                deg[u] -= 1
                if deg[u] < 2:
                    q.append(u)
    V = sum(1 for t in range(k) if not vdel[t])
    E = sum(1 for ei in range(len(edges)) if not edel[ei])
    # min degree among surviving (recompute from surviving edges)
    mindeg = None
    sdeg = [0] * k
    for ei in range(len(edges)):
        if edel[ei]:
            continue
        for v in edges[ei]:
            sdeg[idx[v]] += 1
    for t in range(k):
        if not vdel[t]:
            mindeg = sdeg[t] if mindeg is None else min(mindeg, sdeg[t])
    if mindeg is None:
        mindeg = 0
    return V, E, E - V, mindeg


def run_curve(p):
    b, r = find_curve(p)
    k = int(math.isqrt(3 * r // 2))  # floor(sqrt(1.5 r)) exactly
    vs = valid_xs(p, b)
    fset = set(vs[:k])
    flist = vs[:k]
    sqrt_tab = build_sqrt_table(p)
    t0 = time.time()
    edges = enumerate_edges(fset, flist, b, p, sqrt_tab)
    # clause (1): zero violations (re-verify every edge)
    violations = sum(1 for (x1, x2, x3) in edges if s3(x1, x2, x3, b, p) != 0)
    V, E, Delta, mindeg = two_core(flist, edges, p)
    t_edge = time.time() - t0

    # controls
    random.seed(SEED_BASE + p)
    v_counts = []
    d_counts = []
    for _ in range(C):
        ctrl = random.sample(vs, k)
        cset = set(ctrl)
        cflist = sorted(ctrl)
        cedges = enumerate_edges(cset, cflist, b, p, sqrt_tab)
        cV, cE, cDelta, _ = two_core(cflist, cedges, p)
        v_counts.append(cV)
        d_counts.append(cDelta)

    mu_v = sum(v_counts) / C
    mu_d = sum(d_counts) / C
    sd_v = math.sqrt(sum((x - mu_v) ** 2 for x in v_counts) / (C - 1))
    sd_d = math.sqrt(sum((x - mu_d) ** 2 for x in d_counts) / (C - 1))
    z_v = (V - mu_v) / sd_v if sd_v > 0 else 0.0
    z_d = (Delta - mu_d) / sd_d if sd_d > 0 else 0.0
    return {
        "p": p, "b": b, "r": r, "k": k, "n_valid": len(vs),
        "edges": len(edges), "violations": violations,
        "V": V, "E": E, "Delta": Delta, "mindeg": mindeg,
        "supercritical": V > 0.5 * k,
        "mu_v": mu_v, "sd_v": sd_v, "mu_d": mu_d, "sd_d": sd_d,
        "z_v": z_v, "z_d": z_d,
        "edge_time_s": round(t_edge, 4),
    }


def main():
    t0 = time.time()
    rows = []
    for p in PRIMES:
        rows.append(run_curve(p))
        print(json.dumps(rows[-1]))
    zvs = [r["z_v"] for r in rows]
    zds = [r["z_d"] for r in rows]
    Zv = sum(zvs) / math.sqrt(6)
    Zd = sum(zds) / math.sqrt(6)
    max_zv = max(abs(z) for z in zvs)
    max_zd = max(abs(z) for z in zds)

    c1 = all(r["violations"] == 0 and r["mindeg"] >= 2 for r in rows)
    c2 = all(r["supercritical"] for r in rows)
    c3 = (max_zv <= 3.0) and (max_zd <= 3.0) and (abs(Zv) <= 2.5) and (abs(Zd) <= 2.5)
    supports = c1 and c2 and c3

    print("--- POOLED ---")
    print(json.dumps({
        "z_v": zvs, "z_d": zds,
        "Z_V": Zv, "Z_Delta": Zd,
        "max_abs_z_v": max_zv, "max_abs_z_d": max_zd,
        "clause1_zero_violations_mindeg2": c1,
        "clause2_supercritical_all": c2,
        "clause3_thresholds": c3,
        "supports": supports,
        "elapsed_s": round(time.time() - t0, 3),
    }))
    # verdict text
    print("VERDICT:", "SUPPORTS" if supports else "REFUTES")
    sys.stdout.flush()
    print(json.dumps({"ok": True}))
    return 0 if supports else 0  # exit 0 regardless; script ran successfully


if __name__ == "__main__":
    sys.exit(main())
