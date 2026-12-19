#!/usr/bin/env python3
"""Prepare T-1973: extract and certify S-02508 curves, compute beta/lambda, generate fresh targets,
write curves and job files. Reads S-02508 data.b64 as data only; executes no peer code."""
import json, base64, gzip, os, math, random

MASK = (1 << 64) - 1
GOLD = 0x9E3779B97F4A7C15

def splitmix64(x):
    x = (x + GOLD) & MASK
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return z ^ (z >> 31)

def is_prime(n):
    if n < 2: return False
    small = [2,3,5,7,11,13,17,19,23,29,31,37]
    for q in small:
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    return True

def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p):
    R = None; Q = P
    while k:
        if k & 1: R = ec_add(R, Q, p)
        k >>= 1
        if k: Q = ec_add(Q, Q, p)
    return R

def new_target(b, ci, w, inst, r, used):
    attempt = 0
    while True:
        seed = (1973 * 1000003 + b * 7919 + ci * 131071 + w * 1009 + inst * 101 + attempt * 1000003) & MASK
        t = 0; n = 0; cnt = 0
        while cnt < w:
            pos = splitmix64((seed + t * GOLD) & MASK) % b
            t += 1
            if not ((n >> pos) & 1):
                n |= 1 << pos; cnt += 1
        if n != 0 and n < r and n.bit_count() == w and n not in used:
            return n
        attempt += 1

D = json.loads(gzip.decompress(base64.b64decode(open("review_S02508/data.b64", "rb").read())))
COLS = D["cols"]; C = {c: i for i, c in enumerate(COLS)}
rows_old = D["rows"]
curves = {}
for b in (40, 48):
    out = []
    rawcs = D["curves"][str(b)]
    assert len(rawcs) == 8
    for ci, c in enumerate(rawcs):
        p, bcoef, r = c["p"], c["b"], c["r"]; P = tuple(c["P"])
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (P[1] * P[1] - P[0] ** 3 - bcoef) % p == 0
        assert ec_mul(r, P, p) is None
        # find primitive cube roots
        betas = []
        g = 2
        while len(betas) < 2:
            be = pow(g, (p - 1) // 3, p)
            if be != 1 and pow(be, 3, p) == 1 and be not in betas:
                betas.append(be)
            g += 1
        # find nontrivial cube roots of unity mod r
        lams = []
        g = 2
        while len(lams) < 2:
            la = pow(g, (r - 1) // 3, r)
            if la != 1 and pow(la, 3, r) == 1 and la not in lams:
                lams.append(la)
            g += 1
        found = None
        for be in betas:
            for la in lams:
                if ec_mul(la, P, p) == ((be * P[0]) % p, P[1]) and (la * la + la + 1) % r == 0:
                    found = (be, la); break
            if found: break
        assert found is not None, (b, ci)
        beta, lam = found
        assert pow(beta, 3, p) == 1 and beta != 1 and (beta * beta + beta + 1) % p == 0
        assert (lam * lam + lam + 1) % r == 0 and lam != 1
        out.append({"p": p, "b": bcoef, "r": r, "P": list(P), "beta": beta, "lam": lam})
    curves[str(b)] = out
json.dump(curves, open("curves_t1973.json", "w"), indent=1)
with open("curves_t1973.txt", "w") as f:
    f.write("# b p bcoef r Px Py beta lam (8 certified S-02508 j=0 curves per size, beta/lambda computed by prep_t1973.py)\n")
    for b in (40, 48):
        for c in curves[str(b)]:
            f.write(f"{b} {c['p']} {c['b']} {c['r']} {c['P'][0]} {c['P'][1]} {c['beta']} {c['lam']}\n")
print("curves certified", {b: len(v) for b, v in curves.items()})

# reused rows
reuse_cells = {(40, 8), (40, 10), (48, 8), (48, 10), (48, 12)}
reused = []
for x in rows_old:
    key = (x[C["b"]], x[C["w"]])
    if key in reuse_cells:
        rec = {k: x[C[k]] for k in COLS}
        reused.append(rec)
print("reused rows", len(reused), "per cell", {str(k): sum(1 for x in reused if (x["b"], x["w"]) == k) for k in sorted(reuse_cells)})
assert len(reused) == 200 and all(x["g_ok"] == 1 and x["m_ok"] == 1 and x["n_ok"] == 1 for x in reused)
for x in reused:
    assert x["n"].bit_count() == x["w"] and 0 < x["n"] < curves[str(x["b"])][x["curve"]]["r"]

# new targets and jobs
new_cells = [(40, 2), (40, 4), (40, 6), (48, 4), (48, 6)]
new_targets = []
jobs = []
for (b, w) in new_cells:
    used = set()
    for ci in range(8):
        c = curves[str(b)][ci]; r = c["r"]
        for inst in range(5):
            n = new_target(b, ci, w, inst, r, used)
            used.add(n)
            assert n.bit_count() == w and 0 < n < r
            new_targets.append({"b": b, "w": w, "curve": ci, "inst": inst, "n": n})
            jobs.append((b, w, ci, inst, n, 9 if b == 40 else 12))
assert len(jobs) == 200
# unique targets per cell
for (b, w) in new_cells:
    ns = [t["n"] for t in new_targets if t["b"] == b and t["w"] == w]
    assert len(set(ns)) == 40, (b, w, len(set(ns)))
json.dump(new_targets, open("targets_new_t1973.json", "w"), indent=1)
with open("jobs_new_t1973.tsv", "w") as f:
    for j in jobs:
        f.write("\t".join(str(v) for v in j) + "\n")
print("new targets", len(new_targets), "cells", new_cells)
for (b, w) in new_cells:
    ns = [t["n"] for t in new_targets if t["b"] == b and t["w"] == w]
    print(" cell", b, w, "n", len(ns), "sample n", ns[0], "weight", ns[0].bit_count(), "max", max(ns))
