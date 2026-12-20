#!/usr/bin/env python3
"""Producer for T-2323 rows: p=211, k=6, A=13356. Fresh stdlib code.
Writes rows_t2323.json with one compact row per extra close3 pair:
[a, b, dg, lift_flag_mod_211sq, orbit_size, orbit_intersection]."""
import json, math
from collections import Counter
p, A = 211, 13356
G0 = [58, 71, 180, 187, 28, 154]  # exact order A in F_211[x]/(x^6+x+1)
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] = (r[i + j] + x * y) % p
    for k in range(len(r) - 1, 5, -1):
        c = r[k] % p
        if c:
            r[k - 5] = (r[k - 5] - c) % p
            r[k - 6] = (r[k - 6] - c) % p
    r = r[:6]
    while len(r) > 1 and r[-1] == 0: r.pop()
    return r
powers, cur = [], [1]
for _ in range(A):
    powers.append(tuple((cur + [0] * 6)[:6])); cur = pmul(cur, G0)
dlog = {v: i for i, v in enumerate(powers)}
pairs = []
for a in range(A):
    ga = powers[a]
    need = tuple(((-1 - ga[0]) % p,) + tuple((-t) % p for t in ga[1:]))
    if need in dlog: pairs.append((a, dlog[need]))
univ = [(A // 3, 2 * A // 3), (2 * A // 3, A // 3)]
extra = [q for q in pairs if q not in univ]
units = [u for u in range(A) if math.gcd(u, A) == 1]
extra_set, pair_set = set(extra), set(pairs)
seen, orbit_of = set(), {}
for q in extra:
    if q in seen: continue
    orb = set((u * q[0] % A, u * q[1] % A) for u in units)
    inter = orb & extra_set
    for t in inter: orbit_of[t] = (len(orb), len(inter))
    seen |= inter
# Hensel lift mod 211^2
def rmul(a, b, m):
    r = [0] * 11
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] += x * y
    for k in range(10, 5, -1):
        c = r[k] % m
        if c:
            r[k - 5] = (r[k - 5] - c) % m
            r[k - 6] = (r[k - 6] - c) % m
    return [t % m for t in r[:6]]
def rpow(a, e, m):
    r, base = [1] + [0] * 5, a[:]
    while e:
        if e & 1: r = rmul(r, base, m)
        base = rmul(base, base, m); e >>= 1
    return r
m = p * p
G, invA = G0[:], pow(A, -1, m)
for _ in range(8):
    GA = rpow(G, A, m)
    if GA == [1] + [0] * 5: break
    diff = [(GA[0] - 1) % m] + GA[1:]
    corr = [c * invA % m for c in rmul(G, diff, m)]
    G = [(G[i] - corr[i]) % m for i in range(6)]
rows = []
for a, b in extra:
    dg = sum(1 for u in units if (u * a % A, u * b % A) in pair_set)
    va, vb = rpow(G, a, m), rpow(G, b, m)
    flag = int(all((va[i] + vb[i] + (1 if i == 0 else 0)) % m == 0 for i in range(6)))
    rows.append([a, b, dg, flag, orbit_of[(a, b)][0], orbit_of[(a, b)][1]])
out = {"task": "T-2323", "p": p, "A": A, "modulus": "x^6+x+1", "g": G0,
       "hensel_g_mod_211sq": G, "columns": ["a", "b", "dg", "flag", "orbit_size", "orbit_inter"],
       "rows": rows}
json.dump(out, open("rows_t2323.json", "w"))
print(json.dumps({"c3": len(pairs), "extra": len(extra),
                  "flagged": sum(r[3] for r in rows),
                  "dg_hist": dict(Counter(r[2] for r in rows))}, sort_keys=True))
