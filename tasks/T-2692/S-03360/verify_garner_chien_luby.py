#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Garner CRT, Chien search over F_257, & LT fountain peeling."""
import json
import time

t0 = time.perf_counter()

# 1. Garner's Algorithm (3-modulus CRT: p1=101, p2=103, p3=107) across 50 test integers
p1, p2, p3 = 101, 103, 107
P_TOT = p1 * p2 * p3
p1_inv_p2 = pow(p1, -1, p2)
p12_inv_p3 = pow((p1 * p2) % p3, -1, p3)

garner_ok = True
for idx in range(50):
    orig = (idx * 22313 + 7919) % P_TOT
    r1, r2, r3 = orig % p1, orig % p2, orig % p3
    # Step 1: combine (r1, p1) and (r2, p2)
    k1 = (p1_inv_p2 * (r2 + p2 - (r1 % p2))) % p2
    x12 = r1 + p1 * k1
    assert x12 < p1 * p2 and x12 % p1 == r1 and x12 % p2 == r2
    # Step 2: combine (x12, p1*p2) and (r3, p3)
    k2 = (p12_inv_p3 * (r3 + p3 - (x12 % p3))) % p3
    x123 = x12 + (p1 * p2) * k2
    if x123 != orig:
        garner_ok = False

# 2. Chien Search over F_257 (primitive root alpha = 3) for degree-4 error locator with roots 3^5, 3^17, 3^42, 3^99
Q_CS = 257
ALPHA = 3
root_exps = {5, 17, 42, 99}
# Build Lambda(X) = prod (X - alpha^e)
poly = [1]
for e in sorted(root_exps):
    r = pow(ALPHA, e, Q_CS)
    nxt = [0] * (len(poly) + 1)
    for i, c in enumerate(poly):
        nxt[i] = (nxt[i] - c * r) % Q_CS
        nxt[i + 1] = (nxt[i + 1] + c) % Q_CS
    poly = nxt

# Run 256 Chien clock ticks
regs = list(poly)
mults = [pow(ALPHA, j, Q_CS) for j in range(len(poly))]
found_exps = set()
chien_eval_ok = True
for i in range(Q_CS - 1):
    s = sum(regs) % Q_CS
    # Direct Horner comparison
    x_i = pow(ALPHA, i, Q_CS)
    direct = sum(poly[j] * pow(x_i, j, Q_CS) for j in range(len(poly))) % Q_CS
    if s != direct:
        chien_eval_ok = False
    if s == 0:
        found_exps.add(i)
    regs = [(regs[j] * mults[j]) % Q_CS for j in range(len(poly))]
chien_ok = (chien_eval_ok and found_exps == root_exps)

# 3. Luby Transform (LT) fountain-code peeling decoder recovering 8 32-bit source symbols from 8 droplets
msgs = [0x11111111 * (i + 1) ^ 0xA5A5A5A5 for i in range(8)]
# Triangular/soliton-like solvable neighbor sets
droplet_sets = [
    {0},
    {0, 1},
    {1, 2},
    {0, 2, 3},
    {3, 4},
    {2, 4, 5},
    {1, 5, 6},
    {0, 4, 6, 7},
]
droplets = []
for S in droplet_sets:
    val = 0
    for idx in S:
        val ^= msgs[idx]
    droplets.append([set(S), val])

recovered = {}
while len(recovered) < 8:
    progressed = False
    for d in droplets:
        S, val = d
        if len(S) == 1:
            u = next(iter(S))
            recovered[u] = val
            # Peel u from all droplets
            for d2 in droplets:
                if u in d2[0]:
                    d2[0].remove(u)
                    d2[1] ^= val
            progressed = True
    assert progressed
lt_ok = all(recovered[i] == msgs[i] for i in range(8))

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(garner_ok and chien_ok and lt_ok),
    "no_sub_sqrt_claim": True,
    "garner_50_3mod_ok": garner_ok,
    "chien_search_f257_ok": chien_ok,
    "lt_fountain_peel_8_ok": lt_ok,
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
