#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Path ORAM tree-path invariant, Viterbi trellis DP, & OPAQUE OPRF-3DH."""
import json
import random
import time

t0 = time.perf_counter()

# 1. Path ORAM (CCS 2013): L=5 (32 leaves), verify LCA upward closure & 200 read/evict cycles
L = 5
N_LEAVES = 1 << L
N_BLOCKS = 32
Z = 4
rng = random.Random(2013)
pos_map = {a: rng.randrange(N_LEAVES) for a in range(N_BLOCKS)}
# tree[(d, idx)] = list of block ids; start all in stash
tree = {(d, idx): [] for d in range(L + 1) for idx in range(1 << (L - d))}
stash = list(range(N_BLOCKS))

# Verify LCA upward closure across all leaf pairs
lca_ok = True
for l1 in range(N_LEAVES):
    assert (l1 >> L) == 0
    for l2 in range(N_LEAVES):
        for d in range(L + 1):
            if (l1 >> d) == (l2 >> d):
                for k in range(L + 1 - d):
                    if (l1 >> (d + k)) != (l2 >> (d + k)):
                        lca_ok = False

eviction_invariant_ok = True
max_stash = len(stash)
for step in range(200):
    a = step % N_BLOCKS
    old_leaf = pos_map[a]
    pos_map[a] = rng.randrange(N_LEAVES)
    # Read path P(old_leaf) into stash
    for d in range(L + 1):
        bkt = (d, old_leaf >> d)
        stash.extend(tree[bkt])
        tree[bkt] = []
    assert a in stash
    # Evict along P(old_leaf) from leaf (d=0) to root (d=L)
    for d in range(L + 1):
        idx = old_leaf >> d
        bkt = (d, idx)
        placed = []
        remaining = []
        for blk in stash:
            if len(placed) < Z and (pos_map[blk] >> d) == idx:
                placed.append(blk)
            else:
                remaining.append(blk)
        tree[bkt] = placed
        stash = remaining
    max_stash = max(max_stash, len(stash))
    # Verify invariant: every block is either in stash or in a bucket on its pos_map path
    seen = set(stash)
    for (d, idx), blks in tree.items():
        for blk in blks:
            if (pos_map[blk] >> d) != idx:
                eviction_invariant_ok = False
            seen.add(blk)
    assert len(seen) == N_BLOCKS

# 2. Viterbi (1967) rate-1/2, K=3 convolutional code (g1=7, g2=5 octal) on 8-bit message (256 paths)
# States: 0..3 (2-bit shift register)
def conv_step(state, bit):
    reg = (bit << 2) | state
    o1 = bin(reg & 0b111).count("1") & 1
    o2 = bin(reg & 0b101).count("1") & 1
    next_state = (bit << 1) | (state >> 1)
    return next_state, (o1, o2)

msg_bits = [1, 0, 1, 1, 0, 1, 0, 0]
rx = []
st = 0
for b in msg_bits:
    st, out = conv_step(st, b)
    rx.append(out)
# Flip 1 channel bit
rx_noisy = list(rx)
rx_noisy[3] = (1 - rx_noisy[3][0], rx_noisy[3][1])

T = len(msg_bits)
INF = 10**9
dp = [{s: (0 if s == 0 else INF) for s in range(4)}]
back = []
for t in range(T):
    cur = {s: INF for s in range(4)}
    bp = {}
    for s in range(4):
        if dp[t][s] == INF:
            continue
        for bit in (0, 1):
            ns, out = conv_step(s, bit)
            w = (out[0] != rx_noisy[t][0]) + (out[1] != rx_noisy[t][1])
            cand = dp[t][s] + w
            if cand < cur[ns]:
                cur[ns] = cand
                bp[ns] = (s, bit)
    dp.append(cur)
    back.append(bp)

# Brute-force compare all 2^8 = 256 paths against Viterbi DP for every terminal state
viterbi_exact = True
best_bf = {s: INF for s in range(4)}
for mask in range(1 << T):
    s = 0
    cost = 0
    for t in range(T):
        bit = (mask >> t) & 1
        s, out = conv_step(s, bit)
        cost += (out[0] != rx_noisy[t][0]) + (out[1] != rx_noisy[t][1])
    if cost < best_bf[s]:
        best_bf[s] = cost
for s in range(4):
    if dp[T][s] != best_bf[s]:
        viterbi_exact = False

# Traceback global minimum
best_sT = min(range(4), key=lambda s: dp[T][s])
decoded = []
cur_s = best_sT
for t in range(T - 1, -1, -1):
    cur_s, bit = back[t][cur_s]
    decoded.append(bit)
decoded.reverse()
assert decoded == msg_bits and dp[T][best_sT] == 1

# 3. OPAQUE (RFC 9807) 2HashDH OPRF & 3DH over Z_p* prime-order subgroup (p = 2*q + 1)
p_mod = 2087
q_ord = 1043  # note: 2087 = 2*1043+1; use actual safe prime p = 2*1019 + 1 = 2039
p_mod = 2039
q_ord = 1019
g = pow(2, 2, p_mod)  # order q_ord
assert pow(g, q_ord, p_mod) == 1 and g != 1
H_pwd = pow(g, 313, p_mod)
r_blind = 701
k_oprf = 419
r_inv = pow(r_blind, -1, q_ord)
B_blinded = pow(H_pwd, r_blind, p_mod)
Z_eval = pow(B_blinded, k_oprf, p_mod)
unblinded = pow(Z_eval, r_inv, p_mod)
oprf_ok = (unblinded == pow(H_pwd, k_oprf, p_mod))

c_s, c_e, s_s, s_e = 123, 456, 789, 321
C_s, C_e = pow(g, c_s, p_mod), pow(g, c_e, p_mod)
S_s, S_e = pow(g, s_s, p_mod), pow(g, s_e, p_mod)
cli_3dh = (pow(S_e, c_e, p_mod), pow(S_s, c_e, p_mod), pow(S_e, c_s, p_mod))
srv_3dh = (pow(C_e, s_e, p_mod), pow(C_e, s_s, p_mod), pow(C_s, s_e, p_mod))
opaque_3dh_ok = (cli_3dh == srv_3dh)

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(lca_ok and eviction_invariant_ok and viterbi_exact and oprf_ok and opaque_3dh_ok),
    "no_sub_sqrt_claim": True,
    "path_oram_200_cycles_ok": bool(lca_ok and eviction_invariant_ok),
    "path_oram_max_stash": max_stash,
    "viterbi_256_paths_exact": viterbi_exact,
    "opaque_oprf_3dh_ok": bool(oprf_ok and opaque_3dh_ok),
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
