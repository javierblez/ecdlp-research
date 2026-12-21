#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Miller-Rabin, Sylvester-Hadamard 16x16 orthogonality, & Gilbert-Varshamov."""
import json
import math
import time

t0 = time.perf_counter()

# 1. Miller-Rabin composite witness certification on Carmichael numbers (561, 1105, 1729, 2465, 2821) + primes
def mr_passes(n, a):
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    x = pow(a, d, n)
    if x == 1 or x == n - 1:
        return True
    for _ in range(s - 1):
        x = (x * x) % n
        if x == n - 1:
            return True
    return False

carmichaels = [561, 1105, 1729, 2465, 2821]
mr_carmichael_caught = all(not mr_passes(c, 2) for c in carmichaels)
primes_test = [101, 257, 1009, 65537]
mr_primes_pass = all(mr_passes(p, a) for p in primes_test for a in (2, 3, 5, 7))

# 2. Sylvester-Hadamard k=4 (16x16) exact orthogonality H*H^T = 16*I + WHT involution
K = 4
N = 1 << K
H = [[(-1 if bin(x & y).count("1") & 1 else 1) for y in range(N)] for x in range(N)]
had_orth_ok = all(
    sum(H[x][z] * H[y][z] for z in range(N)) == (N if x == y else 0)
    for x in range(N) for y in range(N)
)
f_vec = [3 * x - 7 for x in range(N)]
w1 = [sum(H[x][y] * f_vec[y] for y in range(N)) for x in range(N)]
w2 = [sum(H[x][y] * w1[y] for y in range(N)) for x in range(N)]
wht_inv_ok = (w2 == [N * v for v in f_vec])

# 3. Gilbert-Varshamov greedy maximal binary code for n=6, d=3: check |C| * V(6, 2) >= 2^6 = 64
n_gv, d_gv = 6, 3
C_gv = []
for w in range(1 << n_gv):
    if all(bin(w ^ c).count("1") >= d_gv for c in C_gv):
        C_gv.append(w)
vol_gv = sum(math.comb(n_gv, r) for r in range(d_gv))  # C(6,0)+C(6,1)+C(6,2) = 1+6+15 = 22
gv_ok = (len(C_gv) * vol_gv >= (1 << n_gv))

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(mr_carmichael_caught and mr_primes_pass and had_orth_ok and wht_inv_ok and gv_ok),
    "no_sub_sqrt_claim": True,
    "miller_rabin_5_carmichaels_caught": mr_carmichael_caught,
    "hadamard_16x16_orth_and_wht_ok": bool(had_orth_ok and wht_inv_ok),
    "gv_greedy_code_size": len(C_gv),
    "gv_bound_ok": gv_ok,
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
