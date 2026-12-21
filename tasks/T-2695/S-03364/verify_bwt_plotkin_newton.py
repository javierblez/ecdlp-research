#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Plotkin bound, BWT LF-mapping inversion, & Newton interpolation."""
import json
import time
from fractions import Fraction

t0 = time.perf_counter()

# 1. Plotkin bound: Hadamard [8, 4, 4] simplex-like binary code (n=7, d=4, M=8 -> exact Plotkin equality 2*d/(2*d-n) = 8!)
#    Wait: Walsh-Hadamard length 8 dropped first col -> n=7, d=4, M=8!
walsh = []
for a in range(8):
    # Inner product mod 2 of 3-bit vector a with x in 1..7 (n=7)
    cw = tuple(bin(a & x).count("1") & 1 for x in range(1, 8))
    walsh.append(cw)
min_d = min(
    sum(x[i] != y[i] for i in range(7))
    for i, x in enumerate(walsh)
    for y in walsh[i + 1 :]
)
M = len(walsh)
plotkin_exact_ok = (min_d == 4 and (2 * min_d - 7) * M == 2 * min_d and 2 * min_d * M * (M - 1) == 7 * M * M)

# 2. Burrows-Wheeler Transform (1994) forward + exact LF-mapping inverse on "BANANA$" & "MISSISSIPPI$"
def bwt_encode(s):
    n = len(s)
    rots = sorted(s[i:] + s[:i] for i in range(n))
    L = "".join(r[-1] for r in rots)
    orig_idx = rots.index(s)
    return L, orig_idx

def bwt_decode(L, orig_idx):
    n = len(L)
    # Build LF-mapping: sort (char, pos) stably
    pairs = sorted((ch, i) for i, ch in enumerate(L))
    # LF[i] = rank of (L[i], i) in pairs? Standard inverse walks backwards via T[j] = pairs[j][1]
    # Note: T[j] gives the row in L corresponding to row j in F (next character forward!)
    T = [p[1] for p in pairs]
    idx = orig_idx
    out = []
    for _ in range(n):
        idx = T[idx]
        out.append(L[idx])
    return "".join(out)

bwt_ok = True
for word in ("BANANA$", "MISSISSIPPI$", "ABRACADABRA$", "CRYPTOGRAPHY$"):
    L, idx = bwt_encode(word)
    if bwt_decode(L, idx) != word:
        bwt_ok = False

# 3. Newton 3-node divided-difference interpolation over exact Q
x0, x1, x2 = Fraction(1), Fraction(4), Fraction(9)
y0, y1, y2 = Fraction(3), Fraction(17), Fraction(83)
d01 = (y1 - y0) / (x1 - x0)
d12 = (y2 - y1) / (x2 - x1)
d012 = (d12 - d01) / (x2 - x0)
def P_newton(x): return y0 + d01 * (x - x0) + d012 * (x - x0) * (x - x1)
newton_ok = (P_newton(x0) == y0 and P_newton(x1) == y1 and P_newton(x2) == y2)

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(plotkin_exact_ok and bwt_ok and newton_ok),
    "no_sub_sqrt_claim": True,
    "plotkin_simplex_7_8_4_exact": plotkin_exact_ok,
    "bwt_4_strings_lf_ok": bwt_ok,
    "newton_3node_exact_q": newton_ok,
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
