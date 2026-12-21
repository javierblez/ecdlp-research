#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Johnson List-Decoding Bound (1962) & Elias-Bassalygo Bound (1965)."""
import json
import math
import time


def ham_dist(a, b):
    return (a ^ b).bit_count()


def ball_vol(n, e):
    return sum(math.comb(n, i) for i in range(e + 1))


def verify_johnson_elias():
    checked = 0
    # 1. Hadamard / Reed-Muller RM(1, 3) binary code: n=8, M=16, d=4
    n, d = 8, 4
    code = []
    for m0 in range(2):
        for m1 in range(2):
            for m2 in range(2):
                for c in range(2):
                    bits = 0
                    for x in range(8):
                        val = (c ^ (m0 & (x & 1)) ^ (m1 & ((x >> 1) & 1)) ^ (m2 & ((x >> 2) & 1))) & 1
                        bits |= (val << x)
                    code.append(bits)
    assert len(code) == 16
    for i in range(len(code)):
        for j in range(i + 1, len(code)):
            assert ham_dist(code[i], code[j]) >= d
    # Check Johnson bound at e = 2 (2*2*(8-2) = 24 < 32 = n*d): (32-24)*M <= 32 => M <= 4
    e = 2
    denom = n * d - 2 * e * (n - e)
    assert denom == 8
    max_list = 0
    for r in range(1 << n):
        L = [cw for cw in code if ham_dist(cw, r) <= e]
        assert denom * len(L) <= n * d
        max_list = max(max_list, len(L))
    assert max_list >= 1
    # Check Elias-Bassalygo bound: denom * |C| * V(n, e) <= 2^n * n * d
    V = ball_vol(n, e)
    assert denom * len(code) * V <= (1 << n) * n * d
    checked += 1

    # 2. Extended Golay-like / simplex code [7, 3, 4]: n=7, M=8, d=4
    n2, d2 = 7, 4
    gens = [0b1010101, 0b0110011, 0b0001111]
    simp_code = []
    for mask in range(8):
        cw = 0
        for b in range(3):
            if (mask >> b) & 1:
                cw ^= gens[b]
        simp_code.append(cw)
    for i in range(8):
        for j in range(i + 1, 8):
            assert ham_dist(simp_code[i], simp_code[j]) == 4
    for e2 in (1, 2):
        den2 = n2 * d2 - 2 * e2 * (n2 - e2)
        assert den2 > 0
        for r in range(1 << n2):
            L2 = [cw for cw in simp_code if ham_dist(cw, r) <= e2]
            assert den2 * len(L2) <= n2 * d2
        assert den2 * len(simp_code) * ball_vol(n2, e2) <= (1 << n2) * n2 * d2
        checked += 1
    return checked


def main():
    t0 = time.perf_counter()
    cases = verify_johnson_elias()
    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "all_checks_passed": True,
        "coding_bound_cases": cases,
        "elapsed_s": elapsed,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
