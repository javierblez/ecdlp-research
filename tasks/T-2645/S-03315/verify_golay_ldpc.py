#!/usr/bin/env python3
"""Pure-Python stdlib verifier for GolayAndLDPC (Library #100)."""
import json
import time


NR0 = {0, 2, 6, 7, 8, 10}


def golay_B():
    B = [[0] * 12 for _ in range(12)]
    for j in range(1, 12):
        B[0][j] = 1
        B[j][0] = 1
    for i in range(11):
        for j in range(11):
            B[i + 1][j + 1] = 1 if ((j - i) % 11) in NR0 else 0
    return B


def main():
    t0 = time.perf_counter()

    # 1. Extended Binary Golay [24, 12, 8] complete weight enumerator verification (4096 codewords)
    B = golay_B()
    # B * B^T == I_12 mod 2
    for i in range(12):
        for j in range(12):
            assert (sum(B[i][k] * B[j][k] for k in range(12)) % 2) == (1 if i == j else 0)

    G_rows = [((1 << i) | sum((B[i][j] << (12 + j)) for j in range(12))) for i in range(12)]
    # Self-dual: every pair of rows orthogonal mod 2
    for i in range(12):
        for j in range(12):
            assert ((G_rows[i] & G_rows[j]).bit_count() % 2) == 0

    # Enumerate ALL 2^12 = 4096 codewords & check canonical weight enumerator {0:1, 8:759, 12:2576, 16:759, 24:1}!
    wt_dist = {}
    for mask in range(1 << 12):
        cw = 0
        for i in range(12):
            if (mask >> i) & 1:
                cw ^= G_rows[i]
        w = cw.bit_count()
        assert w % 4 == 0
        wt_dist[w] = wt_dist.get(w, 0) + 1
    assert wt_dist == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}

    # 2. LDPC Tanner-graph syndrome invariance & Gallager single-bit-flip toggle
    H = [
        [1, 1, 0, 1, 0, 0],
        [0, 1, 1, 0, 1, 0],
        [1, 0, 1, 0, 0, 1],
    ]
    c = [1, 1, 1, 0, 0, 0]
    syn = lambda v: [sum(H[j][k] * v[k] for k in range(6)) % 2 for j in range(3)]
    assert syn(c) == [0, 0, 0]
    e = [0, 1, 0, 0, 0, 0]
    assert syn([a ^ b for a, b in zip(c, e)]) == syn(e)
    for v in range(6):
        e_flip = [e[k] ^ (1 if k == v else 0) for k in range(6)]
        s_old = syn(e)
        s_new = syn(e_flip)
        for j in range(3):
            assert s_new[j] == (s_old[j] ^ H[j][v])

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "golay24_weight_enumerator": {str(k): v for k, v in sorted(wt_dist.items())},
        "ldpc_tanner_bitflip_ok": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
