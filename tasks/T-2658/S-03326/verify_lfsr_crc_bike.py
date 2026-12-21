#!/usr/bin/env python3
"""Pure-Python stdlib verifier for LFSRCRCAndBIKE (Library #113)."""
import json
import time


def poly_mod_gf2(a: int, g: int) -> int:
    dg = g.bit_length() - 1
    while a.bit_length() - 1 >= dg:
        shift = (a.bit_length() - 1) - dg
        a ^= (g << shift)
    return a


def circ_mul_gf2(a, b, r):
    out = [0] * r
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[(i + j) % r] ^= 1
    return out


def main():
    t0 = time.perf_counter()

    # 1. CRC-8 (g(x) = x^8 + x^2 + x + 1 = 0x107, deg = 8, coeff_0 = 1) burst-error detection
    g_crc = 0x107
    deg_g = 8
    msg = 0xDEADBEEF1234
    shifted = msg << deg_g
    rem = poly_mod_gf2(shifted, g_crc)
    codeword = shifted ^ rem
    assert poly_mod_gf2(codeword, g_crc) == 0

    # Exhaustively test ALL 255 nonzero burst patterns of length <= 8 at 10 different offsets!
    burst_checks = 0
    for offset in range(10):
        for B in range(1, 1 << deg_g):
            corrupted = codeword ^ (B << offset)
            assert poly_mod_gf2(corrupted, g_crc) != 0
            burst_checks += 1

    # 2. 4-stage primitive LFSR over GF(2) (c = [1, 1, 0, 0], x^4 + x + 1 -> max period 15!)
    # State update: s' = [s1, s2, s3, s0 ^ s1]
    def lfsr_step(s):
        return (s[1], s[2], s[3], s[0] ^ s[1])

    def lfsr_inv(sp):
        return (sp[3] ^ sp[0], sp[0], sp[1], sp[2])

    st0 = (1, 0, 0, 0)
    st = st0
    seen = set()
    for _ in range(15):
        assert lfsr_inv(lfsr_step(st)) == st
        assert lfsr_step(lfsr_inv(st)) == st
        seen.add(st)
        st = lfsr_step(st)
    assert st == st0 and len(seen) == 15  # Exact maximum-length m-sequence (2^4 - 1 = 15)!

    # 3. BIKE (NIST PQC Round 4) QC-MDPC syndrome recovery in GF(2)[X] / (X^r - 1), r = 11
    r = 11
    # h0 = 1 + x + x^3 (odd weight 3, invertible mod x^11 - 1!)
    h0 = [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0]
    # Find exact inverse h0_inv of h0 in GF(2)[X] / (X^11 - 1) via brute force (2^11 = 2048)
    unit = [1] + [0] * (r - 1)
    h0_inv = None
    for mask in range(1, 1 << r):
        cand = [(mask >> i) & 1 for i in range(r)]
        if circ_mul_gf2(h0, cand, r) == unit:
            h0_inv = cand
            break
    assert h0_inv is not None
    h1 = [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0]
    h_pub = circ_mul_gf2(h1, h0_inv, r)
    e0 = [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
    e1 = [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
    c = [a ^ b for a, b in zip(e0, circ_mul_gf2(e1, h_pub, r))]
    syn = circ_mul_gf2(c, h0, r)
    expected_syn = [a ^ b for a, b in zip(circ_mul_gf2(e0, h0, r), circ_mul_gf2(e1, h1, r))]
    assert syn == expected_syn
    # Exact bit-flip cancellation
    assert [a ^ b for a, b in zip(syn, expected_syn)] == [0] * r

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "crc8_burst_errors_detected": burst_checks,
        "lfsr4_max_period": len(seen),
        "bike_qcmdpc_r11_syndrome_ok": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
