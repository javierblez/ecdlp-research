#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8029 (J0-PointCompress.3):
Exact addition-chain optimization for e = (p + 1) / 4 = 2^254 - 2^30 - 244
square-root exponentiation on secp256k1.

Verifies:
  1. Inline secp256k1 prime p = 2^256 - 2^32 - 977 and e = (p + 1) // 4
     = 2^254 - 2^30 - 244 (254 bits, popcount 247, runs 1^223 0 1^22 0^4 1^2 0^2);
  2. Exact instrumented implementations of:
     - Naive binary square-and-multiply (253S + 246M = 499 ops),
     - 4-bit fixed-window exponentiation (precompute table a^1..a^15),
     - 4-bit sliding-window exponentiation (odd table a^1, a^3, ..., a^15),
     - Classic libsecp256k1 optimal addition chain (253S + 13M = 266 ops);
  3. 1,000 / 1,000 bit-exact matches against pow(a, (p + 1) // 4, p) across
     deterministic field elements (including 500 QRs checked for r^2 == a mod p
     and 500 NQRs checked for r^2 == -a mod p, plus edge cases 0, 1, p-1, 2).

Emits flat timing-free scalar ECDLP_RESULT_JSON. No ECDLP complexity claims.
"""
import json
import random
import time

SECP_P = (1 << 256) - (1 << 32) - 977
SECP_E = (SECP_P + 1) // 4


class ModCounter:
    """Exact modular squaring & multiplication counter modulo p."""

    __slots__ = ("p", "sq", "mul")

    def __init__(self, p):
        self.p = p
        self.sq = 0
        self.mul = 0

    def square(self, x):
        self.sq += 1
        return (x * x) % self.p

    def multiply(self, x, y):
        self.mul += 1
        return (x * y) % self.p

    def rep_sq(self, x, k):
        for _ in range(k):
            x = self.square(x)
        return x


def exp_naive_binary(a, e, p):
    """Standard MSB-first binary square-and-multiply."""
    c = ModCounter(p)
    bits = bin(e)[2:]
    res = a % p
    for b in bits[1:]:
        res = c.square(res)
        if b == "1":
            res = c.multiply(res, a)
    return res, c.sq, c.mul


def exp_window4_fixed(a, e, p):
    """Standard 4-bit fixed-window exponentiation (precompute a^1..a^15)."""
    c = ModCounter(p)
    a %= p
    # Precompute table[k] = a^k for k = 1..15 using minimal squarings for even k
    tbl = [1] * 16
    tbl[1] = a
    for k in range(2, 16):
        if (k & 1) == 0:
            tbl[k] = c.square(tbl[k >> 1])
        else:
            tbl[k] = c.multiply(tbl[k - 1], a)
    # Break e (254 bits) into 4-bit nibbles MSB-first (top nibble has 2 bits: 0b11 = 3)
    nibbles = []
    tmp = e
    while tmp > 0:
        nibbles.append(tmp & 0xF)
        tmp >>= 4
    nibbles.reverse()
    res = tbl[nibbles[0]]
    for nib in nibbles[1:]:
        res = c.rep_sq(res, 4)
        if nib != 0:
            res = c.multiply(res, tbl[nib])
    return res, c.sq, c.mul


def exp_window4_sliding(a, e, p):
    """4-bit sliding-window exponentiation (precompute odd powers a^1, a^3, ..., a^15)."""
    c = ModCounter(p)
    a %= p
    a2 = c.square(a)
    odd_tbl = {1: a}
    for k in range(3, 16, 2):
        odd_tbl[k] = c.multiply(odd_tbl[k - 2], a2)
    bits = bin(e)[2:]
    n = len(bits)
    i = 0
    res = None
    while i < n:
        if bits[i] == "0":
            res = c.square(res)
            i += 1
        else:
            # Take longest odd window of length <= 4 starting at i
            max_len = min(4, n - i)
            wlen = max_len
            while wlen > 1 and bits[i + wlen - 1] == "0":
                wlen -= 1
            val = int(bits[i:i + wlen], 2)
            if res is None:
                res = odd_tbl[val]
            else:
                res = c.rep_sq(res, wlen)
                res = c.multiply(res, odd_tbl[val])
            i += wlen
    return res, c.sq, c.mul


def exp_libsecp256k1_chain(a, p):
    """Classic libsecp256k1 optimal addition chain for e = (p + 1) / 4 = 2^254 - 2^30 - 244.

    Binary run-length structure: 1^223 0 1^22 0^4 1^2 0^2.
    Exact cost: 253 squarings + 13 multiplications = 266 field ops.
    """
    c = ModCounter(p)
    a %= p
    x2   = c.multiply(c.rep_sq(a, 1), a)         # 1S + 1M:  a^(2^2 - 1)
    x3   = c.multiply(c.rep_sq(x2, 1), a)        # 1S + 1M:  a^(2^3 - 1)
    x6   = c.multiply(c.rep_sq(x3, 3), x3)       # 3S + 1M:  a^(2^6 - 1)
    x9   = c.multiply(c.rep_sq(x6, 3), x3)       # 3S + 1M:  a^(2^9 - 1)
    x11  = c.multiply(c.rep_sq(x9, 2), x2)       # 2S + 1M:  a^(2^11 - 1)
    x22  = c.multiply(c.rep_sq(x11, 11), x11)    # 11S + 1M: a^(2^22 - 1)
    x44  = c.multiply(c.rep_sq(x22, 22), x22)    # 22S + 1M: a^(2^44 - 1)
    x88  = c.multiply(c.rep_sq(x44, 44), x44)    # 44S + 1M: a^(2^88 - 1)
    x176 = c.multiply(c.rep_sq(x88, 88), x88)    # 88S + 1M: a^(2^176 - 1)
    x220 = c.multiply(c.rep_sq(x176, 44), x44)   # 44S + 1M: a^(2^220 - 1)
    x223 = c.multiply(c.rep_sq(x220, 3), x3)     # 3S + 1M:  a^(2^223 - 1)
    t1   = c.multiply(c.rep_sq(x223, 23), x22)   # 23S + 1M: append 0 then 1^22
    t2   = c.multiply(c.rep_sq(t1, 6), x2)       # 6S + 1M:  append 0^4 then 1^2
    res  = c.rep_sq(t2, 2)                       # 2S + 0M:  append 0^2
    return res, c.sq, c.mul


def main():
    t0 = time.perf_counter()
    violations = 0

    if SECP_P != 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F:
        violations += 1
    if SECP_P % 4 != 3 or SECP_E != (1 << 254) - (1 << 30) - 244:
        violations += 1
    if SECP_E.bit_length() != 254 or SECP_E.bit_count() != 247:
        violations += 1

    # Deterministic 1,000 field elements: 4 edge cases + 498 explicit QRs + 498 explicit NQRs
    rng = random.Random(80292026)
    # Smallest NQR mod secp256k1 p: check z = 3
    z = 3
    if pow(z, (SECP_P - 1) // 2, SECP_P) != SECP_P - 1:
        violations += 1

    test_elements = [0, 1, 2, SECP_P - 1]
    for _ in range(498):
        x = rng.randrange(2, SECP_P)
        test_elements.append((x * x) % SECP_P)
    for _ in range(498):
        x = rng.randrange(2, SECP_P)
        test_elements.append((z * x * x) % SECP_P)
    assert len(test_elements) == 1000

    chain_matches = 0
    naive_matches = 0
    w4_fixed_matches = 0
    w4_sliding_matches = 0
    qr_sqrt_verified = 0
    nqr_twist_verified = 0

    chain_sq = chain_mul = None
    naive_sq = naive_mul = None
    w4f_sq = w4f_mul = None
    w4s_sq = w4s_mul = None

    for idx, a in enumerate(test_elements):
        ref = pow(a, SECP_E, SECP_P)
        r_ch, sq_ch, mul_ch = exp_libsecp256k1_chain(a, SECP_P)
        if chain_sq is None:
            chain_sq, chain_mul = sq_ch, mul_ch
        elif (sq_ch, mul_ch) != (chain_sq, chain_mul):
            violations += 1
        if r_ch == ref:
            chain_matches += 1
        else:
            violations += 1

        # Verify QR / NQR decompression property on all 1,000 elements
        r2 = (r_ch * r_ch) % SECP_P
        if a == 0:
            if r_ch != 0:
                violations += 1
            qr_sqrt_verified += 1
        elif pow(a, (SECP_P - 1) // 2, SECP_P) == 1:
            if r2 == a:
                qr_sqrt_verified += 1
            else:
                violations += 1
        else:
            if r2 == (-a) % SECP_P:
                nqr_twist_verified += 1
            else:
                violations += 1

        # Verify naive binary, 4-bit fixed-window, and 4-bit sliding-window on all 1,000 elements
        r_nb, sq_nb, mul_nb = exp_naive_binary(a, SECP_E, SECP_P)
        r_wf, sq_wf, mul_wf = exp_window4_fixed(a, SECP_E, SECP_P)
        r_ws, sq_ws, mul_ws = exp_window4_sliding(a, SECP_E, SECP_P)
        if naive_sq is None:
            naive_sq, naive_mul = sq_nb, mul_nb
            w4f_sq, w4f_mul = sq_wf, mul_wf
            w4s_sq, w4s_mul = sq_ws, mul_ws
        else:
            if (sq_nb, mul_nb) != (naive_sq, naive_mul):
                violations += 1
            if (sq_wf, mul_wf) != (w4f_sq, w4f_mul):
                violations += 1
            if (sq_ws, mul_ws) != (w4s_sq, w4s_mul):
                violations += 1
        if r_nb == ref:
            naive_matches += 1
        else:
            violations += 1
        if r_wf == ref:
            w4_fixed_matches += 1
        else:
            violations += 1
        if r_ws == ref:
            w4_sliding_matches += 1
        else:
            violations += 1

    if chain_sq != 253 or chain_mul != 13:
        violations += 1
    if naive_sq != 253 or naive_mul != 246:
        violations += 1

    out = {
        "chain_matches": chain_matches,
        "chain_mul": chain_mul,
        "chain_sq": chain_sq,
        "chain_total_ops": chain_sq + chain_mul,
        "exp_bit_length": SECP_E.bit_length(),
        "exp_popcount": SECP_E.bit_count(),
        "mul_reduction_vs_naive_x100": round(naive_mul * 100 / chain_mul),
        "mul_reduction_vs_window4_fixed_x100": round(w4f_mul * 100 / chain_mul),
        "mul_reduction_vs_window4_sliding_x100": round(w4s_mul * 100 / chain_mul),
        "naive_binary_matches": naive_matches,
        "naive_binary_mul": naive_mul,
        "naive_binary_sq": naive_sq,
        "naive_binary_total_ops": naive_sq + naive_mul,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "nqr_twist_verified": nqr_twist_verified,
        "ok": (
            violations == 0
            and chain_matches == 1000
            and naive_matches == 1000
            and w4_fixed_matches == 1000
            and w4_sliding_matches == 1000
            and chain_sq == 253
            and chain_mul == 13
        ),
        "qr_sqrt_verified": qr_sqrt_verified,
        "task": "T-8029",
        "tests_total": len(test_elements),
        "total_ops_reduction_vs_naive_x100": round(
            (naive_sq + naive_mul) * 100 / (chain_sq + chain_mul)
        ),
        "violations": violations,
        "window4_fixed_matches": w4_fixed_matches,
        "window4_fixed_mul": w4f_mul,
        "window4_fixed_sq": w4f_sq,
        "window4_fixed_total_ops": w4f_sq + w4f_mul,
        "window4_sliding_matches": w4_sliding_matches,
        "window4_sliding_mul": w4s_mul,
        "window4_sliding_sq": w4s_sq,
        "window4_sliding_total_ops": w4s_sq + w4s_mul,
    }

    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8029 secp256k1 (p+1)/4 chain: matches={chain_matches}/1000 "
        f"(QR={qr_sqrt_verified}, NQR={nqr_twist_verified}), "
        f"chain={chain_sq}S+{chain_mul}M={chain_sq+chain_mul}, "
        f"w4_fixed={w4f_sq}S+{w4f_mul}M={w4f_sq+w4f_mul}, "
        f"w4_sliding={w4s_sq}S+{w4s_mul}M={w4s_sq+w4s_mul}, "
        f"naive={naive_sq}S+{naive_mul}M={naive_sq+naive_mul}, "
        f"mul_speedup={naive_mul/chain_mul:.2f}x, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
