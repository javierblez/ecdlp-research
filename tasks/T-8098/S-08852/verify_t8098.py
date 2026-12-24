#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8098:
Recursive 64-bit-limb Karatsuba multiplication and squaring for 256-bit (4 limbs)
and 384-bit (6 limbs) prime-field integers:
- Only uses single-limb base multiplications (each limb <= 66 bits with carry);
- Counts every single base limb multiplication:
  * 256-bit (4 x 64-bit limbs): 2-level 2x2 Karatsuba = 9 base muls (vs 16 schoolbook);
  * 384-bit (6 x 64-bit limbs): 2x3 Karatsuba = 3 * 6 = 18 base muls (vs 36 schoolbook, 2.0x);
- Verifies 500/500 random 256-bit products, 500/500 random 256-bit squares,
  500/500 random 384-bit products, and 500/500 random 384-bit squares (2000 total)
  plus boundary cases against Python int arithmetic with 0 violations.

Emits flat timing-free scalar ECDLP_RESULT_JSON. No o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json
import time

LIMB_BITS = 64
LIMB_BASE = 1 << LIMB_BITS
LIMB_MASK = LIMB_BASE - 1


def to_limbs(x, n_limbs):
    return [(x >> (LIMB_BITS * i)) & LIMB_MASK for i in range(n_limbs)]


def from_limbs(limbs):
    acc = 0
    for i, c in enumerate(limbs):
        acc += c << (LIMB_BITS * i)
    return acc


def limbs_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def limbs_sub(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)]


def karatsuba_mul_limbs(a, b):
    """Recursive limb-level Karatsuba multiplication; returns (result_limbs, base_muls).
    Handles n = 1 (base case), n = 2 (3 muls), n = 3 (6 muls), and even n = 2k (3 recursive calls)."""
    n = len(a)
    assert len(b) == n
    if n == 1:
        return [a[0] * b[0]], 1
    if n == 3:
        # Exact 6-multiplication 3-limb Karatsuba (ECDLP.R350.karatsuba_3limb_six_muls)
        x0, x1, x2 = a
        y0, y1, y2 = b
        d0 = x0 * y0
        d1 = x1 * y1
        d2 = x2 * y2
        d01 = (x0 + x1) * (y0 + y1)
        d02 = (x0 + x2) * (y0 + y2)
        d12 = (x1 + x2) * (y1 + y2)
        out = [
            d0,
            d01 - d0 - d1,
            d02 - d0 - d2 + d1,
            d12 - d1 - d2,
            d2,
        ]
        return out, 6
    # Split into equal halves m = n // 2 (works for n = 2, 4, 6, 8, ...)
    m = n // 2
    a0, a1 = a[:m], a[m:]
    b0, b1 = b[:m], b[m:]
    z0, c0 = karatsuba_mul_limbs(a0, b0)
    z2, c2 = karatsuba_mul_limbs(a1, b1)
    a01 = limbs_add(a0, a1)
    b01 = limbs_add(b0, b1)
    z1_raw, c1 = karatsuba_mul_limbs(a01, b01)
    z1 = limbs_sub(limbs_sub(z1_raw, z0), z2)

    out = [0] * (2 * n - 1)
    for i, v in enumerate(z0):
        out[i] += v
    for i, v in enumerate(z1):
        out[i + m] += v
    for i, v in enumerate(z2):
        out[i + 2 * m] += v
    return out, c0 + c1 + c2


def karatsuba_sqr_limbs(a):
    """Recursive limb-level Karatsuba squaring; returns (result_limbs, base_sqrs)."""
    n = len(a)
    if n == 1:
        return [a[0] * a[0]], 1
    if n == 3:
        x0, x1, x2 = a
        d0 = x0 * x0
        d1 = x1 * x1
        d2 = x2 * x2
        d01 = (x0 + x1) * (x0 + x1)
        d02 = (x0 + x2) * (x0 + x2)
        d12 = (x1 + x2) * (x1 + x2)
        out = [
            d0,
            d01 - d0 - d1,
            d02 - d0 - d2 + d1,
            d12 - d1 - d2,
            d2,
        ]
        return out, 6
    m = n // 2
    a0, a1 = a[:m], a[m:]
    z0, c0 = karatsuba_sqr_limbs(a0)
    z2, c2 = karatsuba_sqr_limbs(a1)
    a01 = limbs_add(a0, a1)
    z1_raw, c1 = karatsuba_sqr_limbs(a01)
    z1 = limbs_sub(limbs_sub(z1_raw, z0), z2)

    out = [0] * (2 * n - 1)
    for i, v in enumerate(z0):
        out[i] += v
    for i, v in enumerate(z1):
        out[i + m] += v
    for i, v in enumerate(z2):
        out[i + 2 * m] += v
    return out, c0 + c1 + c2


def det_nbits(tag, nbits):
    nbytes = nbits // 8
    chunks = []
    ctr = 0
    while sum(len(c) for c in chunks) < nbytes:
        chunks.append(hashlib.sha256(f"{tag}:{ctr}".encode("ascii")).digest())
        ctr += 1
    return int.from_bytes(b"".join(chunks)[:nbytes], "big")


def main():
    t0 = time.perf_counter()
    violations = 0

    mul256_ok = sqr256_ok = 0
    mul384_ok = sqr384_ok = 0
    mul256_ops = sqr256_ops = 0
    mul384_ops = sqr384_ops = 0

    for i in range(500):
        # 256-bit (4 x 64-bit limbs)
        x256 = det_nbits(f"T-8098:256:x:{i}", 256)
        y256 = det_nbits(f"T-8098:256:y:{i}", 256)
        lx, ly = to_limbs(x256, 4), to_limbs(y256, 4)
        prod_l, c_m = karatsuba_mul_limbs(lx, ly)
        sqr_l, c_s = karatsuba_sqr_limbs(lx)
        mul256_ops = c_m
        sqr256_ops = c_s
        if from_limbs(prod_l) == x256 * y256 and c_m == 9:
            mul256_ok += 1
        else:
            violations += 1
        if from_limbs(sqr_l) == x256 * x256 and c_s == 9:
            sqr256_ok += 1
        else:
            violations += 1

        # 384-bit (6 x 64-bit limbs, BLS12-381 base field width)
        x384 = det_nbits(f"T-8098:384:x:{i}", 384)
        y384 = det_nbits(f"T-8098:384:y:{i}", 384)
        lx3, ly3 = to_limbs(x384, 6), to_limbs(y384, 6)
        prod3_l, c3_m = karatsuba_mul_limbs(lx3, ly3)
        sqr3_l, c3_s = karatsuba_sqr_limbs(lx3)
        mul384_ops = c3_m
        sqr384_ops = c3_s
        if from_limbs(prod3_l) == x384 * y384 and c3_m == 18:
            mul384_ok += 1
        else:
            violations += 1
        if from_limbs(sqr3_l) == x384 * x384 and c3_s == 18:
            sqr384_ok += 1
        else:
            violations += 1

    # Boundary tests (0, 1, 2^256-1, 2^384-1)
    boundary_ok = 0
    for bits, nl in ((256, 4), (384, 6)):
        maxv = (1 << bits) - 1
        for a, b in ((0, 0), (0, maxv), (1, maxv), (maxv, maxv)):
            p_l, _ = karatsuba_mul_limbs(to_limbs(a, nl), to_limbs(b, nl))
            s_l, _ = karatsuba_sqr_limbs(to_limbs(b, nl))
            if from_limbs(p_l) == a * b and from_limbs(s_l) == b * b:
                boundary_ok += 1
            else:
                violations += 1

    res = {
        "boundary_checks_exact": boundary_ok,
        "karatsuba_256_base_muls": mul256_ops,
        "karatsuba_256_base_sqrs": sqr256_ops,
        "karatsuba_256_mul_exact": mul256_ok,
        "karatsuba_256_sqr_exact": sqr256_ok,
        "karatsuba_384_base_muls": mul384_ops,
        "karatsuba_384_base_sqrs": sqr384_ops,
        "karatsuba_384_mul_exact": mul384_ok,
        "karatsuba_384_sqr_exact": sqr384_ok,
        "limb_bits": LIMB_BITS,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "ok": (
            violations == 0
            and mul256_ok == 500
            and sqr256_ok == 500
            and mul384_ok == 500
            and sqr384_ok == 500
            and boundary_ok == 8
        ),
        "schoolbook_256_base_muls": 16,
        "schoolbook_384_base_muls": 36,
        "task": "T-8098",
        "trials_per_category": 500,
        "violations": violations,
    }
    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8098 Karatsuba (64b limbs): 256b mul={mul256_ok}/500 sqr={sqr256_ok}/500 "
        f"({mul256_ops} vs 16 base muls); 384b mul={mul384_ok}/500 sqr={sqr384_ok}/500 "
        f"({mul384_ops} vs 36 base muls); bnd={boundary_ok}/8; violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
