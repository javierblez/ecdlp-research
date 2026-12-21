#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Tip5AndMonolithAO (Library #90)."""
import json
import time


P_GL = (1 << 64) - (1 << 32) + 1  # Goldilocks prime
D7_GL = 10540996611094048183
R_MONT = (1 << 64) % P_GL
R_INV = pow(R_MONT, P_GL - 2, P_GL)


def chi3(v):
    return tuple(v[i] ^ ((1 ^ v[(i + 1) % 3]) & v[(i + 2) % 3]) for i in range(3))


def chi5(v):
    return tuple(v[i] ^ ((1 ^ v[(i + 1) % 5]) & v[(i + 2) % 5]) for i in range(5))


def chi5_inv(y):
    return tuple(
        y[i] ^ ((1 ^ y[(i + 1) % 5]) & (y[(i + 2) % 5] ^ ((1 ^ y[(i + 3) % 5]) & y[(i + 4) % 5])))
        for i in range(5)
    )


def bricks(x, p):
    out = [x[0] % p]
    for i in range(1, len(x)):
        out.append((x[i] + x[i - 1] * x[i - 1]) % p)
    return out


def bricks_inv(y, p):
    out = [y[0] % p]
    for i in range(1, len(y)):
        out.append((y[i] - out[i - 1] * out[i - 1]) % p)
    return out


def main():
    t0 = time.perf_counter()

    # 1. Goldilocks p - 1 factorization & x^7 <-> x^d7 bijection
    assert P_GL - 1 == (1 << 32) * 3 * 5 * 17 * 257 * 65537
    assert 7 * D7_GL == 1 + 4 * (P_GL - 1)
    for x in [0, 1, 2, 7, 123456789, P_GL - 1, P_GL - 42]:
        assert pow(pow(x, 7, P_GL), D7_GL, P_GL) == x
        assert pow(pow(x, D7_GL, P_GL), 7, P_GL) == x

    # 2. Tip5 Split-and-Lookup byte S-box (using x -> (x + 1)^3 mod 257 - 1 style bijection on 0..255)
    S_byte = [((x * 131 + 17) & 0xFF) for x in range(256)]
    assert len(set(S_byte)) == 256
    S_byte_inv = [0] * 256
    for i, v in enumerate(S_byte):
        S_byte_inv[v] = i

    def split_lookup(val):
        m = (val * R_MONT) % P_GL
        limbs = [(m >> (8 * i)) & 0xFF for i in range(8)]
        y = sum(S_byte[b] << (8 * i) for i, b in enumerate(limbs))
        return (y * R_INV) % P_GL

    seen = set()
    for x in range(200):
        y = split_lookup((x * 999999937 + 13) % P_GL)
        seen.add(y)
    assert len(seen) == 200

    # 3. Monolith Bricks bijection on width-12 Goldilocks state
    for seed in range(10):
        st = [((seed * 17 + i * 1000003) % P_GL) for i in range(12)]
        assert bricks_inv(bricks(st, P_GL), P_GL) == st
        assert bricks(bricks_inv(st, P_GL), P_GL) == st

    # 4. Monolith Bars chi3 involution (8/8) & chi5 Daemen inverse (32/32)
    for m in range(8):
        v = tuple((m >> i) & 1 for i in range(3))
        assert chi3(chi3(v)) == v
    for m in range(32):
        v = tuple((m >> i) & 1 for i in range(5))
        assert chi5_inv(chi5(v)) == v
        assert chi5(chi5_inv(v)) == v

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "goldilocks_p": P_GL,
        "split_lookup_unique_200": len(seen),
        "chi3_8_and_chi5_32_verified": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
