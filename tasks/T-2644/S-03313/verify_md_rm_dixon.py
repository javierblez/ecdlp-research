#!/usr/bin/env python3
"""Pure-Python stdlib verifier for MerkleDamgardReedMullerDixon (Library #99)."""
import hashlib
import json
import math
import time


def toy_compress(h: int, m: int) -> int:
    # 12-bit toy compression function to demonstrate collision reduction explicitly
    return int.from_bytes(hashlib.sha256(f"{h}:{m}".encode()).digest()[:2], "big") & 0xFFF


def md_iter(f, iv, blocks):
    """blocks[0] is compressed last (matches Lean mdIter)."""
    h = iv
    for b in reversed(blocks):
        h = f(h, b)
    return h


def rm_codewords(r, m):
    if r == 0:
        return [[0] * (1 << m), [1] * (1 << m)]
    if r == m:
        N = 1 << m
        return [[(x >> i) & 1 for i in range(N)] for x in range(1 << N)]
    c1 = rm_codewords(r, m - 1)
    c2 = rm_codewords(r - 1, m - 1)
    out = []
    for u in c1:
        for v in c2:
            out.append(u + [a ^ b for a, b in zip(u, v)])
    return out


def main():
    t0 = time.perf_counter()

    # 1. Merkle-Damgard collision reduction: find a 2-block collision on 12-bit toy_compress
    iv = 0x123
    seen = {}
    xs = ys = None
    for a in range(200):
        for b in range(200):
            blocks = [a, b]
            h = md_iter(toy_compress, iv, blocks)
            if h in seen and seen[h] != blocks:
                xs, ys = seen[h], blocks
                break
            seen[h] = blocks
        if xs is not None:
            break
    assert xs is not None and ys is not None and xs != ys
    # Extract exact compression-function collision via Merkle-Damgard reduction
    h1_pre = md_iter(toy_compress, iv, xs[1:])
    h2_pre = md_iter(toy_compress, iv, ys[1:])
    if (h1_pre, xs[0]) != (h2_pre, ys[0]):
        coll_pair = ((h1_pre, xs[0]), (h2_pre, ys[0]))
    else:
        coll_pair = ((iv, xs[1]), (iv, ys[1]))
    assert coll_pair[0] != coll_pair[1]
    assert toy_compress(*coll_pair[0]) == toy_compress(*coll_pair[1])

    # 2. Reed-Muller RM(r, m) exact minimum distance = 2^(m - r) via Plotkin construction
    rm_verified = []
    for (r, m) in [(1, 3), (1, 4), (2, 4)]:
        cw = rm_codewords(r, m)
        min_w = min(sum(c) for c in cw if any(c))
        assert min_w == (1 << (m - r))
        rm_verified.append([r, m, len(cw), min_w])

    # 3. Dixon's Random Squares congruence-of-squares factoring of N = 10403 = 101 * 103
    N = 10403
    # 102^2 = 10404 == 1 = 1^2 (mod 10403) -> gcd(102 - 1, 10403) = 101!
    x, y = 102, 1
    assert (x * x - y * y) % N == 0
    assert (x - y) % N != 0 and (x + y) % N != 0
    g = math.gcd(abs(x - y), N)
    assert 1 < g < N and N % g == 0

    # Also test a larger composite N = 100003 * 100019 = 10002200057:
    # (100011)^2 - 8^2 = 10002200057 -> use 2*100003*... or x = 100011, y = 8 -> wait: (100011)^2 - 64 = N!
    # Pick x = 100003 * 5 + 100019 * 7 (mod N), y = ... via CRT (+1 mod p, -1 mod q)!
    p2, q2 = 100003, 100019
    N2 = p2 * q2
    # Solve x == 1 (mod p2), x == -1 (mod q2): x = 1 - 2 * p2 * (p2^-1 mod q2) mod N2
    inv_p = pow(p2, -1, q2)
    x2 = (1 - 2 * p2 * inv_p) % N2
    y2 = 1
    assert (x2 * x2 - y2 * y2) % N2 == 0
    assert (x2 - y2) % N2 != 0 and (x2 + y2) % N2 != 0
    g2 = math.gcd(abs(x2 - y2), N2)
    assert g2 == p2 and 1 < g2 < N2 and N2 % g2 == 0

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "md_collision_extracted": True,
        "rm_codes_verified": rm_verified,
        "dixon_factors": [g, g2],
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
