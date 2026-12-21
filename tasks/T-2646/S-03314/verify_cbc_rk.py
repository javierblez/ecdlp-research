#!/usr/bin/env python3
"""Pure-Python stdlib verifier for CBCModesAndRabinKarp (Library #101)."""
import hashlib
import json
import time


def E_perm(x: int) -> int:
    """Invertible 64-bit toy permutation: (x * odd + c) mod 2^64."""
    return ((x * 0x9E3779B97F4A7C15 + 0x123456789ABCDEF1) & 0xFFFFFFFFFFFFFFFF)


INV_MUL = pow(0x9E3779B97F4A7C15, -1, 1 << 64)


def D_perm(y: int) -> int:
    return (((y - 0x123456789ABCDEF1) * INV_MUL) & 0xFFFFFFFFFFFFFFFF)


def cbc_enc(iv, ps):
    out = []
    prev = iv
    for p in ps:
        c = E_perm(prev ^ p)
        out.append(c)
        prev = c
    return out


def cbc_dec(iv, cs):
    out = []
    prev = iv
    for c in cs:
        out.append(prev ^ D_perm(c))
        prev = c
    return out


def cbc_mac(iv, ms):
    st = iv
    for m in ms:
        st = E_perm(st ^ m)
    return st


def ctr_crypt(nonce, ctr, xs):
    out = []
    for i, x in enumerate(xs):
        ks = int.from_bytes(hashlib.sha256(f"{nonce}:{ctr + i}".encode()).digest()[:8], "big")
        out.append(x ^ ks)
    return out


def rk_hash(B, arr, p):
    h = 0
    for v in arr:
        h = (h * B + v) % p
    return h


def main():
    t0 = time.perf_counter()

    # 1. CBC & CTR multi-block exact decryption
    iv = 0xCAFEBABE1337C0DE
    ps = [0x1111222233334444, 0x5555666677778888, 0x9999AAAABBBBCCCC, 0xDDDDEEEEFFFF0001]
    assert cbc_dec(iv, cbc_enc(iv, ps)) == ps
    assert ctr_crypt("nonce0", 0, ctr_crypt("nonce0", 0, ps)) == ps

    # 2. Bellare-Kilian-Rogaway raw CBC-MAC concatenation forgery
    M1 = [0x0102030405060708, 0x1112131415161718]
    M2 = [0xAABBCCDDEEFF0011, 0x2233445566778899, 0xDEADBEEF8BADF00D]
    T1 = cbc_mac(0, M1)
    T2 = cbc_mac(0, M2)
    M_forge = M1 + [M2[0] ^ T1] + M2[1:]
    assert cbc_mac(0, M_forge) == T2

    # 3. Rabin-Karp rolling hash exact O(1) update & collision bound over F_257
    p = 257
    B = 31
    s = [12, 45, 78, 101, 203, 9, 177, 88]
    w = 4
    Bw_1 = pow(B, w - 1, p)
    h = rk_hash(B, s[:w], p)
    rolling_steps = 0
    for i in range(len(s) - w):
        h = ((h - s[i] * Bw_1) * B + s[i + w]) % p
        assert h == rk_hash(B, s[i + 1 : i + 1 + w], p)
        rolling_steps += 1

    # Exhaustive collision count over all B in F_257 <= w - 1 = 3
    s1, s2 = [10, 20, 30, 40], [10, 99, 30, 40]
    coll = sum(1 for cand in range(p) if rk_hash(cand, s1, p) == rk_hash(cand, s2, p))
    assert coll <= w - 1

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "cbc_ctr_and_forgery_ok": True,
        "rk_rolling_steps": rolling_steps,
        "rk_collisions_F257_le_3": coll,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
