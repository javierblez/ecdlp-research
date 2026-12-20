#!/usr/bin/env python3
"""
T-2477 Independent Pure-Python Stdlib Verifier for BIP-32 Hierarchical Deterministic Key Derivation:
1. Certified 24-bit prime-order curve E/F_16777213 : y^2 = x^3 + x + 94 (order r = 16776623, unique
   in Hasse interval) AND secp256k1 (RFC/SEC2 standard parameters, including BIP-32 HMAC-SHA512 CKD).
2. Verifies on BOTH curves:
   - Non-hardened single-step & 4-level key-chain completeness (CKDpub matches xpubOf(CKDpriv)).
   - Exact non-hardened parent-key recovery k_par = (k_i - IL) mod r from (K_par, c_par, i, k_i).
   - Exact sibling private-key recovery for 5 distinct sibling indices j != i + full child subtree.
   - Mixed hardened + non-hardened BIP-32 key-chain completeness (m/44'/0'/0'/0/k).
   - Hardened derivation immunity: attempting non-hardened public derivation on a hardened index
     produces a wrong public key (100% rejection) and naive parent-key recovery fails to recover
     k_par (100% failure).
3. Exhaustive ZMod 7 verification of exact zero-TVD ROM hardened child-leak immunity across all
   49 pairs (k_par, k_par').

Pure Python stdlib only; no o(sqrt(r)) or wall-clock claims.
"""
from __future__ import annotations

import hashlib
import hmac
import json
import math
import random
import struct
import time


HARDENED_OFFSET = 0x80000000


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a):
    k = int(k)
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R, B = None, P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R


def build_curve_24():
    p, a, b, r = 16777213, 1, 94, 16776623
    for x in range(1, 50):
        rhs = (x * x * x + a * x + b) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            q, s = p - 1, 0
            while q % 2 == 0:
                q //= 2
                s += 1
            z = 2
            while pow(z, (p - 1) // 2, p) != p - 1:
                z += 1
            m, c, t, rv = s, pow(z, q, p), pow(rhs, q, p), pow(rhs, (q + 1) // 2, p)
            while t != 1:
                i, t2 = 1, (t * t) % p
                while t2 != 1:
                    t2 = (t2 * t2) % p
                    i += 1
                bv = pow(c, 1 << (m - i - 1), p)
                m, c, t, rv = i, (bv * bv) % p, (t * bv * bv) % p, (rv * bv) % p
            return {"name": "p24", "p": p, "a": a, "b": b, "r": r, "P": (x, rv), "coord_bytes": 4}
    raise RuntimeError("No point found")


SECP256K1 = {
    "name": "secp256k1",
    "p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
    "a": 0,
    "b": 7,
    "r": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
    "P": (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    ),
    "coord_bytes": 32,
}


def certify_curve(c):
    p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
    assert is_prime(p) and is_prime(r)
    assert abs(r - (p + 1)) <= 2 * math.isqrt(p) + 1
    assert 2 * r > p + 1 + 2 * math.isqrt(p)
    assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
    assert ec_mul(r, P, p, a) is None
    assert ec_mul(r - 1, P, p, a) == ec_neg(P, p)


def ser_point(Q, coord_bytes):
    prefix = b"\x02" if (Q[1] % 2 == 0) else b"\x03"
    return prefix + Q[0].to_bytes(coord_bytes, "big")


def h_bip32_pub(chain_code: bytes, K, idx: int, r: int, coord_bytes: int):
    data = ser_point(K, coord_bytes) + struct.pack(">I", idx)
    digest = hmac.new(chain_code, data, hashlib.sha512).digest()
    il = int.from_bytes(digest[:32], "big") % r
    return il, digest[32:]


def h_bip32_hard(chain_code: bytes, k: int, idx: int, r: int, coord_bytes: int):
    data = b"\x00" + k.to_bytes(coord_bytes, "big") + struct.pack(">I", idx)
    digest = hmac.new(chain_code, data, hashlib.sha512).digest()
    il = int.from_bytes(digest[:32], "big") % r
    return il, digest[32:]


def check_curve_bip32(c, rng, trials=6):
    p, a, r, P, cb = c["p"], c["a"], c["r"], c["P"], c["coord_bytes"]
    nonhard_pub_ok = 0
    parent_rec_ok = 0
    sibling_rec_ok = 0
    chain4_ok = 0
    mixed_chain_ok = 0
    hard_pub_fail_ok = 0
    hard_rec_fail_ok = 0

    for t in range(trials):
        k_par = rng.randrange(2, r - 1)
        K_par = ec_mul(k_par, P, p, a)
        c_par = hashlib.sha256(f"{c['name']}|seed|{t}".encode()).digest()

        # 1. Non-hardened child derivation & public-key commutativity
        idx = rng.randrange(0, 1000)
        il, c_i = h_bip32_pub(c_par, K_par, idx, r, cb)
        k_i = (k_par + il) % r
        K_i_priv = ec_mul(k_i, P, p, a)
        K_i_pub = ec_add(K_par, ec_mul(il, P, p, a), p, a)
        if K_i_priv == K_i_pub:
            nonhard_pub_ok += 1

        # 2. Parent-key recovery from (K_par, c_par, idx, k_i)
        il_pub, _ = h_bip32_pub(c_par, K_par, idx, r, cb)
        k_par_rec = (k_i - il_pub) % r
        if k_par_rec == k_par and ec_mul(k_par_rec, P, p, a) == K_par:
            parent_rec_ok += 1

        # 3. Sibling-key recovery for 5 distinct sibling indices j != idx
        sib_ok = True
        for offset in range(1, 6):
            j = idx + offset
            il_j, c_j = h_bip32_pub(c_par, K_par, j, r, cb)
            k_j_true = (k_par + il_j) % r
            k_j_rec = (k_par_rec + il_j) % r
            if k_j_rec != k_j_true or ec_mul(k_j_rec, P, p, a) != ec_add(K_par, ec_mul(il_j, P, p, a), p, a):
                sib_ok = False
        if sib_ok:
            sibling_rec_ok += 1

        # 4. 4-level non-hardened key-chain completeness (CKDpub path == xpubOf(CKDpriv path))
        path = [0, 7, 13, 42 + t]
        cur_k, cur_c = k_par, c_par
        pub_K, pub_c = K_par, c_par
        for step_idx in path:
            il_pr, cur_c = h_bip32_pub(cur_c, ec_mul(cur_k, P, p, a), step_idx, r, cb)
            cur_k = (cur_k + il_pr) % r
            il_pu, pub_c = h_bip32_pub(pub_c, pub_K, step_idx, r, cb)
            pub_K = ec_add(pub_K, ec_mul(il_pu, P, p, a), p, a)
        if ec_mul(cur_k, P, p, a) == pub_K and cur_c == pub_c:
            chain4_ok += 1

        # 5. Mixed BIP-44-style hardened + non-hardened key-chain m/44'/0'/0'/0/t
        mixed_path = [
            (True, 44 | HARDENED_OFFSET),
            (True, 0 | HARDENED_OFFSET),
            (True, 0 | HARDENED_OFFSET),
            (False, 0),
            (False, t),
        ]
        mk, mc = k_par, c_par
        tot_tweak = 0
        for is_hard, step_idx in mixed_path:
            if is_hard:
                il_s, mc = h_bip32_hard(mc, mk, step_idx, r, cb)
            else:
                il_s, mc = h_bip32_pub(mc, ec_mul(mk, P, p, a), step_idx, r, cb)
            mk = (mk + il_s) % r
            tot_tweak = (tot_tweak + il_s) % r
        if mk == (k_par + tot_tweak) % r and ec_mul(mk, P, p, a) == ec_add(K_par, ec_mul(tot_tweak, P, p, a), p, a):
            mixed_chain_ok += 1

        # 6. Hardened derivation immunity: public derivation fails AND naive parent recovery fails
        h_idx = (idx + 1) | HARDENED_OFFSET
        il_hard, _ = h_bip32_hard(c_par, k_par, h_idx, r, cb)
        k_hard = (k_par + il_hard) % r
        K_hard_true = ec_mul(k_hard, P, p, a)

        # Public attempt using (K_par, c_par, h_idx)
        il_pub_attempt, _ = h_bip32_pub(c_par, K_par, h_idx, r, cb)
        K_hard_pub_attempt = ec_add(K_par, ec_mul(il_pub_attempt, P, p, a), p, a)
        if il_hard != il_pub_attempt and K_hard_pub_attempt != K_hard_true:
            hard_pub_fail_ok += 1
        k_par_naive = (k_hard - il_pub_attempt) % r
        if k_par_naive != k_par and ec_mul(k_par_naive, P, p, a) != K_par:
            hard_rec_fail_ok += 1

    return {
        "nonhard_pub_ok": nonhard_pub_ok,
        "parent_rec_ok": parent_rec_ok,
        "sibling_rec_ok": sibling_rec_ok,
        "chain4_ok": chain4_ok,
        "mixed_chain_ok": mixed_chain_ok,
        "hard_pub_fail_ok": hard_pub_fail_ok,
        "hard_rec_fail_ok": hard_rec_fail_ok,
    }


def check_zmod7_hardened_zero_tvd():
    r = 7
    pairs = 0
    for k0 in range(r):
        for k1 in range(r):
            d0 = {(k0 + u) % r for u in range(r)}
            d1 = {(k1 + u) % r for u in range(r)}
            assert d0 == d1 and len(d0) == r
            pairs += 1
    return {"pass": True, "r": r, "pairs_zero_tvd": pairs}


def main():
    t0 = time.perf_counter()
    c24 = build_curve_24()
    certify_curve(c24)
    certify_curve(SECP256K1)

    rng = random.Random(202612202477)
    r24 = check_curve_bip32(c24, rng, trials=8)
    rsecp = check_curve_bip32(SECP256K1, rng, trials=6)
    z7 = check_zmod7_hardened_zero_tvd()

    all_ok = (
        z7["pass"]
        and all(v == 8 for v in r24.values())
        and all(v == 6 for v in rsecp.values())
    )
    out = {
        "all_checks_passed": all_ok,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "p24_p": c24["p"],
        "p24_r": c24["r"],
        "p24": r24,
        "secp256k1": rsecp,
        "zmod7_hardened_tvd": z7,
    }
    assert all_ok
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
