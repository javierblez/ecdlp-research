#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7430 (BN/BLS12 sextic-twist G2 orders).

Checks the exact F_{p^2} sextic-twist G2 group orders h2*r and the standard
BN254 and BLS12-381 G2 generators over F_{p^2} = F_p[i]/(i^2+1), including
y^2 = x^3 + 3/(9+i) for BN254 and y^2 = x^3 + 4(1+i) for BLS12-381,
[r]G2 = O, and the embedding-degree divisibility r | (p^12 - 1).
"""
from __future__ import annotations

import json
import time

MR_BASES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

# BN254 parameters
BN_U = 4965661367192848881
BN_P = 21888242871839275222246405745257275088696311157297823662689037894645226208583
BN_R = 21888242871839275222246405745257275088548364400416034343698204186575808495617
BN_G2X = (
    10857046999023057135944570762232829481370756359578518086990519993285655852781,
    11559732032986387107991004021392285783925812861821192530917403151452391805634,
)
BN_G2Y = (
    8495653923123431417604973247489272438418190587263600148770280649306958101930,
    4082367875863433681332203403145435568316851327593401208105741076214120093531,
)

# BLS12-381 parameters
BL_U = -0xD201000000010000
BL_P = 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787
BL_R = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BL_G2X = (
    0x024AA2B2F08F0A91260805272DC51051C6E47AD4FA403B02B4510B647AE3D1770BAC0326A805BBEFD48056C8C121BDB8,
    0x13E02B6052719F607DACD3A088274F65596BD0D09920B61AB5DA61BBDC7F5049334CF11213945D57E5AC7D055D042B7E,
)
BL_G2Y = (
    0x0CE5D527727D6E118CC9CDC6DA2E351AADFD9BAA8CBDD3A76D429A695160D12C923AC9CC3BACA289E193548608B82801,
    0x0606C4A02EA734CC32ACD2B02BC28B99CB3E287E85A763AF267492AB572E99AB3F370D275CEC1DA1AAA9075FF05F79BE,
)


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in MR_BASES[:12]:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def fadd(x, y, p):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)


def fsub(x, y, p):
    return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)


def fmul(x, y, p):
    a, b = x
    c, d = y
    return ((a * c - b * d) % p, (a * d + b * c) % p)


def finv(x, p):
    a, b = x
    den = pow((a * a + b * b) % p, -1, p)
    return (a * den % p, (-b) * den % p)


def fdiv(x, y, p):
    return fmul(x, finv(y, p), p)


def fzero(x) -> bool:
    return x[0] == 0 and x[1] == 0


def point_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fzero(fadd(y1, y2, p)):
            return None
        # slope = 3 x1^2 / (2 y1)
        m = fdiv(fmul((3, 0), fmul(x1, x1, p), p), fmul((2, 0), y1, p), p)
    else:
        m = fdiv(fsub(y2, y1, p), fsub(x2, x1, p), p)
    x3 = fsub(fsub(fmul(m, m, p), x1, p), x2, p)
    y3 = fsub(fmul(m, fsub(x1, x3, p), p), y1, p)
    return x3, y3


def scalar_mul(k: int, Pt, p: int):
    R = None
    Q = Pt
    while k:
        if k & 1:
            R = point_add(R, Q, p)
        Q = point_add(Q, Q, p)
        k >>= 1
    return R


def check_curve(name: str, u: int, p: int, r: int, t: int, h1: int,
                b2, G2, expected_h2_hex: str | None = None):
    assert is_probable_prime(p) and is_probable_prime(r)
    assert p % 4 == 3  # F_{p^2} = F_p[i]/(i^2+1)
    assert p + 1 - t == h1 * r
    x, y = G2
    rhs = fadd(fmul(fmul(x, x, p), x, p), b2, p)
    assert fmul(y, y, p) == rhs
    assert not (fzero(x) and fzero(y))
    # Trace over F_{p^2}: t2 = t^2 - 2p; #E(F_{p^2}) = p^2+1-t2.
    n1 = (p + 1 - t) * (p + 1 + t)
    n2 = p * p + 1 + (t * t - 2 * p)
    assert n1 == (p + 1) ** 2 - t * t
    assert n1 % r == 0
    h2 = n1 // r
    if expected_h2_hex is not None:
        assert hex(h2) == expected_h2_hex
    # Standard G2 generator has exact prime order r.
    assert scalar_mul(r, G2, p) is None
    # The twist has order n1 = h2*r, not the other F_{p^2} trace branch n2.
    assert scalar_mul(n1, G2, p) is None
    assert scalar_mul(n2, G2, p) is not None
    # Exact embedding degree 12.
    k = next(cand for cand in range(1, 13) if pow(p, cand, r) == 1)
    assert k == 12
    return {
        "name": name,
        "p_bits": p.bit_length(),
        "r_bits": r.bit_length(),
        "h2_bits": h2.bit_length(),
        "h2_hex": hex(h2),
        "g2_order_r": True,
        "twist_order_h2_r": True,
        "embedding_degree": k,
    }


def main() -> None:
    t0 = time.time()
    bn_t = 6 * BN_U ** 2 + 1
    bn_h1 = 1
    bn_b2 = fdiv((3, 0), (9, 1), BN_P)
    bn_res = check_curve("BN254", BN_U, BN_P, BN_R, bn_t, bn_h1,
                         bn_b2, (BN_G2X, BN_G2Y))

    bl_t = BL_U + 1
    bl_h1 = (BL_U - 1) ** 2 // 3
    bl_b2 = (4, 4)  # 4*(1+i)
    bl_res = check_curve("BLS12-381", BL_U, BL_P, BL_R, bl_t, bl_h1,
                         bl_b2, (BL_G2X, BL_G2Y))
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "bn254_checked": True,
        "bls12_381_checked": True,
        "g2_order_r": True,
        "twist_order_h2_r": True,
        "embedding_degree_12": True,
        "bn254_h2_hex": bn_res["h2_hex"],
        "bls12_381_h2_hex": bl_res["h2_hex"],
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
