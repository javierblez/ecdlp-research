#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for DoryAndHyraxPCS (Library #65)."""
import json
import random
import time

# secp256k1 prime order r (for ZMod r scalar tests & concrete BilinearPairing model over ZMod r)
R = 97  # small prime order for exhaustive soundness check + concrete 256-bit Hyrax check on secp256k1!
P256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P256 == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P256)) % P256
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P256)) % P256
    x3 = (lam * lam - x1 - x2) % P256
    y3 = (lam * (x1 - x3) - y1) % P256
    return (x3, y3)


def ec_mul(k, pt):
    k %= N256
    res, cur = None, pt
    while k:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026122165)
    G = (GX, GY)

    # 1. Hyrax 4x4 matrix Pedersen row commitments & homomorphic folding on live secp256k1
    M, N = 4, 4
    Gs = [ec_mul(rng.randrange(1, N256), G) for _ in range(N)]
    H = ec_mul(rng.randrange(1, N256), G)
    U = [[rng.randrange(1, N256) for _ in range(N)] for _ in range(M)]
    blinds = [rng.randrange(1, N256) for _ in range(M)]
    qL = [rng.randrange(1, N256) for _ in range(M)]

    def ped_commit(row, bl):
        acc = ec_mul(bl, H)
        for u, g in zip(row, Gs):
            acc = ec_add(acc, ec_mul(u, g))
        return acc

    Cs = [ped_commit(U[i], blinds[i]) for i in range(M)]
    C_fold = None
    for i in range(M):
        C_fold = ec_add(C_fold, ec_mul(qL[i], Cs[i]))
    v_fold = [sum(qL[i] * U[i][j] for i in range(M)) % N256 for j in range(N)]
    b_fold = sum(qL[i] * blinds[i] for i in range(M)) % N256
    assert C_fold == ped_commit(v_fold, b_fold)

    # 2. Dory 3-round logarithmic halving (length 8 -> 4 -> 2 -> 1) over ZMod 97 bilinear pairing model
    v1 = [rng.randrange(R) for _ in range(8)]
    v2 = [rng.randrange(R) for _ in range(8)]
    ipp = lambda a, b: sum(x * y for x, y in zip(a, b)) % R
    C_cur = ipp(v1, v2)
    for _ in range(3):
        m = len(v1) // 2
        v1L, v1R = v1[:m], v1[m:]
        v2L, v2R = v2[:m], v2[m:]
        DL = ipp(v1L, v2R)
        DR = ipp(v1R, v2L)
        beta = rng.randrange(1, R)
        beta_inv = pow(beta, -1, R)
        v1 = [(beta * a + b) % R for a, b in zip(v1L, v1R)]
        v2 = [(beta_inv * a + b) % R for a, b in zip(v2L, v2R)]
        C_new = (C_cur + beta * DL + beta_inv * DR) % R
        assert ipp(v1, v2) == C_new
        C_cur = C_new
    assert len(v1) == 1 and (v1[0] * v2[0]) % R == C_cur

    # 3. Exhaustive Dory single-round soundness check over F_97* (<= 2 roots)
    eC, eL, eR = 5, 3, 7
    false_betas = sum(
        1 for beta in range(1, R)
        if (eC + beta * eL + pow(beta, -1, R) * eR) % R == 0
    )
    assert false_betas <= 2

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "hyrax_curve": "secp256k1",
        "hyrax_fold_ok": True,
        "dory_rounds": 3,
        "dory_halving_ok": True,
        "dory_false_betas": false_betas,
        "dory_soundness_max": 2,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
