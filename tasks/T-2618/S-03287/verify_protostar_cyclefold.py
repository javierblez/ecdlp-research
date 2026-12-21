#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Protostar (ASIACRYPT 2023), Sangria, & CycleFold IVC."""
import json
import time

# secp256k1 for live CycleFold deferred EC commitment accumulation
P_SEC = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N_SEC = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX_SEC = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY_SEC = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P_SEC == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P_SEC) % P_SEC
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P_SEC) % P_SEC
    x3 = (lam * lam - x1 - x2) % P_SEC
    y3 = (lam * (x1 - x3) - y1) % P_SEC
    return (x3, y3)


def ec_mul(k, pt):
    k %= N_SEC
    res = None
    cur = pt
    while k:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def main():
    t0 = time.perf_counter()
    F = 101  # prime field for Sangria & Protostar tests

    # 1. Sangria Relaxed PLONKish Folding (20 random-like folding tests)
    qL, qR, qO, qM, qC = 3, 7, 11, 5, 13

    def sangria_gate(a, b, c, u):
        return (qM * a * b + u * (qL * a + qR * b + qO * c) + u * u * qC) % F

    def sangria_cross(a1, b1, c1, u1, a2, b2, c2, u2):
        return (
            qM * (a1 * b2 + a2 * b1)
            + u1 * (qL * a2 + qR * b2 + qO * c2)
            + u2 * (qL * a1 + qR * b1 + qO * c1)
            + 2 * u1 * u2 * qC
        ) % F

    sangria_checks = 0
    for i in range(20):
        a1, b1, c1, u1 = (i + 1) % F, (3 * i + 2) % F, (5 * i + 4) % F, (2 * i + 1) % F
        a2, b2, c2, u2 = (7 * i + 3) % F, (11 * i + 5) % F, (13 * i + 6) % F, (4 * i + 9) % F
        r = (17 * i + 19) % F
        E1 = sangria_gate(a1, b1, c1, u1)
        E2 = sangria_gate(a2, b2, c2, u2)
        T = sangria_cross(a1, b1, c1, u1, a2, b2, c2, u2)
        lhs = sangria_gate((a1 + r * a2) % F, (b1 + r * b2) % F, (c1 + r * c2) % F, (u1 + r * u2) % F)
        rhs = (E1 + r * T + r * r * E2) % F
        assert lhs == rhs
        sangria_checks += 1

    # 2. Protostar Degree-3 Homogenized Custom Gate Folding + Exhaustive Soundness Check
    c0, c1, c2, c3 = 19, 23, 29, 31

    def deg3_gate(w, u):
        return (c3 * w**3 + c2 * w**2 * u + c1 * w * u**2 + c0 * u**3) % F

    w1, u1, w2, u2 = 17, 3, 41, 5
    E1, E2 = deg3_gate(w1, u1), deg3_gate(w2, u2)
    T1 = (
        c3 * (3 * w1**2 * w2)
        + c2 * (2 * w1 * w2 * u1 + w1**2 * u2)
        + c1 * (w2 * u1**2 + 2 * w1 * u1 * u2)
        + c0 * (3 * u1**2 * u2)
    ) % F
    T2 = (
        c3 * (3 * w1 * w2**2)
        + c2 * (w2**2 * u1 + 2 * w1 * w2 * u2)
        + c1 * (2 * w2 * u1 * u2 + w1 * u2**2)
        + c0 * (3 * u1 * u2**2)
    ) % F
    for r in range(F):
        assert deg3_gate((w1 + r * w2) % F, (u1 + r * u2) % F) == (E1 + r * T1 + r**2 * T2 + r**3 * E2) % F
    # Tampered E2 -> degree-3 error polynomial vanishes on at most 3 of 101 challenges!
    E2_bad = (E2 + 1) % F
    false_accepts = sum(
        1
        for r in range(F)
        if deg3_gate((w1 + r * w2) % F, (u1 + r * u2) % F) == (E1 + r * T1 + r**2 * T2 + r**3 * E2_bad) % F
    )
    assert false_accepts <= 3

    # 3. Live 5-step CycleFold IVC Deferred Commitment Accumulation on secp256k1
    G = (GX_SEC, GY_SEC)
    Gs = [ec_mul(101 + 17 * j, G) for j in range(4)]
    H = ec_mul(99991, G)

    def cf_commit(w, b):
        acc = ec_mul(b, H)
        for wi, Gi in zip(w, Gs):
            acc = ec_add(acc, ec_mul(wi, Gi))
        return acc

    w_acc = [11, 22, 33, 44]
    b_acc = 55
    C_acc = cf_commit(w_acc, b_acc)
    for step in range(1, 6):
        r = 1000003 * step + 7
        w_s = [(step * 10 + j + 1) for j in range(4)]
        b_s = 77 * step + 3
        C_s = cf_commit(w_s, b_s)
        C_acc = ec_add(C_acc, ec_mul(r, C_s))
        w_acc = [(w_acc[j] + r * w_s[j]) % N_SEC for j in range(4)]
        b_acc = (b_acc + r * b_s) % N_SEC
    assert C_acc == cf_commit(w_acc, b_acc)

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "sangria_folds_verified": sangria_checks,
        "protostar_deg3_all_challenges_verified": F,
        "protostar_tampered_false_accepts": false_accepts,
        "cyclefold_secp256k1_ivc_steps": 5,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
