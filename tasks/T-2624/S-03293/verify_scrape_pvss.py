#!/usr/bin/env python3
"""Pure-Python stdlib verifier for SCRAPE (ACNS 2017) Dual-RS PVSS on secp256k1."""
import json
import time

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


def poly_eval(coeffs, x, mod):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % mod
    return acc


def main():
    t0 = time.perf_counter()

    # 1. Live 3-of-7 SCRAPE PVSS on secp256k1
    G = (GX_SEC, GY_SEC)
    H = ec_mul(0xABCDEF1234567890, G)
    n, t = 7, 3
    alphas = list(range(1, n + 1))

    # Barycentric weights v_i = (prod_{j != i} (alpha_i - alpha_j))^-1 mod N_SEC
    v = []
    for i in range(n):
        prod = 1
        for j in range(n):
            if i != j:
                prod = (prod * (alphas[i] - alphas[j])) % N_SEC
        v.append(pow(prod, -1, N_SEC))

    # Secret polynomial f(X) of degree t - 1 = 2
    s0 = 0x13579BDF2468ACE0112233445566778899AABBCCDDEEFF00123456789ABCDEF
    f_coeffs = [s0, 0xCAFEBABE, 0xDEADBEEF]
    shares = [poly_eval(f_coeffs, a, N_SEC) for a in alphas]
    C = [ec_mul(si, G) for si in shares]

    # Test 5 random-like dual polynomials m*(X) of degree < n - t = 4 => SCRAPE O(n) check = O!
    dual_checks = 0
    for seed in range(1, 6):
        m_coeffs = [(seed * 101 + 17 * k) % N_SEC for k in range(n - t)]
        # Scalar dual orthogonality
        scal = sum((v[i] * poly_eval(m_coeffs, alphas[i], N_SEC) * shares[i]) % N_SEC for i in range(n)) % N_SEC
        assert scal == 0
        # Group-level SCRAPE O(n) public verification: sum_i (v_i * m*(alpha_i)) * C_i == infinity!
        acc = None
        for i in range(n):
            c_i = (v[i] * poly_eval(m_coeffs, alphas[i], N_SEC)) % N_SEC
            acc = ec_add(acc, ec_mul(c_i, C[i]))
        assert acc is None
        dual_checks += 1

    # Tamper one share -> SCRAPE check MUST reject (non-infinity)!
    C_bad = list(C)
    C_bad[3] = ec_add(C_bad[3], G)
    m_test = [3, 7, 11, 19]
    acc_bad = None
    for i in range(n):
        c_i = (v[i] * poly_eval(m_test, alphas[i], N_SEC)) % N_SEC
        acc_bad = ec_add(acc_bad, ec_mul(c_i, C_bad[i]))
    assert acc_bad is not None

    # 2. Recipient encrypted shares E_i = s_i * PK_i, decryption S_i = sk_i^-1 * E_i, & 3-of-7 Lagrange recovery!
    sks = [10007 + 313 * i for i in range(n)]
    PKs = [ec_mul(sk, H) for sk in sks]
    Es = [ec_mul(shares[i], PKs[i]) for i in range(n)]
    # Subset Q = {1, 4, 6} (indices of size t = 3)
    Q = [1, 4, 6]
    Ss = [ec_mul(pow(sks[i], -1, N_SEC), Es[i]) for i in Q]
    for idx, i in enumerate(Q):
        assert Ss[idx] == ec_mul(shares[i], H)
    # Lagrange weights at 0 for Q
    rec = None
    for idx, i in enumerate(Q):
        num, den = 1, 1
        for j in Q:
            if j != i:
                num = (num * (-alphas[j])) % N_SEC
                den = (den * (alphas[i] - alphas[j])) % N_SEC
        lam_i = (num * pow(den, -1, N_SEC)) % N_SEC
        rec = ec_add(rec, ec_mul(lam_i, Ss[idx]))
    assert rec == ec_mul(s0, H)

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "pvss_n": n,
        "pvss_t": t,
        "scrape_dual_checks_passed": dual_checks,
        "tampered_share_rejected": True,
        "secp256k1_threshold_secret_recovered": True,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
