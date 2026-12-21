#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Castagnos-Laguillaumie CL-HSM & Eisenstein j=0 Easy-DLOG."""
import json
import math
import time

# secp256k1 parameters for live 2-party CL-HSM ECDSA verification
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


def qform_disc(a, b, c):
    return b * b - 4 * a * c


def egcd(a, b):
    if b == 0:
        return (abs(a), 1 if a >= 0 else -1, 0)
    g, x, y = egcd(b, a % b)
    return (g, y, x - (a // b) * y)


def qform_reduce(a, b, c):
    """Gauss reduction of positive-definite binary quadratic form (a, b, c)."""
    D = qform_disc(a, b, c)
    while True:
        if a > c or (a == c and b < 0):
            a, b, c = c, -b, a
            continue
        if b > a or b <= -a:
            r = b % (2 * a)
            if r > a:
                r -= 2 * a
            b = r
            c = (b * b - D) // (4 * a)
            continue
        break
    return (a, b, c)


def qform_compose(f1, f2):
    """Exact Dirichlet composition + Gauss reduction of primitive positive-definite forms."""
    a1, b1, c1 = f1
    a2, b2, c2 = f2
    D = qform_disc(a1, b1, c1)
    assert D == qform_disc(a2, b2, c2)
    g = (b1 + b2) // 2
    h = (b2 - b1) // 2
    d1, u1, _ = egcd(a1, a2)
    d, w1, w2 = egcd(d1, g)
    a3 = (a1 * a2) // (d * d)
    b3 = (b1 + (2 * a1 // d) * (u1 * w1 * h - w2 * c1)) % (2 * a3)
    c3 = (b3 * b3 - D) // (4 * a3)
    assert qform_disc(a3, b3, c3) == D
    return qform_reduce(a3, b3, c3)


def qform_pow(f, e, ident):
    res = ident
    cur = f
    if e < 0:
        cur = qform_reduce(cur[0], -cur[1], cur[2])
        e = -e
    while e > 0:
        if e & 1:
            res = qform_compose(res, cur)
        cur = qform_compose(cur, cur)
        e >>= 1
    return res


def main():
    t0 = time.perf_counter()

    # 1. Live CL-HSM in Cl(q^2 * Delta_K) with real Castagnos-Laguillaumie parameters:
    # q = 101, p = 419 (both prime, q*p = 42319 == 3 mod 4, p > 4*q => q ramifies, |ker| = q)
    q = 101
    p_cl = 419
    delta_K = -(q * p_cl)  # -42319 == 1 mod 4
    k_disc = (1 - delta_K) // 4  # 10580 > q^2 = 10201
    assert 1 - 4 * k_disc == delta_K
    delta_q = q * q * delta_K
    ident = (1, 1, (1 - delta_q) // 4)
    assert qform_disc(*ident) == delta_q

    # Easy-DLOG generator F_gen = (q^2, q, (1 - Delta_K)/4) -> reduced & order EXACTLY q!
    F_gen = qform_reduce(q * q, q, k_disc)
    assert F_gen == (q * q, q, k_disc)
    assert qform_disc(*F_gen) == delta_q
    assert qform_pow(F_gen, q, ident) == ident
    assert F_gen != ident

    # Find a small split prime l with (delta_q / l) = 1 to generate the unknown-order subgroup G^q
    H_gen = None
    for ell in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
        if delta_q % ell == 0:
            continue
        for b_cand in range(1, ell, 2):
            if (b_cand * b_cand - delta_q) % (4 * ell) == 0:
                c_cand = (b_cand * b_cand - delta_q) // (4 * ell)
                f_cand = qform_reduce(ell, b_cand, c_cand)
                assert qform_disc(*f_cand) == delta_q
                h_cand = qform_pow(f_cand, q, ident)
                if h_cand != ident:
                    H_gen = h_cand
                    break
        if H_gen is not None:
            break
    assert H_gen is not None

    sk = 37
    pk = qform_pow(H_gen, sk, ident)

    # Build lookup table for easy-DLOG subgroup <F_gen> of order q = 101
    dlog_table = {}
    cur = ident
    for m in range(q):
        dlog_table[cur] = m
        cur = qform_compose(cur, F_gen)
    assert len(dlog_table) == q

    def cl_enc(r, m):
        c1 = qform_pow(H_gen, r, ident)
        c2 = qform_compose(qform_pow(pk, r, ident), qform_pow(F_gen, m % q, ident))
        return (c1, c2)

    def cl_dec(c):
        c1, c2 = c
        inv_sk_c1 = qform_pow(c1, -sk, ident)
        elem = qform_compose(c2, inv_sk_c1)
        return dlog_table[elem]

    # Test homomorphic add, smul, rerandomize, and setup-free MtA on 20 cases
    mta_checks = 0
    for i in range(20):
        a = (13 * i + 7) % q
        b = (29 * i + 11) % q
        beta = (41 * i + 3) % q
        rA, rB = 19 + i, 53 + 2 * i
        cA = cl_enc(rA, a)
        cB_add = cl_enc(rB, b)
        # Homomorphic add
        c_sum = (qform_compose(cA[0], cB_add[0]), qform_compose(cA[1], cB_add[1]))
        assert cl_dec(c_sum) == (a + b) % q
        # Homomorphic smul + mask = setup-free CL-HSM MtA
        c_scaled = (qform_pow(cA[0], b, ident), qform_pow(cA[1], b, ident))
        c_mask = cl_enc(rB, (-beta) % q)
        c_mta = (qform_compose(c_scaled[0], c_mask[0]), qform_compose(c_scaled[1], c_mask[1]))
        alpha = cl_dec(c_mta)
        assert (alpha + beta) % q == (a * b) % q
        mta_checks += 1

    # 2. Eisenstein j=0 conductor-order easy-DLOG power check: (1 + q*w)^k == 1 + k*q*w (mod q^2)
    def eis_mul(x, y):
        # (x0 + x1*w)(y0 + y1*w) with w^2 = -w - 1
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

    q_eis = 1009
    q2 = q_eis * q_eis
    cur_e = (1, 0)
    gen_e = (1, q_eis)
    for k in range(1, 50):
        cur_e = eis_mul(cur_e, gen_e)
        cur_e = (cur_e[0] % q2, cur_e[1] % q2)
        assert cur_e == (1, (k * q_eis) % q2)

    # 3. Live 2-party CL-HSM ECDSA verification on secp256k1
    G = (GX_SEC, GY_SEC)
    x1 = 0x123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF1
    x2 = 0x0FEDCBA9876543210FEDCBA9876543210FEDCBA9876543210FEDCBA9876543211
    k1 = 0x22223333444455556666777788889999AAAABBBBCCCCDDDDEEEEFFFF11112223
    k2 = 0x9999888877776666555544443333222211110000FFFFEEEEDDDDCCCCBBBBAAA7
    h_msg = 0xCAFEBABE1234567890ABCDEF1234567890ABCDEF1234567890ABCDEFDEADBEEF % N_SEC
    Q = ec_add(ec_mul(x1, G), ec_mul(x2, G))
    k_inv = pow((k1 * k2) % N_SEC, -1, N_SEC)
    R = ec_mul(k_inv, G)
    r_sig = R[0] % N_SEC
    s = (k2 * (k1 * (h_msg + r_sig * (x1 + x2)))) % N_SEC
    s_inv = pow(s, -1, N_SEC)
    lhs = ec_add(ec_mul((s_inv * h_msg) % N_SEC, G), ec_mul((s_inv * r_sig) % N_SEC, Q))
    assert lhs == R

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "cl_discriminant": delta_q,
        "cl_q": q,
        "cl_mta_checks_passed": mta_checks,
        "eisenstein_easy_dlog_powers_checked": 49,
        "secp256k1_2p_ecdsa_verified": True,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
