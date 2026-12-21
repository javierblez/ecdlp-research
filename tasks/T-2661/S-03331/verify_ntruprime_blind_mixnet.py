#!/usr/bin/env python3
"""Pure-Python stdlib verifier for NTRUPrimeBlindMixnet (Library #116)."""
import hashlib
import json
import time


def trinomial_mul(a, b, p_deg, q):
    """Multiply polynomials in Z_q[X] / (X^p - X - 1)."""
    out = [0] * (2 * p_deg - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] = (out[i + j] + ai * bj) % q
    # Reduce X^k -> X^(k-p+1) + X^(k-p) from top down
    for k in range(len(out) - 1, p_deg - 1, -1):
        c = out[k]
        if c:
            out[k - p_deg + 1] = (out[k - p_deg + 1] + c) % q
            out[k - p_deg] = (out[k - p_deg] + c) % q
            out[k] = 0
    return out[:p_deg]


def center(v, q):
    return [x - q if x > q // 2 else x for x in v]


def main():
    t0 = time.perf_counter()

    # 1. Streamlined NTRU Prime over Z_q[X] / (X^7 - X - 1) (p=7, q=127)
    p_deg, q = 7, 127
    # Small ternary f, g in {-1, 0, 1}
    f = [1, 0, -1, 1, 0, 0, 0]
    g = [1, -1, 0, 0, 1, 0, 0]
    # Find g_inv in F_3[X] / (X^7 - X - 1) and (3*f)_inv in F_127[X] / (X^7 - X - 1) via small search/extgcd
    # Helper: polynomial extended gcd over F_p_mod for X^7 - X - 1
    def poly_trim(a, mod):
        a = [c % mod for c in a]
        while a and a[-1] == 0:
            a.pop()
        return a

    def poly_divmod(a, b, mod):
        a = poly_trim(a, mod); b = poly_trim(b, mod)
        inv = pow(b[-1], mod - 2, mod)
        q_out = [0] * max(0, len(a) - len(b) + 1)
        while len(a) >= len(b):
            coef = (a[-1] * inv) % mod
            d = len(a) - len(b)
            q_out[d] = coef
            for i in range(len(b)):
                a[d + i] = (a[d + i] - coef * b[i]) % mod
            a = poly_trim(a, mod)
        return poly_trim(q_out, mod), a

    def poly_mul(a, b, mod):
        if not a or not b:
            return []
        out = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % mod
        return poly_trim(out, mod)

    def poly_sub(a, b, mod):
        n = max(len(a), len(b))
        return poly_trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)], mod)

    def poly_inv_mod(a, m_poly, mod):
        r0, r1 = poly_trim(m_poly, mod), poly_trim(a, mod)
        t0, t1 = [], [1]
        while r1:
            qp, r2 = poly_divmod(r0, r1, mod)
            t2 = poly_sub(t0, poly_mul(qp, t1, mod), mod)
            r0, r1, t0, t1 = r1, r2, t1, t2
        assert len(r0) == 1
        inv_c = pow(r0[0], mod - 2, mod)
        res = [(c * inv_c) % mod for c in t0]
        return res + [0] * (p_deg - len(res))

    m_poly = [-1, -1, 0, 0, 0, 0, 0, 1]  # X^7 - X - 1
    f3_q = [(3 * x) % q for x in f]
    inv_3f_q = poly_inv_mod(f3_q, m_poly, q)
    assert trinomial_mul(f3_q, inv_3f_q, p_deg, q) == [1, 0, 0, 0, 0, 0, 0]
    g_mod3 = [x % 3 for x in g]
    g_inv_3 = poly_inv_mod(g_mod3, m_poly, 3)
    assert trinomial_mul(g_mod3, g_inv_3, p_deg, 3) == [1, 0, 0, 0, 0, 0, 0]

    h = trinomial_mul([x % q for x in g], inv_3f_q, p_deg, q)
    assert trinomial_mul(h, f3_q, p_deg, q) == [x % q for x in g]
    r_msg = [1, 0, -1, 0, 1, -1, 0]
    e_rnd = [0, 1, 0, -1, 0, 0, 0]
    c = [(a + b) % q for a, b in zip(trinomial_mul(h, [x % q for x in r_msg], p_deg, q), [x % q for x in e_rnd])]
    # Decrypt: 3*f*c centered mod q -> mod 3 -> * g_inv_3 mod 3
    w_q = center(trinomial_mul(f3_q, c, p_deg, q), q)
    w_3 = [x % 3 for x in w_q]
    r_rec_3 = trinomial_mul(g_inv_3, w_3, p_deg, 3)
    r_rec = [x - 3 if x == 2 else x for x in r_rec_3]
    assert r_rec == r_msg

    # 2. 5-hop ElGamal re-randomizable mixnet mod p_eg = 2039
    p_eg, q_eg = 2039, 1019
    g_eg = pow(2, 2, p_eg)
    x_eg = 317
    h_eg = pow(g_eg, x_eg, p_eg)
    m_eg = pow(g_eg, 555, p_eg)
    r0 = 123
    c1, c2 = pow(g_eg, r0, p_eg), (m_eg * pow(h_eg, r0, p_eg)) % p_eg
    for s_hop in [11, 29, 43, 67, 89]:
        c1 = (c1 * pow(g_eg, s_hop, p_eg)) % p_eg
        c2 = (c2 * pow(h_eg, s_hop, p_eg)) % p_eg
    m_dec = (c2 * pow(pow(c1, x_eg, p_eg), p_eg - 2, p_eg)) % p_eg
    assert m_dec == m_eg

    # 3. Blind Schnorr signature sign/unblind/verify
    sk_bs = 419
    Y_bs = pow(g_eg, sk_bs, p_eg)
    k_bs = 271
    R_bs = pow(g_eg, k_bs, p_eg)
    alpha, beta = 83, 197
    R_blind = (R_bs * pow(g_eg, alpha, p_eg) * pow(Y_bs, beta, p_eg)) % p_eg
    c_blind = int.from_bytes(hashlib.sha256(f"bs:{R_blind}:msg".encode()).digest()[:8], "big") % q_eg
    c_send = (c_blind + beta) % q_eg
    s_sign = (k_bs + c_send * sk_bs) % q_eg
    s_unblind = (s_sign + alpha) % q_eg
    assert pow(g_eg, s_unblind, p_eg) == (R_blind * pow(Y_bs, c_blind, p_eg)) % p_eg

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "ntru_prime_p7_q127_recovered": True,
        "elgamal_5hop_mixnet_ok": True,
        "blind_schnorr_verified": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
