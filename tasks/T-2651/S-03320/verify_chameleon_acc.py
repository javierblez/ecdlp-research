#!/usr/bin/env python3
"""Pure-Python stdlib verifier for ChameleonAndRSAAccumulator (Library #106)."""
import json
import math
import time


def egcd(a, b):
    if b == 0:
        return a, 1, 0
    g, x1, y1 = egcd(b, a % b)
    return g, y1, x1 - (a // b) * y1


def main():
    t0 = time.perf_counter()

    # 1. Krawczyk-Rabin Discrete-Log Chameleon Hash over prime-order subgroup (p = 2003, q = 1001? Use p=2039, q=1019 prime!)
    p_grp, q_grp = 2039, 1019
    assert p_grp == 2 * q_grp + 1
    g_dl = pow(2, 2, p_grp)  # order q_grp = 1019
    assert pow(g_dl, q_grp, p_grp) == 1 and g_dl != 1
    sk_x = 437
    pk_y = pow(g_dl, sk_x, p_grp)
    cham = lambda m, r: (pow(g_dl, m % q_grp, p_grp) * pow(pk_y, r % q_grp, p_grp)) % p_grp

    m1, r1, m2 = 123, 456, 789
    inv_x = pow(sk_x, q_grp - 2, q_grp)
    r2 = (r1 + (m1 - m2) * inv_x) % q_grp
    assert cham(m1, r1) == cham(m2, r2) and r1 != r2
    # Extract sk_x from collision!
    sk_extracted = ((m1 - m2) * pow((r2 - r1) % q_grp, q_grp - 2, q_grp)) % q_grp
    assert sk_extracted == sk_x

    # 2. Shamir-Tauman RSA Chameleon Hash & Benaloh-de Mare / BBF RSA Accumulator mod N = 1009 * 1013
    p, q = 1009, 1013
    N = p * q
    phi = (p - 1) * (q - 1)
    e = 65537
    d_rsa = pow(e, -1, phi)
    J = 7
    K = pow(J, d_rsa, N)
    assert pow(K, e, N) == J
    r1_rsa = 42
    m1_rsa, m2_rsa = 100, 37
    r2_rsa = (r1_rsa * pow(K, m1_rsa - m2_rsa, N)) % N
    assert (pow(J, m2_rsa, N) * pow(r2_rsa, e, N)) % N == (pow(J, m1_rsa, N) * pow(r1_rsa, e, N)) % N

    # 3. RSA Accumulator: membership, dynamic insert, Bezout non-membership, & batch membership
    g = 5
    S = [3, 5, 7, 11, 13]
    prod_S = math.prod(S)
    A = pow(g, prod_S, N)

    # Single membership witnesses for every x in S
    for x in S:
        W_x = pow(g, prod_S // x, N)
        assert pow(W_x, x, N) == A

    # Dynamic insertion of y = 17
    y = 17
    A_new = pow(A, y, N)
    assert A_new == pow(g, prod_S * y, N)
    for x in S:
        W_x_new = pow(pow(g, prod_S // x, N), y, N)
        assert pow(W_x_new, x, N) == A_new

    # Bezout non-membership witness for x_non = 19 not in S
    x_non = 19
    g_gcd, a_bez, b_bez = egcd(prod_S, x_non)
    assert g_gcd == 1 and a_bez * prod_S + b_bez * x_non == 1
    pow_signed = lambda base, exp: pow(base, exp, N) if exp >= 0 else pow(pow(base, -1, N), -exp, N)
    d_non = pow_signed(g, b_bez)
    assert (pow_signed(A, a_bez) * pow_signed(d_non, x_non)) % N == g

    # Constant-size BBF batch membership witness for T = [5, 11, 13] subset S
    T = [5, 11, 13]
    prod_T = math.prod(T)
    W_T = pow(g, prod_S // prod_T, N)
    assert pow(W_T, prod_T, N) == A

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "chameleon_dlog_extracted": sk_extracted == sk_x,
        "rsa_acc_membership_and_batch_ok": True,
        "rsa_acc_bezout_nonmembership_ok": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
