#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for PaillierAndLindell2PECDSA.lean (Library #48)."""
import json
import math
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(start: int) -> int:
    n = start | 1
    while not is_prime(n):
        n += 2
    return n


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R, A = None, P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R


def check_paillier_and_lindell_secp256k1():
    # Generate 1024-bit Paillier modulus N = p_pa * q_pa (> r_secp^3 ~ 768 bits for overflow-free Lindell 2P-ECDSA!)
    p_pa = next_prime((1 << 512) + 0x123456789ABCDEF)
    q_pa = next_prime((1 << 512) + 0x987654321FEDCBA)
    N = p_pa * q_pa
    N2 = N * N
    lam = math.lcm(p_pa - 1, q_pa - 1)
    mu = pow(lam, -1, N)

    def enc(m, r_rand):
        return (pow(1 + N, m, N2) * pow(r_rand, N, N2)) % N2

    def dec(c):
        u = pow(c, lam, N2)
        assert (u - 1) % N == 0
        return (((u - 1) // N) * mu) % N

    # 1. Verify Paillier decryption, additive hom, scalar-mul hom, and re-randomization
    m1, m2, k_sc = 1234567890123456789, 9876543210987654321, 777
    r1, r2, r3 = 314159265358979, 271828182845904, 161803398874989
    c1, c2 = enc(m1, r1), enc(m2, r2)
    assert dec(c1) == m1 and dec(c2) == m2
    assert dec((c1 * c2) % N2) == (m1 + m2) % N
    assert dec(pow(c1, k_sc, N2)) == (k_sc * m1) % N
    assert dec((c1 * pow(r3, N, N2)) % N2) == m1

    # 2. Live Lindell (CRYPTO 2017) 2-Party Threshold ECDSA on secp256k1!
    p = (1 << 256) - (1 << 32) - 977
    r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    assert N > r**3 + r**2

    sigs_verified = 0
    for idx in range(1, 9):
        x1 = (idx * 0x13579BDF2468ACE113579BDF2468ACE1 + 5) % r
        x2 = (idx * 0x2468ACE113579BDF2468ACE113579BDF + 11) % r
        Q = ec_mul((x1 * x2) % r, G, p)
        c_key = enc(x1, r1 + idx)
        # Nonce exchange
        k1 = (idx * 0x9E3779B97F4A7C15 + 101) % r
        k2 = (idx * 0xBF58476D1CE4E5B9 + 211) % r
        R1 = ec_mul(k1, G, p)
        R = ec_mul(k2, R1, p)
        assert R == ec_mul((k1 * k2) % r, G, p)
        r_sig = R[0] % r
        h = (idx * 0xDEADBEEFCAFEBABE1234567890ABCDEF + 7) % r
        k2_inv = pow(k2, -1, r)
        rho = idx * 0x10203040506070809
        # P2 homomorphic step (no wraparound since M < r^3 + r^2 < N!)
        m_lin = (k2_inv * h + rho * r)
        sc = (k2_inv * r_sig * x2) % r
        M_raw = m_lin + sc * x1
        assert M_raw < N
        c3 = (enc(m_lin, r2 + idx) * pow(c_key, sc, N2)) % N2
        # P1 decrypts and finishes
        dec_raw = dec(c3)
        assert dec_raw == M_raw
        s_prime = dec_raw % r
        s = (pow(k1, -1, r) * s_prime) % r
        assert s != 0
        # Standard ECDSA verification: [s^-1 * h]G + [s^-1 * r_sig]Q == R!
        s_inv = pow(s, -1, r)
        R_ver = ec_add(ec_mul((s_inv * h) % r, G, p), ec_mul((s_inv * r_sig) % r, Q, p), p)
        assert R_ver == R
        sigs_verified += 1
    return {"paillier_N_bits": N.bit_length(), "lindell_secp256k1_sigs": sigs_verified, "passed": True}


def main():
    t0 = time.perf_counter()
    res = check_paillier_and_lindell_secp256k1()
    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "paillier_lindell": res,
        "elapsed_s": elapsed,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
    }))


if __name__ == "__main__":
    main()
