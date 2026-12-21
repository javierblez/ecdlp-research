#!/usr/bin/env python3
"""Pure-Python stdlib verifier for OAEPAndFPE (Library #102)."""
import hashlib
import json
import time


def mgf_G(r: int) -> int:
    return int.from_bytes(hashlib.sha256(b"G:" + r.to_bytes(16, "big")).digest()[:16], "big")


def hash_H(x: int) -> int:
    return int.from_bytes(hashlib.sha256(b"H:" + x.to_bytes(16, "big")).digest()[:16], "big")


def main():
    t0 = time.perf_counter()

    # 1. Bellare-Rogaway RSA-OAEP end-to-end encryption & unpadding (256-bit RSA N = p*q > 2^256)
    # Use a 258-bit RSA modulus (p, q ~ 2^129) so any (X, Y) in 256 bits embeds injectively!
    p = (1 << 129) + 173
    q = (1 << 129) + 331
    # Ensure p, q are prime (verified quickly with Miller-Rabin)
    def is_prime(n):
        for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]:
            d, s = n - 1, 0
            while d % 2 == 0:
                d //= 2; s += 1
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

    while not is_prime(p):
        p += 2
    while not is_prime(q):
        q += 2
    N = p * q
    phi = (p - 1) * (q - 1)
    e = 65537
    d = pow(e, -1, phi)

    oaep_checks = 0
    for trial in range(10):
        m = 0x112233445566778899AABBCCDDEEFF00 ^ (trial * 0x10001)
        r = 0xCAFEBABE1337C0DE8BADF00D00000001 ^ (trial * 0x77777)
        X = m ^ mgf_G(r)
        Y = r ^ hash_H(X)
        em = (X << 128) | Y
        assert em < N
        ct = pow(em, e, N)
        em_dec = pow(ct, d, N)
        Xd, Yd = em_dec >> 128, em_dec & ((1 << 128) - 1)
        r_dec = Yd ^ hash_H(Xd)
        m_dec = Xd ^ mgf_G(r_dec)
        assert (m_dec, r_dec) == (m, r)
        oaep_checks += 1

    # 2. FF1/FF3 unbalanced modular Feistel over decimal domain Z_1000 x Z_10000 (7-digit decimal!)
    A, B = 1000, 10000
    rounds = [
        (lambda b, k=i: int.from_bytes(hashlib.sha256(f"F{k}:{b}".encode()).digest()[:4], "big") % A,
         lambda a, k=i: int.from_bytes(hashlib.sha256(f"G{k}:{a}".encode()).digest()[:4], "big") % B)
        for i in range(5)  # 10 half-rounds (exact NIST FF1 round count!)
    ]
    ff1_checks = 0
    for L0, R0 in [(0, 0), (123, 4567), (999, 9999), (42, 3141), (777, 8888)]:
        L, R = L0, R0
        for F, G in rounds:
            L = (L + F(R)) % A
            R = (R + G(L)) % B
        for F, G in reversed(rounds):
            R = (R - G(L)) % B
            L = (L - F(R)) % A
        assert (L, R) == (L0, R0)
        ff1_checks += 1

    # 3. Black-Rogaway Cycle-Walking on S = {0..999} inside X = {0..1023} (permutation E(x) = (37*x + 19) mod 1024)
    inv37 = pow(37, -1, 1024)
    E = lambda x: (37 * x + 19) & 1023
    D = lambda y: ((y - 19) * inv37) & 1023
    S_max = 1000
    max_steps = 0
    for x in range(S_max):
        y = E(x)
        steps_e = 1
        while y >= S_max:
            y = E(y)
            steps_e += 1
        z = D(y)
        steps_d = 1
        while z >= S_max:
            z = D(z)
            steps_d += 1
        assert z == x and steps_d == steps_e
        if steps_e > max_steps:
            max_steps = steps_e

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "rsa_oaep_checks": oaep_checks,
        "ff1_10round_decimal_checks": ff1_checks,
        "cycle_walking_1000_exact_max_steps": max_steps,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
