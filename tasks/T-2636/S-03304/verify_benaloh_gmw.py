#!/usr/bin/env python3
"""Pure-Python stdlib verifier for BenalohAndGMWMPC (Library #91)."""
import json
import math
import time


def main():
    t0 = time.perf_counter()

    # 1. Benaloh Higher-Residuosity HE: p = 109 (r = 9 | p-1 = 108, gcd(9, 12) = 3 -> pick r = 3, p = 103!)
    # Better: p = 101 (p-1 = 100), r = 5? gcd(5, 20) = 5. Need gcd(r, (p-1)/r) = 1 and gcd(r, q-1) = 1!
    # Pick r = 7, p = 71 (p-1 = 70 = 7*10, gcd(7, 10) = 1), q = 67 (q-1 = 66, gcd(7, 66) = 1)!
    r, p, q = 7, 71, 67
    N = p * q
    phi = (p - 1) * (q - 1)
    assert phi % r == 0
    e = phi // r
    assert math.gcd(r, (p - 1) // r) == 1 and math.gcd(r, q - 1) == 1

    # Find base y in (Z/NZ)* with y^e != 1 mod N
    y = None
    for cand in range(2, N):
        if math.gcd(cand, N) == 1 and pow(cand, e, N) != 1:
            y = cand
            break
    assert y is not None
    g = pow(y, e, N)
    assert pow(g, r, N) == 1
    assert all(pow(g, d, N) != 1 for d in range(1, r))
    dlog = {pow(g, m, N): m for m in range(r)}

    def enc(m, u):
        return (pow(y, m, N) * pow(u, r, N)) % N

    def dec(c):
        return dlog[pow(c, e, N)]

    # Test encryption/decryption + additive & scalar homomorphisms across all m1, m2 in 0..r-1
    benaloh_checks = 0
    for m1 in range(r):
        for m2 in range(r):
            u1 = 13 + 2 * m1
            u2 = 29 + 2 * m2
            if math.gcd(u1, N) != 1:
                u1 = 19
            if math.gcd(u2, N) != 1:
                u2 = 31
            c1, c2 = enc(m1, u1), enc(m2, u2)
            assert dec(c1) == m1
            assert dec((c1 * c2) % N) == (m1 + m2) % r
            assert dec(pow(c1, 3, N)) == (3 * m1) % r
            benaloh_checks += 1

    # 2. GMW 2-party OT AND gate (exhaustive over all 32 inputs)
    gmw_2p_checks = 0
    for bits in range(32):
        xA, xB, yA, yB, rA = [(bits >> i) & 1 for i in range(5)]
        T = [[rA ^ ((xA ^ bx) & (yA ^ by)) for by in (0, 1)] for bx in (0, 1)]
        zA, zB = rA, T[xB][yB]
        assert (zA ^ zB) == ((xA ^ xB) & (yA ^ yB))
        gmw_2p_checks += 1

    # 3. Brassard-Crepeau-Robert 1-out-of-4 OT from three 1-out-of-2 OTs (64-bit messages)
    T4 = [[0x123456789ABCDEF0, 0xFEDCBA9876543210], [0xCAFEBABE1337BEEF, 0xDEADBEEF8BADF00D]]
    k0 = [0x1111222233334444, 0x5555666677778888]
    k1 = [0x9999AAAABBBBCCCC, 0xDDDDEEEEFFFF0001]
    k2 = [0x2468ACE013579BDF, 0xFDB975310ECA8642]
    enc4 = [
        [T4[0][0] ^ k0[0] ^ k1[0], T4[0][1] ^ k0[0] ^ k1[1]],
        [T4[1][0] ^ k0[1] ^ k2[0], T4[1][1] ^ k0[1] ^ k2[1]],
    ]
    for s0 in (0, 1):
        for s1 in (0, 1):
            r0, r1, r2 = k0[s0], k1[s1], k2[s1]
            rec = enc4[s0][s1] ^ r0 ^ (r2 if s0 else r1)
            assert rec == T4[s0][s1]

    # 4. General 5-party GMW AND via pairwise OT cross-term shares
    n = 5
    xs = [1, 0, 1, 1, 0]
    ys = [0, 1, 1, 1, 0]
    u = [[0] * n for _ in range(n)]
    v = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            r_ij = (i * 3 + j) & 1
            u[i][j] = r_ij
            v[i][j] = r_ij ^ ((xs[i] & ys[j]) ^ (xs[j] & ys[i]))
    z = [0] * n
    for i in range(n):
        z[i] = (xs[i] & ys[i])
        for j in range(i + 1, n):
            z[i] ^= u[i][j]
        for j in range(i):
            z[i] ^= v[j][i]
    assert (sum(z) % 2) == ((sum(xs) % 2) & (sum(ys) % 2))

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "benaloh_r": r,
        "benaloh_homomorphic_checks": benaloh_checks,
        "gmw_2p_exhaustive": gmw_2p_checks,
        "ot14_and_5party_gmw_ok": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
