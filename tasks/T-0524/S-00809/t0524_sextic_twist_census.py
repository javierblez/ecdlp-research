#!/usr/bin/env python3
"""
Exact verification for Task T-0524 (Direction D-02):
Simultaneous length 1..6 Frobenius-orbit census across all six sextic twists
of y^2 = x^3 + b (p = 1 mod 3), including secp256k1 and direct extension-field
verification over F_{p^d}.

Pure Python stdlib only, deterministic, no external dependencies.
Prints a human-readable summary followed by a compact single-line JSON object
on the final stdout line.
"""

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
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_3(p: int):
    r0 = tonelli_shanks((-3) % p, p)
    if r0 % 2 == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    B = math.isqrt(rem // 3)
    assert b * b + 3 * B * B == 4 * p
    return b, B


# Eisenstein arithmetic in Z[omega], omega^2 + omega + 1 = 0
# Trace Tr(a + b*omega) = 2*a - b, Norm N(a + b*omega) = a^2 - a*b + b^2.
# Primitive 6th root of unity zeta_6 = 1 + omega (satisfies zeta_6^2 - zeta_6 + 1 = 0).

def e_mul(z1, z2):
    a, b = z1
    c, d = z2
    return (a * c - b * d, a * d + b * c - b * d)


def e_pow(z, e: int):
    res = (1, 0)
    base = z
    while e > 0:
        if e & 1:
            res = e_mul(res, base)
        base = e_mul(base, base)
        e >>= 1
    return res


def e_tr(z) -> int:
    return 2 * z[0] - z[1]


def e_norm(z) -> int:
    return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]


def sextic_twist_orbits_from_pi(pi0, p: int):
    """
    Given pi0 in Z[omega] with N(pi0) = p, compute exact N_d and Frobenius-orbit counts
    O_d for d = 1..6 across all six sextic twists pi_m = zeta_6^m * pi0 (m = 0..5).
    Also cross-check against the Weil zeta-function recurrence T_{k+2} = t*T_{k+1} - p*T_k.
    """
    zeta6 = (1, 1)  # 1 + omega
    twists = []
    for m in range(6):
        pi_m = e_mul(e_pow(zeta6, m), pi0)
        assert e_norm(pi_m) == p
        t1 = e_tr(pi_m)
        # Compute N_d from pi_m^d
        N = {}
        T_rec = {0: 2, 1: t1}
        for d in range(2, 7):
            T_rec[d] = t1 * T_rec[d - 1] - p * T_rec[d - 2]
        for d in range(1, 7):
            Td = e_tr(e_pow(pi_m, d))
            assert Td == T_rec[d]
            N[d] = p ** d + 1 - Td
        # Exact Mobius inversion for O_1 .. O_6
        O = {
            1: N[1],
            2: (N[2] - N[1]) // 2,
            3: (N[3] - N[1]) // 3,
            4: (N[4] - N[2]) // 4,
            5: (N[5] - N[1]) // 5,
            6: (N[6] - N[3] - N[2] + N[1]) // 6,
        }
        assert (N[2] - N[1]) % 2 == 0
        assert (N[3] - N[1]) % 3 == 0
        assert (N[4] - N[2]) % 4 == 0
        assert (N[5] - N[1]) % 5 == 0
        assert (N[6] - N[3] - N[2] + N[1]) % 6 == 0
        assert all(v >= 0 for v in O.values())
        twists.append({"m": m, "t1": t1, "N": N, "O": O})

    # Verify exact 6-twist identities:
    # - All 6 twists share identical N_6
    assert len({tw["N"][6] for tw in twists}) == 1
    # - Cubic-twist triples (m=0,2,4) and (m=1,3,5) share N_3
    assert twists[0]["N"][3] == twists[2]["N"][3] == twists[4]["N"][3]
    assert twists[1]["N"][3] == twists[3]["N"][3] == twists[5]["N"][3]
    # - Quadratic-twist pairs (m, m+3) share N_2 and N_4
    for m in range(3):
        assert twists[m]["N"][2] == twists[m + 3]["N"][2]
        assert twists[m]["N"][4] == twists[m + 3]["N"][4]
    return twists


def primitive_root(p: int) -> int:
    # Factor p - 1
    facs = set()
    n = p - 1
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs.add(d)
            n //= d
        d += 1
    if n > 1:
        facs.add(n)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in facs):
            return g
    raise RuntimeError("No primitive root")


def count_points_fp(b: int, p: int) -> int:
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def count_points_fp2(b: int, p: int, nr: int) -> int:
    """Direct point count of y^2 = x^3 + b over F_{p^2} = F_p[u]/(u^2 - nr)."""
    # Build exact square count lookup in F_{p^2}
    sq = {}
    for a0 in range(p):
        for a1 in range(p):
            c0 = (a0 * a0 + nr * a1 * a1) % p
            c1 = (2 * a0 * a1) % p
            sq[(c0, c1)] = sq.get((c0, c1), 0) + 1
    cnt = 1
    for x0 in range(p):
        for x1 in range(p):
            # (x0 + x1*u)^3 = (x0^3 + 3*x0*x1^2*nr) + (3*x0^2*x1 + x1^3*nr)*u
            c0 = (x0 * x0 * x0 + 3 * x0 * x1 * x1 * nr + b) % p
            c1 = (3 * x0 * x0 * x1 + x1 * x1 * x1 * nr) % p
            cnt += sq.get((c0, c1), 0)
    return cnt


def count_points_fp3(b: int, p: int, c_nr: int) -> int:
    """Direct point count of y^2 = x^3 + b over F_{p^3} = F_p[u]/(u^3 - c_nr)."""
    # Exact square count lookup in F_{p^3}
    sq = {}
    for a0 in range(p):
        for a1 in range(p):
            for a2 in range(p):
                c0 = (a0 * a0 + 2 * a1 * a2 * c_nr) % p
                c1 = (2 * a0 * a1 + a2 * a2 * c_nr) % p
                c2 = (2 * a0 * a2 + a1 * a1) % p
                key = (c0, c1, c2)
                sq[key] = sq.get(key, 0) + 1
    cnt = 1
    for x0 in range(p):
        for x1 in range(p):
            for x2 in range(p):
                # (x0 + x1*u + x2*u^2)^3 mod (u^3 - c_nr)
                # Using (x0 + x1*u + x2*u^2)^2 first
                s0 = (x0 * x0 + 2 * x1 * x2 * c_nr) % p
                s1 = (2 * x0 * x1 + x2 * x2 * c_nr) % p
                s2 = (2 * x0 * x2 + x1 * x1) % p
                c0 = (s0 * x0 + (s1 * x2 + s2 * x1) * c_nr + b) % p
                c1 = (s0 * x1 + s1 * x0 + s2 * x2 * c_nr) % p
                c2 = (s0 * x2 + s1 * x1 + s2 * x0) % p
                cnt += sq.get((c0, c1, c2), 0)
    return cnt


def count_points_fp4_tower(b: int, p: int, nr: int, g0: int, g1: int) -> int:
    """
    Direct point count of y^2 = x^3 + b over F_{p^4} = F_{p^2}[v]/(v^2 - (g0 + g1*u)),
    where F_{p^2} = F_p[u]/(u^2 - nr) and (g0 + g1*u) has non-square norm g0^2 - nr*g1^2 mod p.
    """
    def f2_mul(a, c):
        return ((a[0] * c[0] + nr * a[1] * c[1]) % p, (a[0] * c[1] + a[1] * c[0]) % p)

    def f2_add(a, c):
        return ((a[0] + c[0]) % p, (a[1] + c[1]) % p)

    gamma = (g0, g1)
    # Enumerate all p^4 elements ((a0,a1), (b0,b1)) and count exact squares
    f2_elems = [(x, y) for x in range(p) for y in range(p)]
    sq = {}
    for A in f2_elems:
        A2 = f2_mul(A, A)
        for B in f2_elems:
            B2g = f2_mul(f2_mul(B, B), gamma)
            c0 = f2_add(A2, B2g)
            AB = f2_mul(A, B)
            c1 = ((2 * AB[0]) % p, (2 * AB[1]) % p)
            key = (c0[0], c0[1], c1[0], c1[1])
            sq[key] = sq.get(key, 0) + 1
    assert len(sq) == (p ** 4 + 1) // 2  # Certifies F_{p^4} is an exact field!

    cnt = 1
    for A in f2_elems:
        A2 = f2_mul(A, A)
        A3 = f2_mul(A2, A)
        for B in f2_elems:
            B2 = f2_mul(B, B)
            B2g = f2_mul(B2, gamma)
            # (A + B*v)^3 = (A^3 + 3*A*B^2*gamma) + (3*A^2*B + B^3*gamma)*v
            t0 = f2_mul(A, B2g)
            c0 = ((A3[0] + 3 * t0[0] + b) % p, (A3[1] + 3 * t0[1]) % p)
            t1 = f2_mul(A2, B)
            t2 = f2_mul(B, B2g)
            c1 = ((3 * t1[0] + t2[0]) % p, (3 * t1[1] + t2[1]) % p)
            cnt += sq.get((c0[0], c0[1], c1[0], c1[1]), 0)
    return cnt


def main():
    t0 = time.time()

    # ------------------------------------------------------------------
    # 1. Exact secp256k1 + all 5 sextic twists (d = 1..6)
    # ------------------------------------------------------------------
    p256 = (1 << 256) - (1 << 32) - 977
    r256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    t256 = p256 + 1 - r256
    rem256 = 4 * p256 - t256 * t256
    assert rem256 % 3 == 0
    f256 = math.isqrt(rem256 // 3)
    assert 3 * f256 * f256 == rem256
    # pi0 = (t256 + f256*sqrt(-3))/2 = (t256 + f256)/2 + f256*omega
    assert (t256 + f256) % 2 == 0
    pi256 = ((t256 + f256) // 2, f256)
    assert e_norm(pi256) == p256 and e_tr(pi256) == t256
    secp_twists = sextic_twist_orbits_from_pi(pi256, p256)
    assert secp_twists[0]["O"][1] == r256

    # ------------------------------------------------------------------
    # 2. Direct extension-field verification across 6 toy j = 0 primes
    #    p in {7, 13, 19, 31, 37, 43} (all 6 twists each = 36 curves!)
    # ------------------------------------------------------------------
    toy_primes = [7, 13, 19, 31, 37, 43]
    direct_checks = 0
    fp4_direct_checks = 0
    mismatches = 0

    for p in toy_primes:
        g = primitive_root(p)
        A, B = cornacchia_3(p)
        # Base pi0 from A, B
        if (A + B) % 2 != 0:
            A, B = -A, B
        pi0 = ((A + B) // 2, B)
        assert e_norm(pi0) == p
        twists = sextic_twist_orbits_from_pi(pi0, p)

        # Match each of the 6 twists y^2 = x^3 + g^j (j = 0..5) to its exact pi_m
        # by direct F_p point count, then verify F_{p^2}, F_{p^3} (all 6 primes) and F_{p^4} (p=7, 13)
        by_N1 = {tw["N"][1]: tw for tw in twists}
        assert len(by_N1) == 6
        for j in range(6):
            b = pow(g, j, p)
            n1 = count_points_fp(b, p)
            tw = by_N1[n1]
            direct_checks += 1

            n2 = count_points_fp2(b, p, g)
            if n2 != tw["N"][2]:
                mismatches += 1
            direct_checks += 1

            if p <= 31:
                n3 = count_points_fp3(b, p, g)
                if n3 != tw["N"][3]:
                    mismatches += 1
                direct_checks += 1

            if p in (7, 13):
                # Find (g0, g1) with non-square norm g0^2 - g*g1^2 mod p
                g0, g1 = next(
                    (x0, x1) for x0 in range(p) for x1 in range(1, p)
                    if pow((x0 * x0 - g * x1 * x1) % p, (p - 1) // 2, p) == p - 1
                )
                n4 = count_points_fp4_tower(b, p, g, g0, g1)
                if n4 != tw["N"][4]:
                    mismatches += 1
                fp4_direct_checks += 1
                direct_checks += 1

    elapsed = round(time.time() - t0, 3)
    print(f"T-0524 Sextic-Twist Frobenius-Orbit Census (d=1..6) Verification ({elapsed}s)")
    print(f"  secp256k1 (m=0): O_1 = {secp_twists[0]['O'][1]}")
    print(f"  secp256k1 6 twists: N_6 identical across all 6 twists = {len({tw['N'][6] for tw in secp_twists}) == 1}")
    print(f"  Toy primes verified: {toy_primes} (36 twists total, {direct_checks} direct F_{{p^d}} point-count checks incl. {fp4_direct_checks} F_{{p^4}} checks, mismatches={mismatches})")

    out = {
        "ok": mismatches == 0 and len(secp_twists) == 6 and fp4_direct_checks == 12,
        "secp256k1_twists_computed": len(secp_twists),
        "secp256k1_O1_matches_r": secp_twists[0]["O"][1] == r256,
        "secp256k1_N6_all_equal": len({tw["N"][6] for tw in secp_twists}) == 1,
        "toy_primes_checked": len(toy_primes),
        "direct_extension_checks": direct_checks,
        "fp4_direct_checks": fp4_direct_checks,
        "mismatches": mismatches,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
