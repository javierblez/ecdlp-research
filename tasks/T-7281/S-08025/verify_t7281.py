#!/usr/bin/env python3
"""Pure Python stdlib verifier for T-7281 (ECDLP.R347J0.H2).

Verifies CM cube-root equivariance of Semaev's 3rd summation polynomial
  f_3(b, beta*x_1, beta*x_2, beta*x_3) == beta * f_3(b, x_1, x_2, x_3) (mod p)
and exact integer witness identity f_3(b, w*x1, w*x2, w*x3) - w*f_3(b, x1, x2, x3) = k*p,
plus zero-locus preservation under phi(x, y) = (beta*x, y) on collinear triples
P_1 + P_2 + P_3 = O across secp256k1 and 15 certified primes p == 1 (mod 3).
"""

import json
import random
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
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


def f3_int(b: int, x1: int, x2: int, x3: int) -> int:
    return (
        (x1 - x2) ** 2 * x3 ** 2
        - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3
        + x1 ** 2 * x2 ** 2
        - 4 * b * (x1 + x2)
    )


def f3_mod(b: int, x1: int, x2: int, x3: int, p: int) -> int:
    t1 = ((x1 - x2) * (x1 - x2) % p) * (x3 * x3 % p) % p
    t2 = 2 * ((x1 * x2 % p) * ((x1 + x2) % p) + 2 * b) % p * x3 % p
    t3 = (x1 * x1 % p) * (x2 * x2 % p) % p
    t4 = 4 * b * ((x1 + x2) % p) % p
    return (t1 - t2 + t3 - t4) % p


def q4_int(x1: int, x2: int, x3: int) -> int:
    return (
        x1 * x1 * x2 * x2
        + x1 * x1 * x3 * x3
        + x2 * x2 * x3 * x3
        - 2 * x1 * x2 * x3 * (x1 + x2 + x3)
    )


def primitive_cube_roots(p: int):
    assert (p - 1) % 3 == 0
    exp = (p - 1) // 3
    g = 2
    while pow(g, exp, p) == 1:
        g += 1
    w1 = pow(g, exp, p)
    w2 = (w1 * w1) % p
    assert w1 != 1 and w2 != 1 and (w1 * w1 + w1 + 1) % p == 0
    return w1, w2


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def rand_curve_point(b: int, p: int, rng: random.Random):
    # Requires p == 3 (mod 4) so sqrt is pow(rhs, (p+1)//4, p)
    exp = (p + 1) // 4
    while True:
        x = rng.randrange(1, p)
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, exp, p)
            if (y * y) % p == rhs:
                return (x, y)


def verify_prime_field(p: int, b: int, rng: random.Random, num_triples: int = 200):
    w1, w2 = primitive_cube_roots(p)
    q1 = (w1 ** 3 - 1) // p
    assert w1 ** 3 - 1 == q1 * p

    random_equivariant = 0
    witness_exact = 0
    for _ in range(num_triples):
        x1 = rng.randrange(p)
        x2 = rng.randrange(p)
        x3 = rng.randrange(p)

        # Modular equivariance for both non-trivial cube roots w1 and w2
        lhs1 = f3_mod(b, (w1 * x1) % p, (w1 * x2) % p, (w1 * x3) % p, p)
        rhs1 = (w1 * f3_mod(b, x1, x2, x3, p)) % p
        lhs2 = f3_mod(b, (w2 * x1) % p, (w2 * x2) % p, (w2 * x3) % p, p)
        rhs2 = (w2 * f3_mod(b, x1, x2, x3, p)) % p
        if lhs1 == rhs1 and lhs2 == rhs2:
            random_equivariant += 1

        # Exact integer witness identity H2 over Z
        diff_z = f3_int(b, w1 * x1, w1 * x2, w1 * x3) - w1 * f3_int(b, x1, x2, x3)
        k_z = w1 * q1 * q4_int(x1, x2, x3)
        if diff_z == k_z * p:
            witness_exact += 1

    # Collinear zero-locus preservation under phi(x, y) = (w1*x, y)
    zero_locus_preserved = 0
    mixed_orbit_nonzero = 0
    collinear_tested = 50
    for _ in range(collinear_tested):
        while True:
            P1 = rand_curve_point(b, p, rng)
            P2 = rand_curve_point(b, p, rng)
            if P1[0] == P2[0]:
                continue
            S = ec_add(P1, P2, p)
            if S is not None and S[0] != P1[0] and S[0] != P2[0]:
                P3 = (S[0], (-S[1]) % p)
                break
        x1, x2, x3 = P1[0], P2[0], P3[0]
        v0 = f3_mod(b, x1, x2, x3, p)
        v_phi1 = f3_mod(b, (w1 * x1) % p, (w1 * x2) % p, (w1 * x3) % p, p)
        v_phi2 = f3_mod(b, (w2 * x1) % p, (w2 * x2) % p, (w2 * x3) % p, p)
        phi_sum = ec_add(
            ec_add(((w1 * P1[0]) % p, P1[1]), ((w1 * P2[0]) % p, P2[1]), p),
            ((w1 * P3[0]) % p, P3[1]),
            p,
        )
        if v0 == 0 and v_phi1 == 0 and v_phi2 == 0 and phi_sum is None:
            zero_locus_preserved += 1
        # Asymmetric twist on first coordinate only generically leaves the zero locus
        if f3_mod(b, (w1 * x1) % p, x2, x3, p) != 0:
            mixed_orbit_nonzero += 1

    return {
        "random_triples": num_triples,
        "random_equivariant": random_equivariant,
        "witness_exact": witness_exact,
        "collinear_tested": collinear_tested,
        "zero_locus_preserved": zero_locus_preserved,
        "mixed_orbit_nonzero": mixed_orbit_nonzero,
    }


def main():
    t0 = time.time()
    rng = random.Random(7281)

    # 1. secp256k1 (p == 7 mod 12, so p == 1 mod 3 and p == 3 mod 4; b = 7)
    p_secp = (1 << 256) - (1 << 32) - 977
    secp_res = verify_prime_field(p_secp, 7, rng, num_triples=200)

    # 2. 15 deterministic certified primes p == 1 (mod 3) across 24, 32, and 48 bits
    # Using p == 7 (mod 12) so p == 1 (mod 3) and sqrt over F_p is exact via (p+1)//4
    primes = []
    for bits in (24, 32, 48):
        found = 0
        while found < 5:
            cand = rng.randrange(1 << (bits - 1), 1 << bits)
            cand -= cand % 12
            cand += 7
            if cand >= (1 << (bits - 1)) and is_prime(cand) and cand not in primes:
                primes.append(cand)
                found += 1

    assert len(primes) == 15
    gen_equiv = 0
    gen_witness = 0
    gen_total = 0
    gen_zero_preserved = 0
    gen_collinear_total = 0
    gen_mixed_nonzero = 0

    for p in primes:
        b = rng.randrange(1, p)
        res = verify_prime_field(p, b, rng, num_triples=200)
        gen_total += res["random_triples"]
        gen_equiv += res["random_equivariant"]
        gen_witness += res["witness_exact"]
        gen_collinear_total += res["collinear_tested"]
        gen_zero_preserved += res["zero_locus_preserved"]
        gen_mixed_nonzero += res["mixed_orbit_nonzero"]

    total_triples = secp_res["random_triples"] + gen_total
    total_equiv = secp_res["random_equivariant"] + gen_equiv
    total_witness = secp_res["witness_exact"] + gen_witness
    total_collinear = secp_res["collinear_tested"] + gen_collinear_total
    total_zero_preserved = secp_res["zero_locus_preserved"] + gen_zero_preserved

    ok = (
        len(primes) == 15
        and total_triples == 3200
        and total_equiv == 3200
        and total_witness == 3200
        and total_zero_preserved == total_collinear
    )

    out = {
        "ok": ok,
        "secp256k1_equivariant": secp_res["random_equivariant"],
        "secp256k1_triples": secp_res["random_triples"],
        "secp256k1_zero_locus_preserved": secp_res["zero_locus_preserved"],
        "primes_1mod3_count": len(primes),
        "total_random_triples": total_triples,
        "total_equivariant_matches": total_equiv,
        "total_integer_witness_matches": total_witness,
        "total_collinear_zero_preserved": total_zero_preserved,
        "total_mixed_orbit_nonzero": secp_res["mixed_orbit_nonzero"] + gen_mixed_nonzero,
        "elapsed_s": round(time.time() - t0, 4),
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
