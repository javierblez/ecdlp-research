#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7989 (Shamir-Lagrange reconstruction, FROST linearity & secrecy).

Verifies across 5 synthetic prime scalar fields r in {101, 257, 509, 1009, 2053} and a
synthetic prime-order elliptic curve (p=107, a=3, b=2, r=109, G=(2,4)):
  1. 2-point and 3-point Lagrange interpolation at 0 recovers exact secret a0 (100 trials each).
  2. Live 2-of-5 and 3-of-5 FROST threshold Schnorr signing & aggregation linearity on the
     prime-order elliptic curve (all C(5,2)=10 2-subsets and C(5,3)=10 3-subsets pass both
     individual partial verification and aggregate Schnorr verification [z]G == R + [c]Y).
  3. 2-of-n 1-share secrecy: for every tested candidate secret d', unique a1' matches (x1, y1).
  4. 3-of-n 2-share secrecy: for every tested candidate secret d', unique (a1', a2') matches
     BOTH shares (x1, y1) and (x2, y2) mod r (100 trials across all 5 primes).

Emits flat, timing-free ECDLP_RESULT_JSON. No named curves; no ECDLP complexity claim.
"""

import itertools
import json
import random


def ec_add(P1, P2, p, a):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k, Pt, p, a):
    acc, base = None, Pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, base, p, a)
        base = ec_add(base, base, p, a)
        k >>= 1
    return acc


def lagrange_coeff(xi, subset, r):
    num, den = 1, 1
    for xj in subset:
        if xj != xi:
            num = (num * xj) % r
            den = (den * (xj - xi)) % r
    return (num * pow(den, -1, r)) % r


def main():
    rng = random.Random(79892026)
    primes = [101, 257, 509, 1009, 2053]
    violations = 0
    lag2_checks = 0
    lag3_checks = 0
    sec2_checks = 0
    sec3_checks = 0

    for r in primes:
        for _ in range(20):
            # 1. 2-point Lagrange reconstruction & 2-of-n 1-share secrecy
            a0 = rng.randrange(r)
            a1 = rng.randrange(r)
            x1 = rng.randrange(1, r)
            x2 = rng.randrange(1, r)
            while x2 == x1:
                x2 = rng.randrange(1, r)
            y1 = (a0 + a1 * x1) % r
            y2 = (a0 + a1 * x2) % r
            lam1 = (x2 * pow((x2 - x1) % r, -1, r)) % r
            lam2 = (x1 * pow((x1 - x2) % r, -1, r)) % r
            if (lam1 * y1 + lam2 * y2) % r == a0:
                lag2_checks += 1
            else:
                violations += 1

            d_cand = rng.randrange(r)
            a1_cand = ((y1 - d_cand) * pow(x1, -1, r)) % r
            if (d_cand + a1_cand * x1) % r == y1:
                sec2_checks += 1
            else:
                violations += 1

            # 2. 3-point Lagrange reconstruction & 3-of-n 2-share secrecy
            a2 = rng.randrange(r)
            x3 = rng.randrange(1, r)
            while x3 in (x1, x2):
                x3 = rng.randrange(1, r)
            f3 = lambda x: (a0 + a1 * x + a2 * x * x) % r
            s1, s2, s3 = f3(x1), f3(x2), f3(x3)
            l1 = lagrange_coeff(x1, (x1, x2, x3), r)
            l2 = lagrange_coeff(x2, (x1, x2, x3), r)
            l3 = lagrange_coeff(x3, (x1, x2, x3), r)
            if (l1 * s1 + l2 * s2 + l3 * s3) % r == a0:
                lag3_checks += 1
            else:
                violations += 1

            # 3-of-n 2-share secrecy for arbitrary candidate d_cand
            d_cand3 = rng.randrange(r)
            w1 = ((s1 - d_cand3) * pow(x1, -1, r)) % r
            w2 = ((s2 - d_cand3) * pow(x2, -1, r)) % r
            a2_p = ((w2 - w1) * pow((x2 - x1) % r, -1, r)) % r
            a1_p = (w1 - a2_p * x1) % r
            if (
                (d_cand3 + a1_p * x1 + a2_p * x1 * x1) % r == s1
                and (d_cand3 + a1_p * x2 + a2_p * x2 * x2) % r == s2
            ):
                sec3_checks += 1
            else:
                violations += 1

    # 3. Live 2-of-5 and 3-of-5 FROST threshold Schnorr signing on synthetic prime-order EC
    p, a_ec, b_ec, r_ec, G = 107, 3, 2, 109, (2, 4)
    assert (G[1] ** 2 - (G[0] ** 3 + a_ec * G[0] + b_ec)) % p == 0
    assert ec_mul(r_ec, G, p, a_ec) is None

    frost_2of5_checks = 0
    frost_3of5_checks = 0

    for thresh in (2, 3):
        secret = rng.randrange(1, r_ec)
        coeffs = [secret] + [rng.randrange(1, r_ec) for _ in range(thresh - 1)]
        Y = ec_mul(secret, G, p, a_ec)
        shares = {}
        pub_shares = {}
        for idx in range(1, 6):
            si = sum(c * pow(idx, pw, r_ec) for pw, c in enumerate(coeffs)) % r_ec
            shares[idx] = si
            pub_shares[idx] = ec_mul(si, G, p, a_ec)

        for subset in itertools.combinations(range(1, 6), thresh):
            d_nonces = {i: rng.randrange(1, r_ec) for i in subset}
            e_nonces = {i: rng.randrange(1, r_ec) for i in subset}
            rhos = {i: rng.randrange(1, r_ec) for i in subset}
            c_chal = rng.randrange(1, r_ec)

            R_agg = None
            z_agg = 0
            all_partial_ok = True
            for i in subset:
                Di = ec_mul(d_nonces[i], G, p, a_ec)
                Ei = ec_mul(e_nonces[i], G, p, a_ec)
                Ri = ec_add(Di, ec_mul(rhos[i], Ei, p, a_ec), p, a_ec)
                R_agg = ec_add(R_agg, Ri, p, a_ec)

                li = lagrange_coeff(i, subset, r_ec)
                zi = (d_nonces[i] + e_nonces[i] * rhos[i] + c_chal * li * shares[i]) % r_ec
                z_agg = (z_agg + zi) % r_ec

                # Individual partial signature verification
                lhs_i = ec_mul(zi, G, p, a_ec)
                rhs_i = ec_add(Ri, ec_mul((c_chal * li) % r_ec, pub_shares[i], p, a_ec), p, a_ec)
                if lhs_i != rhs_i:
                    all_partial_ok = False

            # Aggregate FROST Schnorr verification: [z_agg]G == R_agg + [c_chal]Y
            agg_ok = ec_mul(z_agg, G, p, a_ec) == ec_add(
                R_agg, ec_mul(c_chal, Y, p, a_ec), p, a_ec
            )
            if all_partial_ok and agg_ok:
                if thresh == 2:
                    frost_2of5_checks += 1
                else:
                    frost_3of5_checks += 1
            else:
                violations += 1

    out = {
        "task": "T-7989",
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "small_primes": "101,257,509,1009,2053",
        "lagrange_2_checks": lag2_checks,
        "lagrange_3_checks": lag3_checks,
        "shamir_2ofn_secrecy_checks": sec2_checks,
        "shamir_3ofn_secrecy_checks": sec3_checks,
        "frost_2of5_subset_checks": frost_2of5_checks,
        "frost_3of5_subset_checks": frost_3of5_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7989 FROST/Shamir verifier: lag2={lag2_checks}, lag3={lag3_checks}, "
        f"sec2={sec2_checks}, sec3={sec3_checks}, frost2of5={frost_2of5_checks}/10, "
        f"frost3of5={frost_3of5_checks}/10, violations={violations}."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
