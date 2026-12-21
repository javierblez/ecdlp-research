#!/usr/bin/env python3
"""
Independent Pure-Python Stdlib Verifier for ElGamal Encryption, Exact Finite IND-CPA <-> DDH
Equivalence, Verifiable Re-Encryption Mixnet Shuffles, and (t, n) Threshold Lagrange Decryption.

Checks:
1. Exhaustive ZMod 7 IND-CPA <-> DDH exact identity:
   For 5 deterministic non-trivial distinguishers A over (ZMod 7)^2 / (ZMod 7)^3 and all message
   pairs (m0, m1), verifies exact rational equality Pr_IND(m1) - Pr_IND(m0) == Adv_DDH(D1) - Adv_DDH(D0)
   AND exact random-DDH message independence!
2. Exhaustive ZMod 5 3-ciphertext mixnet shuffle unlinkability (5^3 = 125 blinding vectors across
   all 6 permutations of S_3): verifies zero TVD vs fresh encryptions and aggregate product homomorphism.
3. Live on-curve ElGamal, homomorphic addition/scaling, verifiable 5-voter re-encryption mixnet shuffle
   with Chaum-Pedersen DLEQ proofs & two-transcript extraction, tampered-reencryption rejection, and
   (3, 5) Shamir-Lagrange threshold ElGamal decryption across all C(5,3)=10 coalitions on BOTH a
   certified 24-bit prime-order curve (E/F_16777213, r=16776623) AND secp256k1!

Pure Python stdlib only; no o(sqrt(r)) or wall-clock claims.
"""
from __future__ import annotations

import itertools
import json
import math
import random
import time
from fractions import Fraction


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_sub(P, Q, p, a):
    return ec_add(P, ec_neg(Q, p), p, a)


def ec_mul(k, P, p, a):
    k = int(k)
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R


def certify_curve(c):
    p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
    assert is_prime(p) and is_prime(r)
    assert abs(r - (p + 1)) <= 2 * math.isqrt(p) + 1
    assert 2 * r > p + 1 + 2 * math.isqrt(p)  # unique order in Hasse interval
    assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
    assert ec_mul(r, P, p, a) is None
    assert ec_mul(r - 1, P, p, a) == ec_neg(P, p)


# Certified 24-bit prime-order curve E/F_16777213 : y^2 = x^3 + x + 94 (order r = 16776623)
CURVE_24 = {
    "name": "p24",
    "p": 16777213,
    "a": 1,
    "b": 94,
    "r": 16776623,
    "P": (1, 1666789),
}
# Wait: compute exact y for x=1 at runtime to avoid hardcoding!
def build_curve_24():
    p, a, b, r = 16777213, 1, 94, 16776623
    for x in range(1, 50):
        rhs = (x * x * x + a * x + b) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            # Tonelli-Shanks
            q, s = p - 1, 0
            while q % 2 == 0:
                q //= 2
                s += 1
            z = 2
            while pow(z, (p - 1) // 2, p) != p - 1:
                z += 1
            m, c, t, rv = s, pow(z, q, p), pow(rhs, q, p), pow(rhs, (q + 1) // 2, p)
            while t != 1:
                i, t2 = 1, (t * t) % p
                while t2 != 1:
                    t2 = (t2 * t2) % p
                    i += 1
                bv = pow(c, 1 << (m - i - 1), p)
                m, c, t, rv = i, (bv * bv) % p, (t * bv * bv) % p, (rv * bv) % p
            return {"name": "p24", "p": p, "a": a, "b": b, "r": r, "P": (x, rv)}
    raise RuntimeError("No point found")


SECP256K1 = {
    "name": "secp256k1",
    "p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
    "a": 0,
    "b": 7,
    "r": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
    "P": (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    ),
}


def check_zmod7_ind_cpa_ddh():
    r = 7
    # 5 diverse deterministic adversaries A(pk_sc, (c1_sc, c2_sc)) -> bool
    adversaries = [
        lambda y, c1, c2: ((y * c1 - c2) % r) == 1,  # DDH-breaking oracle for m=1!
        lambda y, c1, c2: ((y + c1 + c2) % r) < 3,
        lambda y, c1, c2: ((y * y + 2 * c1 + 3 * c2) % r) in (0, 2, 5),
        lambda y, c1, c2: (c2 % r) == ((y * c1 + 4) % r),
        lambda y, c1, c2: ((c1 * c2 + y) % r) % 2 == 0,
    ]
    identities_checked = 0
    for A in adversaries:
        # Precompute indCpaProb, ddhReal, ddhRand for all m in ZMod 7
        ind_p, ddh_adv, rand_cnts = [], [], []
        for m in range(r):
            real_c = sum(1 for a in range(r) for k in range(r) if A(a, k, (m + a * k) % r))
            rand_c = sum(1 for a in range(r) for k in range(r) for z in range(r) if A(a, k, (m + z) % r))
            ind_p.append(Fraction(real_c, r * r))
            ddh_adv.append(Fraction(real_c, r * r) - Fraction(rand_c, r ** 3))
            rand_cnts.append(rand_c)
        assert all(rc == rand_cnts[0] for rc in rand_cnts), "Random DDH not message-independent!"
        for m0 in range(r):
            for m1 in range(r):
                lhs = ind_p[m1] - ind_p[m0]
                rhs = ddh_adv[m1] - ddh_adv[m0]
                assert lhs == rhs
                assert abs(lhs) <= abs(ddh_adv[m1]) + abs(ddh_adv[m0])
                identities_checked += 1
    return {"pass": True, "r": r, "identities_checked": identities_checked}


def check_zmod5_mixnet_unlinkability():
    r, n = 5, 3
    sk = 3
    M = (1, 2, 4)
    k0 = (2, 0, 3)
    # Input ciphertexts as scalar tuples (c1, c2)
    cts = [((k0[i]) % r, (M[i] + k0[i] * sk) % r) for i in range(n)]
    perms_ok = 0
    for perm in itertools.permutations(range(n)):
        shuf_hist = {}
        fresh_hist = {}
        for s in itertools.product(range(r), repeat=n):
            out = tuple(((cts[perm[i]][0] + s[i]) % r, (cts[perm[i]][1] + s[i] * sk) % r) for i in range(n))
            shuf_hist[out] = shuf_hist.get(out, 0) + 1
            # Product homomorphism check
            sum_c1 = sum(o[0] for o in out) % r
            sum_c2 = sum(o[1] for o in out) % r
            in_c1 = sum(c[0] for c in cts) % r
            in_c2 = sum(c[1] for c in cts) % r
            sum_s = sum(s) % r
            assert sum_c1 == (in_c1 + sum_s) % r and sum_c2 == (in_c2 + sum_s * sk) % r
        for k in itertools.product(range(r), repeat=n):
            out = tuple((k[i], (M[perm[i]] + k[i] * sk) % r) for i in range(n))
            fresh_hist[out] = fresh_hist.get(out, 0) + 1
        assert shuf_hist == fresh_hist and len(shuf_hist) == r ** n
        perms_ok += 1
    return {"pass": True, "r": r, "n": n, "perms_zero_tvd": perms_ok}


def lagrange_coeff_zero(S, i, r):
    num, den = 1, 1
    for j in S:
        if j != i:
            num = (num * (-j % r)) % r
            den = (den * ((i - j) % r)) % r
    return (num * pow(den, -1, r)) % r


def check_curve(c, rng, trials=5):
    p, a, r, P = c["p"], c["a"], c["r"], c["P"]
    hom_ok = 0
    mix_ok = 0
    dleq_ok = 0
    tamper_rej = 0
    thresh_ok = 0

    for _ in range(trials):
        sk = rng.randrange(2, r - 1)
        pk = ec_mul(sk, P, p, a)
        m1, m2 = rng.randrange(2, r - 1), rng.randrange(2, r - 1)
        M1, M2 = ec_mul(m1, P, p, a), ec_mul(m2, P, p, a)
        k1, k2 = rng.randrange(2, r - 1), rng.randrange(2, r - 1)
        ct1 = (ec_mul(k1, P, p, a), ec_add(M1, ec_mul(k1, pk, p, a), p, a))
        ct2 = (ec_mul(k2, P, p, a), ec_add(M2, ec_mul(k2, pk, p, a), p, a))
        # Decryption + homomorphic add + scalar mul
        dec1 = ec_sub(ct1[1], ec_mul(sk, ct1[0], p, a), p, a)
        ct_sum = (ec_add(ct1[0], ct2[0], p, a), ec_add(ct1[1], ct2[1], p, a))
        dec_sum = ec_sub(ct_sum[1], ec_mul(sk, ct_sum[0], p, a), p, a)
        sc = rng.randrange(2, r - 1)
        ct_sc = (ec_mul(sc, ct1[0], p, a), ec_mul(sc, ct1[1], p, a))
        dec_sc = ec_sub(ct_sc[1], ec_mul(sk, ct_sc[0], p, a), p, a)
        if dec1 == M1 and dec_sum == ec_add(M1, M2, p, a) and dec_sc == ec_mul(sc, M1, p, a):
            hom_ok += 1

        # 5-ciphertext re-encryption mixnet shuffle + aggregate product check + DLEQ
        n_mix = 5
        Ms = [ec_mul(rng.randrange(2, r - 1), P, p, a) for _ in range(n_mix)]
        ks = [rng.randrange(2, r - 1) for _ in range(n_mix)]
        cts = [(ec_mul(ks[i], P, p, a), ec_add(Ms[i], ec_mul(ks[i], pk, p, a), p, a)) for i in range(n_mix)]
        perm = list(range(n_mix))
        rng.shuffle(perm)
        ss = [rng.randrange(2, r - 1) for _ in range(n_mix)]
        outs = [
            (ec_add(cts[perm[i]][0], ec_mul(ss[i], P, p, a), p, a),
             ec_add(cts[perm[i]][1], ec_mul(ss[i], pk, p, a), p, a))
            for i in range(n_mix)
        ]
        # Plaintext preservation + aggregate product homomorphism
        in_agg = (None, None)
        out_agg = (None, None)
        for i in range(n_mix):
            in_agg = (ec_add(in_agg[0], cts[i][0], p, a), ec_add(in_agg[1], cts[i][1], p, a))
            out_agg = (ec_add(out_agg[0], outs[i][0], p, a), ec_add(out_agg[1], outs[i][1], p, a))
        s_sum = sum(ss) % r
        exp_agg = (ec_add(in_agg[0], ec_mul(s_sum, P, p, a), p, a),
                   ec_add(in_agg[1], ec_mul(s_sum, pk, p, a), p, a))
        decs_ok = all(
            ec_sub(outs[i][1], ec_mul(sk, outs[i][0], p, a), p, a) == Ms[perm[i]]
            for i in range(n_mix)
        )
        if decs_ok and out_agg == exp_agg:
            mix_ok += 1

        # Chaum-Pedersen DLEQ completeness + two-transcript extraction + tamper rejection
        ct0 = cts[perm[0]]
        ct0p = outs[0]
        s0 = ss[0]
        d1 = ec_sub(ct0p[0], ct0[0], p, a)
        d2 = ec_sub(ct0p[1], ct0[1], p, a)
        w = rng.randrange(2, r - 1)
        R1, R2 = ec_mul(w, P, p, a), ec_mul(w, pk, p, a)
        c1, c2 = rng.randrange(2, r - 1), rng.randrange(2, r - 1)
        while c2 == c1:
            c2 = rng.randrange(2, r - 1)
        z1, z2 = (w + c1 * s0) % r, (w + c2 * s0) % r
        ok1 = (ec_mul(z1, P, p, a) == ec_add(R1, ec_mul(c1, d1, p, a), p, a) and
               ec_mul(z1, pk, p, a) == ec_add(R2, ec_mul(c1, d2, p, a), p, a))
        ok2 = (ec_mul(z2, P, p, a) == ec_add(R1, ec_mul(c2, d1, p, a), p, a) and
               ec_mul(z2, pk, p, a) == ec_add(R2, ec_mul(c2, d2, p, a), p, a))
        s_ext = ((z1 - z2) * pow((c1 - c2) % r, -1, r)) % r
        if ok1 and ok2 and s_ext == s0:
            dleq_ok += 1
        # Tampered c2 (+ P) must fail DLEQ
        d2_bad = ec_add(d2, P, p, a)
        if ec_mul(z1, pk, p, a) != ec_add(R2, ec_mul(c1, d2_bad, p, a), p, a):
            tamper_rej += 1

        # (3, 5) Threshold ElGamal Lagrange decryption across all C(5,3)=10 coalitions
        t_deg = 2  # threshold t = 3 (degree <= 2)
        coeffs = [sk, rng.randrange(2, r - 1), rng.randrange(2, r - 1)]
        xs = [1, 2, 3, 4, 5]
        shares = {x: (coeffs[0] + coeffs[1] * x + coeffs[2] * x * x) % r for x in xs}
        partials = {x: ec_mul(shares[x], ct1[0], p, a) for x in xs}
        all_coal = True
        for coal in itertools.combinations(xs, 3):
            comb = None
            for i in coal:
                lam = lagrange_coeff_zero(coal, i, r)
                comb = ec_add(comb, ec_mul(lam, partials[i], p, a), p, a)
            rec = ec_sub(ct1[1], comb, p, a)
            if rec != M1:
                all_coal = False
        if all_coal:
            thresh_ok += 1

    return {
        "hom_ok": hom_ok,
        "mix_ok": mix_ok,
        "dleq_ok": dleq_ok,
        "tamper_rej": tamper_rej,
        "thresh_ok": thresh_ok,
    }


def main():
    t0 = time.perf_counter()
    c24 = build_curve_24()
    certify_curve(c24)
    certify_curve(SECP256K1)

    rng = random.Random(2026122019)
    z7 = check_zmod7_ind_cpa_ddh()
    z5 = check_zmod5_mixnet_unlinkability()
    r24 = check_curve(c24, rng, trials=5)
    rsecp = check_curve(SECP256K1, rng, trials=3)

    all_ok = (
        z7["pass"]
        and z5["pass"]
        and all(v == 5 for v in r24.values())
        and all(v == 3 for v in rsecp.values())
    )
    out = {
        "all_checks_passed": all_ok,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "ind_cpa_ddh_zmod7": z7,
        "mixnet_zmod5": z5,
        "p24": r24,
        "secp256k1": rsecp,
    }
    assert all_ok
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
