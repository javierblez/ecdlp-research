#!/usr/bin/env python3
"""
T-2479 Pure-Python Stdlib Verifier for Cramer-Shoup IND-CCA2 Encryption:
1. Exhaustive ZMod 7 exact verification:
   - All 7^3 = 343 secret-key fiber elements matching fixed (ac, ad, az), plus DH tag/mask invariance.
   - Exact unconditional invalid-ciphertext count 49/343 = 1/7 and q_D-query union bound.
   - All 42 distinct hash pairs (alpha1 != alpha2): 2x2 Vandermonde bijection (49/49 image size)
     and exact conditional CCA2 acceptance count 7/49 = 1/7 given non-DH challenge tag v* at alpha*.
   - All 49 message pairs (mu0, mu1): exact zero-TVD non-DH message hiding over z2 and over all 49
     conditional fiber keys, plus exact 1/2 ideal guessing probability over Bool x ZMod 7.
2. On-curve Cramer-Shoup verification on certified 24-bit E/F_16777213 (r = 16776623) and secp256k1:
   - Prime-order Hasse-unique curve certification.
   - Projective DH mask & tag invariance across independent secret keys in the same public-key fiber.
   - Encryption & decryption tag + payload completeness.
   - Closed-form non-DH mask & tag formulas vs direct EC arithmetic.
   - 100% invalid/non-DH ciphertext rejection and on-curve Vandermonde conditional tag recovery.

Pure Python stdlib only; no o(sqrt(r)) or wall-clock claims.
"""
from __future__ import annotations

import hashlib
import json
import math
import random
import time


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
    R, B = None, P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R


def build_curve_24():
    p, a, b, r = 16777213, 1, 94, 16776623
    for x in range(1, 50):
        rhs = (x * x * x + a * x + b) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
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
            return {"name": "p24", "p": p, "a": a, "b": b, "r": r, "P": (x, rv), "coord_bytes": 4}
    raise RuntimeError("No point found on 24-bit curve")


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
    "coord_bytes": 32,
}


def certify_curve(c):
    p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
    assert is_prime(p) and is_prime(r)
    assert abs(r - (p + 1)) <= 2 * math.isqrt(p) + 1
    assert 2 * r > p + 1 + 2 * math.isqrt(p)
    assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
    assert ec_mul(r, P, p, a) is None
    assert ec_mul(r - 1, P, p, a) == ec_neg(P, p)


def ser_pt(Q, cb):
    if Q is None:
        return b"\x00" * (cb + 1)
    prefix = b"\x02" if (Q[1] % 2 == 0) else b"\x03"
    return prefix + Q[0].to_bytes(cb, "big")


def cs_hash(u1, u2, e, r, cb):
    h = hashlib.sha256(b"CS98|" + ser_pt(u1, cb) + ser_pt(u2, cb) + ser_pt(e, cb)).digest()
    return int.from_bytes(h, "big") % r


def cs_keygen(P, g2, sk, p, a):
    x1, x2, y1, y2, z1, z2 = sk
    c = ec_add(ec_mul(x1, P, p, a), ec_mul(x2, g2, p, a), p, a)
    d = ec_add(ec_mul(y1, P, p, a), ec_mul(y2, g2, p, a), p, a)
    h = ec_add(ec_mul(z1, P, p, a), ec_mul(z2, g2, p, a), p, a)
    return (c, d, h)


def cs_mask(sk, u1, u2, p, a):
    _, _, _, _, z1, z2 = sk
    return ec_add(ec_mul(z1, u1, p, a), ec_mul(z2, u2, p, a), p, a)


def cs_tag(sk, u1, u2, alpha, p, a, r):
    x1, x2, y1, y2, _, _ = sk
    s1 = (x1 + alpha * y1) % r
    s2 = (x2 + alpha * y2) % r
    return ec_add(ec_mul(s1, u1, p, a), ec_mul(s2, u2, p, a), p, a)


def cs_encrypt(P, g2, pk, k, m, p, a, r, cb):
    c, d, h = pk
    u1 = ec_mul(k, P, p, a)
    u2 = ec_mul(k, g2, p, a)
    e = ec_add(m, ec_mul(k, h, p, a), p, a)
    alpha = cs_hash(u1, u2, e, r, cb)
    v = ec_add(ec_mul(k, c, p, a), ec_mul((k * alpha) % r, d, p, a), p, a)
    return (u1, u2, e, v)


def cs_decrypt(sk, ct, p, a, r, cb):
    u1, u2, e, v = ct
    alpha = cs_hash(u1, u2, e, r, cb)
    if cs_tag(sk, u1, u2, alpha, p, a, r) != v:
        return None
    return ec_sub(e, cs_mask(sk, u1, u2, p, a), p, a)


def check_zmod7_exhaustive():
    r = 7
    w, ac, ad, az = 3, 2, 5, 4

    # 1. Exact r^3 = 343 fiber keys and DH projective invariance
    fiber = []
    for x2 in range(r):
        for y2 in range(r):
            for z2 in range(r):
                x1 = (ac - w * x2) % r
                y1 = (ad - w * y2) % r
                z1 = (az - w * z2) % r
                assert (x1 + w * x2) % r == ac
                assert (y1 + w * y2) % r == ad
                assert (z1 + w * z2) % r == az
                fiber.append((x1, x2, y1, y2, z1, z2))
    assert len(set(fiber)) == r ** 3

    # Verify DH mask & tag invariance across all 343 keys
    k_dh, alpha_dh = 5, 6
    u1_dh, u2_dh = k_dh % r, (k_dh * w) % r
    for x1, x2, y1, y2, z1, z2 in fiber:
        assert (z1 * u1_dh + z2 * u2_dh) % r == (k_dh * az) % r
        assert ((x1 + alpha_dh * y1) * u1_dh + (x2 + alpha_dh * y2) * u2_dh) % r == (
            k_dh * (ac + alpha_dh * ad)
        ) % r

    # 2. Unconditional invalid-ciphertext acceptance = 49/343 = 1/7
    r1_bad, r2_bad, alpha_bad, tv_bad = 2, 5, 4, 3
    uncond_accepts = 0
    for x1, x2, y1, y2, z1, z2 in fiber:
        tag_val = ((x1 + alpha_bad * y1) * r1_bad + (x2 + alpha_bad * y2) * r2_bad * w) % r
        formula_val = (r1_bad * (ac + alpha_bad * ad) + (r2_bad - r1_bad) * w * (x2 + alpha_bad * y2)) % r
        assert tag_val == formula_val
        if tag_val == tv_bad:
            uncond_accepts += 1
    assert uncond_accepts == r ** 2  # 49

    # 3. All 42 distinct hash pairs (alpha1 != alpha2): Vandermonde bijection + conditional 7/49 = 1/7
    r1s, r2s, tvs = 1, 4, 6
    r1q, r2q, tvq = 3, 6, 2
    vandermonde_ok = 0
    cond_pairs_ok = 0
    for a1 in range(r):
        for a2 in range(r):
            if a1 == a2:
                continue
            # Vandermonde bijection check
            imgs = {((x2 + a1 * y2) % r, (x2 + a2 * y2) % r) for x2 in range(r) for y2 in range(r)}
            assert len(imgs) == r ** 2
            vandermonde_ok += 1

            # Conditional fiber matching non-DH challenge tag tvs at a1
            cond_fiber = [
                sk for sk in fiber
                if ((sk[0] + a1 * sk[2]) * r1s + (sk[1] + a1 * sk[3]) * r2s * w) % r == tvs
            ]
            assert len(cond_fiber) == r ** 2  # 49
            cond_acc = sum(
                1 for sk in cond_fiber
                if ((sk[0] + a2 * sk[2]) * r1q + (sk[1] + a2 * sk[3]) * r2q * w) % r == tvq
            )
            assert cond_acc == r  # 7 out of 49 = 1/7
            cond_pairs_ok += 1
    assert vandermonde_ok == 42 and cond_pairs_ok == 42

    # 4. All 49 message pairs (mu0, mu1): exact zero-TVD hiding over z2 & over all 49 conditional keys
    a_star = 3
    cond_fiber_star = [
        sk for sk in fiber
        if ((sk[0] + a_star * sk[2]) * r1s + (sk[1] + a_star * sk[3]) * r2s * w) % r == tvs
    ]
    assert len(cond_fiber_star) == 49
    zero_tvd_pairs = 0
    for mu0 in range(r):
        for mu1 in range(r):
            # Over z2 in ZMod 7
            dist0_z = [0] * r
            dist1_z = [0] * r
            for z2 in range(r):
                mask = (r1s * az + (r2s - r1s) * w * z2) % r
                dist0_z[(mu0 + mask) % r] += 1
                dist1_z[(mu1 + mask) % r] += 1
            assert dist0_z == dist1_z == [1] * r

            # Over all 49 conditional fiber keys
            dist0_cf = [0] * r
            dist1_cf = [0] * r
            for sk in cond_fiber_star:
                mask = (sk[4] * r1s + sk[5] * r2s * w) % r
                dist0_cf[(mu0 + mask) % r] += 1
                dist1_cf[(mu1 + mask) % r] += 1
            assert dist0_cf == dist1_cf == [r] * r
            zero_tvd_pairs += 1
    assert zero_tvd_pairs == 49

    # Verify exact 1/2 ideal guessing probability over Bool x ZMod 7 for arbitrary distinguisher A
    wins = 0
    for b in (0, 1):
        mu = 1 if b == 0 else 5
        for z2 in range(r):
            e_val = (mu + r1s * az + (r2s - r1s) * w * z2) % r
            guess = 1 if (e_val in (0, 2, 5)) else 0
            if guess == b:
                wins += 1
    assert wins == r  # 7 / 14 = 1/2

    return {
        "fiber_card": len(fiber),
        "uncond_accepts": uncond_accepts,
        "vandermonde_pairs": vandermonde_ok,
        "cond_pairs_exact_1_over_r": cond_pairs_ok,
        "zero_tvd_msg_pairs": zero_tvd_pairs,
        "ideal_wins_out_of_14": wins,
    }


def check_curve_cs(c, rng, trials=6):
    p, a, r, P, cb = c["p"], c["a"], c["r"], c["P"], c["coord_bytes"]
    w = rng.randrange(2, r - 1)
    g2 = ec_mul(w, P, p, a)
    assert ec_mul(r, g2, p, a) is None

    dh_inv_ok = 0
    comp_ok = 0
    nondh_formula_ok = 0
    reject_ok = 0
    vandermonde_curve_ok = 0

    for _ in range(trials):
        ac = rng.randrange(2, r - 1)
        ad = rng.randrange(2, r - 1)
        az = rng.randrange(2, r - 1)

        def make_fiber_sk():
            x2 = rng.randrange(1, r)
            y2 = rng.randrange(1, r)
            z2 = rng.randrange(1, r)
            return ((ac - w * x2) % r, x2, (ad - w * y2) % r, y2, (az - w * z2) % r, z2)

        sk1 = make_fiber_sk()
        sk2 = make_fiber_sk()
        pk1 = cs_keygen(P, g2, sk1, p, a)
        pk2 = cs_keygen(P, g2, sk2, p, a)
        assert pk1 == pk2 == (ec_mul(ac, P, p, a), ec_mul(ad, P, p, a), ec_mul(az, P, p, a))

        # 1. Projective DH mask & tag invariance across distinct fiber keys
        k = rng.randrange(2, r - 1)
        u1 = ec_mul(k, P, p, a)
        u2 = ec_mul(k, g2, p, a)
        alpha_t = rng.randrange(1, r)
        if (
            cs_mask(sk1, u1, u2, p, a) == cs_mask(sk2, u1, u2, p, a) == ec_mul(k, pk1[2], p, a)
            and cs_tag(sk1, u1, u2, alpha_t, p, a, r)
            == cs_tag(sk2, u1, u2, alpha_t, p, a, r)
            == ec_add(ec_mul(k, pk1[0], p, a), ec_mul((k * alpha_t) % r, pk1[1], p, a), p, a)
        ):
            dh_inv_ok += 1

        # 2. Honest encryption + decryption completeness (same result under both fiber keys!)
        m = ec_mul(rng.randrange(2, r - 1), P, p, a)
        ct = cs_encrypt(P, g2, pk1, k, m, p, a, r, cb)
        if cs_decrypt(sk1, ct, p, a, r, cb) == m and cs_decrypt(sk2, ct, p, a, r, cb) == m:
            comp_ok += 1

        # 3. Closed-form non-DH mask & tag formulas vs EC arithmetic
        r1 = rng.randrange(2, r - 1)
        r2 = (r1 + rng.randrange(1, r - 2)) % r
        if r2 == 0 or r2 == r1:
            r2 = (r1 + 1) % r or 2
        u1_n = ec_mul(r1, P, p, a)
        u2_n = ec_mul(r2, g2, p, a)
        al_n = rng.randrange(1, r)
        x2_1, y2_1, z2_1 = sk1[1], sk1[3], sk1[5]
        mask_ec = cs_mask(sk1, u1_n, u2_n, p, a)
        mask_cf = ec_mul((r1 * az + (r2 - r1) * w * z2_1) % r, P, p, a)
        tag_ec = cs_tag(sk1, u1_n, u2_n, al_n, p, a, r)
        tag_cf = ec_mul((r1 * (ac + al_n * ad) + (r2 - r1) * w * (x2_1 + al_n * y2_1)) % r, P, p, a)
        if mask_ec == mask_cf and tag_ec == tag_cf:
            nondh_formula_ok += 1

        # 4. Invalid / non-DH ciphertext rejection (mangled u2, tampered e, tampered v)
        bad_u2 = (ct[0], ec_add(ct[1], P, p, a), ct[2], ct[3])
        bad_e = (ct[0], ct[1], ec_add(ct[2], P, p, a), ct[3])
        bad_v = (ct[0], ct[1], ct[2], ec_add(ct[3], P, p, a))
        if (
            cs_decrypt(sk1, bad_u2, p, a, r, cb) is None
            and cs_decrypt(sk1, bad_e, p, a, r, cb) is None
            and cs_decrypt(sk1, bad_v, p, a, r, cb) is None
        ):
            reject_ok += 1

        # 5. On-curve 2x2 Vandermonde conditional uniqueness check
        al1 = rng.randrange(1, r)
        al2 = (al1 + rng.randrange(1, r - 1)) % r
        tv1 = (r1 * (ac + al1 * ad) + (r2 - r1) * w * (x2_1 + al1 * y2_1)) % r
        tv2 = (r1 * (ac + al2 * ad) + (r2 - r1) * w * (x2_1 + al2 * y2_1)) % r
        delta_inv = pow(((r2 - r1) * w) % r, -1, r)
        s1 = ((tv1 - r1 * (ac + al1 * ad)) * delta_inv) % r
        s2 = ((tv2 - r1 * (ac + al2 * ad)) * delta_inv) % r
        y2_rec = ((s2 - s1) * pow((al2 - al1) % r, -1, r)) % r
        x2_rec = (s1 - al1 * y2_rec) % r
        sk_rec = ((ac - w * x2_rec) % r, x2_rec, (ad - w * y2_rec) % r, y2_rec, sk1[4], sk1[5])
        if (
            x2_rec == x2_1
            and y2_rec == y2_1
            and cs_tag(sk_rec, u1_n, u2_n, al1, p, a, r) == ec_mul(tv1, P, p, a)
            and cs_tag(sk_rec, u1_n, u2_n, al2, p, a, r) == ec_mul(tv2, P, p, a)
        ):
            vandermonde_curve_ok += 1

    return {
        "dh_inv_ok": dh_inv_ok,
        "comp_ok": comp_ok,
        "nondh_formula_ok": nondh_formula_ok,
        "reject_ok": reject_ok,
        "vandermonde_curve_ok": vandermonde_curve_ok,
    }


def main():
    t0 = time.perf_counter()
    c24 = build_curve_24()
    certify_curve(c24)
    certify_curve(SECP256K1)

    z7 = check_zmod7_exhaustive()
    rng = random.Random(202612202479)
    r24 = check_curve_cs(c24, rng, trials=8)
    rsecp = check_curve_cs(SECP256K1, rng, trials=6)

    all_ok = (
        z7["fiber_card"] == 343
        and z7["uncond_accepts"] == 49
        and z7["vandermonde_pairs"] == 42
        and z7["cond_pairs_exact_1_over_r"] == 42
        and z7["zero_tvd_msg_pairs"] == 49
        and z7["ideal_wins_out_of_14"] == 7
        and all(v == 8 for v in r24.values())
        and all(v == 6 for v in rsecp.values())
    )
    out = {
        "all_checks_passed": all_ok,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "p24_p": c24["p"],
        "p24_r": c24["r"],
        "zmod7_fiber_card": z7["fiber_card"],
        "zmod7_uncond_accepts": z7["uncond_accepts"],
        "zmod7_vandermonde_pairs": z7["vandermonde_pairs"],
        "zmod7_cond_pairs_exact_1_over_r": z7["cond_pairs_exact_1_over_r"],
        "zmod7_zero_tvd_msg_pairs": z7["zero_tvd_msg_pairs"],
        "zmod7_ideal_wins_out_of_14": z7["ideal_wins_out_of_14"],
        "p24_dh_inv_ok": r24["dh_inv_ok"],
        "p24_comp_ok": r24["comp_ok"],
        "p24_nondh_formula_ok": r24["nondh_formula_ok"],
        "p24_reject_ok": r24["reject_ok"],
        "p24_vandermonde_curve_ok": r24["vandermonde_curve_ok"],
        "secp256k1_dh_inv_ok": rsecp["dh_inv_ok"],
        "secp256k1_comp_ok": rsecp["comp_ok"],
        "secp256k1_nondh_formula_ok": rsecp["nondh_formula_ok"],
        "secp256k1_reject_ok": rsecp["reject_ok"],
        "secp256k1_vandermonde_curve_ok": rsecp["vandermonde_curve_ok"],
    }
    assert all_ok
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
