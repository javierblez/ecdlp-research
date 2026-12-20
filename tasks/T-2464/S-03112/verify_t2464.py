#!/usr/bin/env python3
"""
T-2464 Independent Pure-Python Stdlib Verifier:
Verifies MuSig2 two-round Schnorr multi-signatures on BOTH a certified 24-bit prime-order curve
(E/F_16777213 : y^2 = x^3 + x + 94, r = 16776623 certified via unique Hasse-interval BSGS) AND
secp256k1:
1. Naive rogue-key attack succeeds on unweighted X_naive = sum pk_i (zero victim secrets).
2. MuSig2 key-aggregation (a_i = H_agg(L, pk_i) via SHA-256) blocks the naive rogue-key attack
   (forgery rejected!) unless a hash collision a_h == a_adv occurs.
3. Single-nonce AND two-nonce (nu = 2, R = R1 + [b]R2) MuSig2 round-1/round-2 completeness,
   individual partial-signature verification, and tampered-partial rejection.
4. Two-transcript aggregate extraction ([x_agg]G = X), AGM single-run extraction ([x*]G = pk*),
   chained two-transcript + AGM rogue-key extraction to victim ECDLP, and 4-transcript no-PoP
   delinearized extraction canceling unknown rogue keys.
5. Exhaustive ZMod 19 check confirming <= 1/19 vanishing-denominator and bad-challenge counts.

Pure Python stdlib only; no o(sqrt(r)) or wall-clock performance claim.
"""
import hashlib
import json
import math
import random


def is_prime(num):
    if num < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if num % q == 0:
            return num == q
    d = num - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= num:
            continue
        x = pow(a, d, num)
        if x in (1, num - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % num
            if x == num - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(val, p):
    val %= p
    if val == 0:
        return 0
    if p == 2:
        return val
    if pow(val, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(val, (p + 1) // 4, p)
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
    t = pow(val, q, p)
    r = pow(val, (q + 1) // 2, p)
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
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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


def ec_sum(pts, p, a):
    acc = None
    for pt in pts:
        acc = ec_add(acc, pt, p, a)
    return acc


def bsgs_unique_order(P, p, a):
    bound = 2 * math.isqrt(p) + 2
    lo = p + 1 - bound
    hi = p + 1 + bound
    m = math.isqrt(hi - lo + 1) + 2
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, p, a)
    step = cur
    giant = ec_mul(lo, P, p, a)
    found = set()
    for k in range(m + 3):
        if giant in baby:
            c = lo + k * m - baby[giant]
            if lo <= c <= hi and ec_mul(c, P, p, a) is None:
                found.add(c)
        neg_g = ec_neg(giant, p)
        if neg_g in baby:
            c = lo + k * m + baby[neg_g]
            if lo <= c <= hi and ec_mul(c, P, p, a) is None:
                found.add(c)
        giant = ec_add(giant, step, p, a)
    return sorted(found)


def certify_curve(c):
    p, a, b, r, G = c["p"], c["a"], c["b"], c["r"], c["G"]
    assert is_prime(p) and is_prime(r)
    assert abs(r - (p + 1)) <= 2 * math.isqrt(p) + 1
    assert (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p == 0
    assert ec_mul(r, G, p, a) is None
    assert ec_mul(r - 1, G, p, a) == ec_neg(G, p)
    return True


def certify_24bit_curve():
    p = 16777213
    a = 1
    b = 94
    G = None
    for x in range(1, 50):
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            G = (x, y)
            break
    assert G is not None
    orders = bsgs_unique_order(G, p, a)
    assert len(orders) == 1
    c = {"name": "p24", "p": p, "a": a, "b": b, "r": orders[0], "G": G}
    certify_curve(c)
    return c


SECP256K1 = {
    "name": "secp256k1",
    "p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
    "a": 0,
    "b": 7,
    "r": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
    "G": (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    ),
}


def hash_scalar(tag, parts, r):
    h = hashlib.sha256()
    h.update(tag.encode("ascii"))
    for item in parts:
        h.update(b"|")
        h.update(str(item).encode("ascii"))
    val = int.from_bytes(h.digest(), "big") % r
    return val if val != 0 else 1


def schnorr_verify(c, X, R, e, s):
    p, a, r, G = c["p"], c["a"], c["r"], c["G"]
    lhs = ec_mul(s % r, G, p, a)
    rhs = ec_add(R, ec_mul(e % r, X, p, a), p, a)
    return lhs == rhs


def check_exhaustive_zmod19():
    r = 19
    max_vanish = 0
    for c_rogue in range(r):
        cnt = sum(1 for a_star in range(r) if (a_star + c_rogue) % r == 0)
        max_vanish = max(max_vanish, cnt)
    max_bad_e = 0
    for delta in range(r):
        for beta in range(1, r):
            cnt = sum(1 for e in range(r) if (delta + e * beta) % r == 0)
            max_bad_e = max(max_bad_e, cnt)
    return {
        "zmod19_max_vanish_a": max_vanish,
        "zmod19_max_bad_e": max_bad_e,
    }


def check_curve(c, prefix, rng, trials=8):
    p, a_c, r, G = c["p"], c["a"], c["r"], c["G"]
    n = 4
    naive_rogue_ok = 0
    musig2_blocks_rogue_ok = 0
    single_nonce_ok = 0
    two_nonce_ok = 0
    partial_reject_ok = 0
    two_tx_agg_ext_ok = 0
    agm_single_ext_ok = 0
    two_tx_agm_ext_ok = 0
    four_tx_delin_ok = 0

    for trial in range(trials):
        xs = [rng.randrange(2, r - 1) for _ in range(n)]
        pks = [ec_mul(x, G, p, a_c) for x in xs]
        assert all(ec_mul(r, pk, p, a_c) is None for pk in pks)
        L_sorted = sorted(pks)

        # 1. Naive rogue-key attack succeeds on unweighted aggregate
        victims = pks[:-1]
        alpha = rng.randrange(2, r - 1)
        pk_adv = ec_sub(ec_mul(alpha, G, p, a_c), ec_sum(victims, p, a_c), p, a_c)
        X_naive = ec_add(ec_sum(victims, p, a_c), pk_adv, p, a_c)
        k_atk = rng.randrange(2, r - 1)
        R_atk = ec_mul(k_atk, G, p, a_c)
        e_atk = hash_scalar("sig", [R_atk, X_naive, f"forged-{trial}"], r)
        s_atk = (k_atk + e_atk * alpha) % r
        if X_naive == ec_mul(alpha, G, p, a_c) and schnorr_verify(c, X_naive, R_atk, e_atk, s_atk):
            naive_rogue_ok += 1

        # 2. MuSig2 key aggregation blocks the same naive rogue key (unless a_h == a_adv collision)
        pks_rogue = victims + [pk_adv]
        L_rogue = sorted(pks_rogue)
        a_rogue = [hash_scalar("keyagg", [L_rogue, pk], r) for pk in pks_rogue]
        X_musig_rogue = ec_sum([ec_mul(a_rogue[i], pks_rogue[i], p, a_c) for i in range(n)], p, a_c)
        # Attacker trying s = k + e * a_adv * alpha fails to forge under X_musig_rogue
        e_atk2 = hash_scalar("sig", [R_atk, X_musig_rogue, f"forged-{trial}"], r)
        s_atk2 = (k_atk + e_atk2 * a_rogue[-1] * alpha) % r
        if not schnorr_verify(c, X_musig_rogue, R_atk, e_atk2, s_atk2):
            musig2_blocks_rogue_ok += 1

        # 3. Honest MuSig2 key aggregation, single-nonce & two-nonce (nu=2) completeness, partial reject
        a_coef = [hash_scalar("keyagg", [L_sorted, pk], r) for pk in pks]
        X = ec_sum([ec_mul(a_coef[i], pks[i], p, a_c) for i in range(n)], p, a_c)
        msg = f"musig2-msg-{prefix}-{trial}"

        # 3a. Single-nonce completeness + partial verification + tampered partial rejection
        k1 = [rng.randrange(2, r - 1) for _ in range(n)]
        R1_each = [ec_mul(kv, G, p, a_c) for kv in k1]
        R1_agg = ec_sum(R1_each, p, a_c)
        e1 = hash_scalar("sig", [R1_agg, X, msg], r)
        s1_each = [(k1[i] + e1 * a_coef[i] * xs[i]) % r for i in range(n)]
        partials_ok = all(
            ec_mul(s1_each[i], G, p, a_c)
            == ec_add(R1_each[i], ec_mul((e1 * a_coef[i]) % r, pks[i], p, a_c), p, a_c)
            for i in range(n)
        )
        s1_agg = sum(s1_each) % r
        if partials_ok and schnorr_verify(c, X, R1_agg, e1, s1_agg):
            single_nonce_ok += 1
        # Tampered partial rejected
        if ec_mul((s1_each[0] + 1) % r, G, p, a_c) != ec_add(
            R1_each[0], ec_mul((e1 * a_coef[0]) % r, pks[0], p, a_c), p, a_c
        ):
            partial_reject_ok += 1

        # 3b. Two-nonce (nu=2) MuSig2 completeness: R = R1 + [b]R2
        k2 = [rng.randrange(2, r - 1) for _ in range(n)]
        R2_each = [ec_mul(kv, G, p, a_c) for kv in k2]
        R2_agg = ec_sum(R2_each, p, a_c)
        b_bind = hash_scalar("nonce", [X, R1_agg, R2_agg, msg], r)
        R_eff = ec_add(R1_agg, ec_mul(b_bind, R2_agg, p, a_c), p, a_c)
        e_eff = hash_scalar("sig", [R_eff, X, msg], r)
        s2_each = [(k1[i] + b_bind * k2[i] + e_eff * a_coef[i] * xs[i]) % r for i in range(n)]
        s2_agg = sum(s2_each) % r
        if schnorr_verify(c, X, R_eff, e_eff, s2_agg):
            two_nonce_ok += 1

        # 4. Two-transcript aggregate witness extraction (same R_eff, e_eff2 != e_eff)
        e_eff2 = (e_eff + rng.randrange(1, r - 1)) % r
        s2_agg_fork = sum((k1[i] + b_bind * k2[i] + e_eff2 * a_coef[i] * xs[i]) % r for i in range(n)) % r
        assert schnorr_verify(c, X, R_eff, e_eff2, s2_agg_fork)
        x_agg_ext = ((s2_agg - s2_agg_fork) * pow((e_eff - e_eff2) % r, -1, r)) % r
        x_agg_true = sum(a_coef[i] * xs[i] for i in range(n)) % r
        if x_agg_ext == x_agg_true and ec_mul(x_agg_ext, G, p, a_c) == X:
            two_tx_agg_ext_ok += 1

        # 5. AGM single-run extraction & chained 2-transcript AGM rogue-key extraction to victim pk*
        i_star = 0
        x_star = xs[i_star]
        pk_star = pks[i_star]
        # Construct AGM rogue keys pk_j = [u_j]G + [v_j]pk* for j != 0
        u_vec = [0] + [rng.randrange(2, r - 1) for _ in range(n - 1)]
        v_vec = [0] + [rng.randrange(2, r - 1) for _ in range(n - 1)]
        pks_agm = [pk_star] + [
            ec_add(ec_mul(u_vec[j], G, p, a_c), ec_mul(v_vec[j], pk_star, p, a_c), p, a_c)
            for j in range(1, n)
        ]
        L_agm = sorted(pks_agm)
        a_agm = [hash_scalar("keyagg", [L_agm, pk], r) for pk in pks_agm]
        X_agm = ec_sum([ec_mul(a_agm[j], pks_agm[j], p, a_c) for j in range(n)], p, a_c)
        alpha_X = sum(a_agm[j] * u_vec[j] for j in range(1, n)) % r
        beta_X = (a_agm[0] + sum(a_agm[j] * v_vec[j] for j in range(1, n))) % r
        assert beta_X != 0
        assert X_agm == ec_add(ec_mul(alpha_X, G, p, a_c), ec_mul(beta_X, pk_star, p, a_c), p, a_c)

        # Single-run AGM forgery with R_agm = [gamma]G + [delta]pk*
        gamma = rng.randrange(2, r - 1)
        delta = rng.randrange(2, r - 1)
        R_agm = ec_add(ec_mul(gamma, G, p, a_c), ec_mul(delta, pk_star, p, a_c), p, a_c)
        e_agm = hash_scalar("sig", [R_agm, X_agm, f"agm-{trial}"], r)
        while (delta + e_agm * beta_X) % r == 0:
            e_agm = (e_agm + 1) % r
        s_agm = (gamma + delta * x_star + e_agm * (alpha_X + beta_X * x_star)) % r
        assert schnorr_verify(c, X_agm, R_agm, e_agm, s_agm)
        x_single = ((s_agm - gamma - e_agm * alpha_X) * pow((delta + e_agm * beta_X) % r, -1, r)) % r
        if x_single == x_star and ec_mul(x_single, G, p, a_c) == pk_star:
            agm_single_ext_ok += 1

        # Chained two-transcript + AGM extraction
        e_agm2 = (e_agm + rng.randrange(1, r - 1)) % r
        s_agm2 = (gamma + delta * x_star + e_agm2 * (alpha_X + beta_X * x_star)) % r
        assert schnorr_verify(c, X_agm, R_agm, e_agm2, s_agm2)
        x_agg_a = ((s_agm - s_agm2) * pow((e_agm - e_agm2) % r, -1, r)) % r
        x_chain = ((x_agg_a - alpha_X) * pow(beta_X, -1, r)) % r
        if x_chain == x_star and ec_mul(x_chain, G, p, a_c) == pk_star:
            two_tx_agm_ext_ok += 1

        # 6. Full 4-transcript (2x2 forked) no-PoP, no-AGM delinearized extraction (cancels unknown rogue keys)
        a_agm_f2 = a_agm[:]
        a_agm_f2[0] = (a_agm[0] + rng.randrange(1, r - 1)) % r
        X_agm_f2 = ec_sum([ec_mul(a_agm_f2[j], pks_agm[j], p, a_c) for j in range(n)], p, a_c)
        x_agg_f2_true = (alpha_X + (a_agm_f2[0] + sum(a_agm_f2[j] * v_vec[j] for j in range(1, n))) * x_star) % r
        k_f2 = rng.randrange(2, r - 1)
        R_f2 = ec_mul(k_f2, G, p, a_c)
        e_f2_a = rng.randrange(1, r)
        e_f2_b = (e_f2_a + rng.randrange(1, r - 1)) % r
        s_f2_a = (k_f2 + e_f2_a * x_agg_f2_true) % r
        s_f2_b = (k_f2 + e_f2_b * x_agg_f2_true) % r
        assert schnorr_verify(c, X_agm_f2, R_f2, e_f2_a, s_f2_a)
        assert schnorr_verify(c, X_agm_f2, R_f2, e_f2_b, s_f2_b)
        x_agg_b = ((s_f2_a - s_f2_b) * pow((e_f2_a - e_f2_b) % r, -1, r)) % r
        x_delin = ((x_agg_a - x_agg_b) * pow((a_agm[0] - a_agm_f2[0]) % r, -1, r)) % r
        if x_delin == x_star and ec_mul(x_delin, G, p, a_c) == pk_star:
            four_tx_delin_ok += 1

    return {
        f"{prefix}_naive_rogue_ok": naive_rogue_ok,
        f"{prefix}_musig2_blocks_rogue_ok": musig2_blocks_rogue_ok,
        f"{prefix}_single_nonce_ok": single_nonce_ok,
        f"{prefix}_two_nonce_ok": two_nonce_ok,
        f"{prefix}_partial_reject_ok": partial_reject_ok,
        f"{prefix}_two_tx_agg_ext_ok": two_tx_agg_ext_ok,
        f"{prefix}_agm_single_ext_ok": agm_single_ext_ok,
        f"{prefix}_two_tx_agm_ext_ok": two_tx_agm_ext_ok,
        f"{prefix}_four_tx_delin_ok": four_tx_delin_ok,
    }


def main():
    p24 = certify_24bit_curve()
    assert certify_curve(SECP256K1)

    rng = random.Random(202612202464)
    res = {
        "curves_certified": 2,
        "p24_p": p24["p"],
        "p24_r": p24["r"],
        "p24_r_bits": p24["r"].bit_length(),
        "secp256k1_r_bits": SECP256K1["r"].bit_length(),
    }
    res.update(check_exhaustive_zmod19())
    res.update(check_curve(p24, "p24", rng, trials=10))
    res.update(check_curve(SECP256K1, "secp", rng, trials=6))

    all_passed = (
        res["curves_certified"] == 2
        and res["zmod19_max_vanish_a"] == 1
        and res["zmod19_max_bad_e"] == 1
        and all(
            res[f"{pref}_{k}"] == exp
            for pref, exp in (("p24", 10), ("secp", 6))
            for k in (
                "naive_rogue_ok",
                "musig2_blocks_rogue_ok",
                "single_nonce_ok",
                "two_nonce_ok",
                "partial_reject_ok",
                "two_tx_agg_ext_ok",
                "agm_single_ext_ok",
                "two_tx_agm_ext_ok",
                "four_tx_delin_ok",
            )
        )
    )
    res["all_passed"] = all_passed
    assert all_passed, "Verification failed"
    print(json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
