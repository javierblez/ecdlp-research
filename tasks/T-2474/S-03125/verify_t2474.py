#!/usr/bin/env python3
"""
T-2474 Independent Pure-Python Stdlib Verifier:
1. Exhaustive ZMod 7 pre-signature HVZK (49 (x, c) pairs x 49 transcript checks = 2,401 checks;
   exact zero TVD between real and simulated pre-signatures).
2. Exhaustive ZMod 7 PTLC hop-unlinkability bijections (1-hop: 49/49; 3-hop: 2,401/2,401
   forward & inverse round-trip + conditioned zero-TVD across distinct starting secrets t0 != t0').
3. On-curve checks on BOTH a certified 24-bit prime-order curve (E/F_16777213 : y^2 = x^3 + x + 94,
   r = 16776623 certified via unique Hasse-interval BSGS) AND secp256k1:
   - Adaptor pre-sign & adapt completeness, exact witness extraction ([s - s_tilde]P = T and
     s - s_tilde = t), tampered-signature rejection, and two-transcript ECDLP extraction.
   - 2-party scriptless cross-chain atomic swap fairness (Chain A pre-sig + adapt -> Chain B
     witness extraction + completion).
   - 5-hop decorrelated Lightning PTLC backward cascade: hop-by-hop witness extraction from
     hop k completed signature -> subtract delta_{k-1} -> settle hop k-1 pre-signature all the
     way back to hop 0!

Pure Python stdlib only; no o(sqrt(r)) or wall-clock performance claim.
"""
import hashlib
import itertools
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
    p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
    assert is_prime(p) and is_prime(r)
    assert abs(r - (p + 1)) <= 2 * math.isqrt(p) + 1
    assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
    assert ec_mul(r, P, p, a) is None
    assert ec_mul(r - 1, P, p, a) == ec_neg(P, p)
    return True


def certify_24bit_curve():
    p = 16777213
    a = 1
    b = 94
    P = None
    for x in range(1, 50):
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            P = (x, y)
            break
    assert P is not None
    orders = bsgs_unique_order(P, p, a)
    assert len(orders) == 1
    c = {"name": "p24", "p": p, "a": a, "b": b, "r": orders[0], "P": P}
    certify_curve(c)
    return c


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


def check_zmod7_hvzk_and_ptlc():
    r = 7
    # 1. Exhaustive pre-signature HVZK zero TVD over all 49 (x, c) pairs
    hvzk_checks = 0
    hvzk_ok = True
    for x in range(r):
        for c in range(r):
            real_hist = {}
            sim_hist = {}
            for k in range(r):
                tx = (k, (k + c * x) % r)
                real_hist[tx] = real_hist.get(tx, 0) + 1
            for s in range(r):
                tx = ((s - c * x) % r, s)
                sim_hist[tx] = sim_hist.get(tx, 0) + 1
            if real_hist != sim_hist:
                hvzk_ok = False
            for u in range(r):
                for v in range(r):
                    hvzk_checks += 1
                    if real_hist.get((u, v), 0) != sim_hist.get((u, v), 0):
                        hvzk_ok = False

    # 2. Exhaustive 1-hop & 3-hop PTLC unlinkability bijections + conditioned zero-TVD
    def check_hops(n):
        dists_by_t0 = []
        roundtrip_ok = True
        for t0 in range(r):
            hist = {}
            for deltas in itertools.product(range(r), repeat=n):
                hops = []
                acc = t0
                for d in deltas:
                    acc = (acc + d) % r
                    hops.append(acc)
                tup = tuple(hops)
                # Explicit inverse check
                inv = tuple(
                    (tup[k] - (t0 if k == 0 else tup[k - 1])) % r for k in range(n)
                )
                if inv != deltas:
                    roundtrip_ok = False
                hist[tup] = hist.get(tup, 0) + 1
            dists_by_t0.append(hist)
        bijection_ok = all(
            len(h) == r ** n and all(v == 1 for v in h.values()) for h in dists_by_t0
        )
        tvd_zero = all(h == dists_by_t0[0] for h in dists_by_t0)
        return roundtrip_ok and bijection_ok and tvd_zero

    return {
        "zmod7_hvzk_pairs": 49,
        "zmod7_hvzk_checks": hvzk_checks,
        "zmod7_hvzk_zero_tvd": hvzk_ok,
        "zmod7_ptlc_1hop_unlink_ok": check_hops(1),
        "zmod7_ptlc_3hop_unlink_ok": check_hops(3),
    }


def hash_scalar(tag, parts, r):
    h = hashlib.sha256()
    h.update(tag.encode("ascii"))
    for item in parts:
        h.update(b"|")
        h.update(str(item).encode("ascii"))
    return int.from_bytes(h.digest(), "big") % r


def schnorr_verify(c, Q, R, ch, s):
    p, a, r, P = c["p"], c["a"], c["r"], c["P"]
    return ec_mul(s % r, P, p, a) == ec_add(R, ec_mul(ch % r, Q, p, a), p, a)


def check_curve(c, prefix, rng, trials=6):
    p, a, r, P = c["p"], c["a"], c["r"], c["P"]
    swap_ok = 0
    tamper_reject_ok = 0
    two_tx_ecdlp_ok = 0
    ptlc_5hop_ok = 0

    for trial in range(trials):
        # 1. 2-party scriptless cross-chain atomic swap
        xA = rng.randrange(2, r - 1)
        xB = rng.randrange(2, r - 1)
        QA = ec_mul(xA, P, p, a)
        QB = ec_mul(xB, P, p, a)
        t = rng.randrange(2, r - 1)
        T = ec_mul(t, P, p, a)
        kA = rng.randrange(2, r - 1)
        RA = ec_mul(kA, P, p, a)
        cA = hash_scalar("swapA", [prefix, trial, QA, ec_add(RA, T, p, a)], r)
        stA = (kA + cA * xA) % r
        kB = rng.randrange(2, r - 1)
        RB = ec_mul(kB, P, p, a)
        cB = hash_scalar("swapB", [prefix, trial, QB, ec_add(RB, T, p, a)], r)
        stB = (kB + cB * xB) % r

        preA = schnorr_verify(c, QA, RA, cA, stA)
        preB = schnorr_verify(c, QB, RB, cB, stB)
        # Alice completes on Chain A
        sA = (stA + t) % r
        compA = schnorr_verify(c, QA, ec_add(RA, T, p, a), cA, sA)
        # Bob extracts t_rec from Chain A and completes Chain B
        t_rec = (sA - stA) % r
        sB = (stB + t_rec) % r
        compB = schnorr_verify(c, QB, ec_add(RB, T, p, a), cB, sB)
        if preA and preB and compA and compB and t_rec == t and ec_mul(t_rec, P, p, a) == T:
            swap_ok += 1
        if not schnorr_verify(c, QB, ec_add(RB, T, p, a), cB, (sB + 1) % r):
            tamper_reject_ok += 1

        # 2. Two-transcript special-soundness ECDLP extraction
        cA2 = (cA + rng.randrange(1, r - 1)) % r
        stA2 = (kA + cA2 * xA) % r
        assert schnorr_verify(c, QA, RA, cA2, stA2)
        x_ext = ((stA - stA2) * pow((cA - cA2) % r, -1, r)) % r
        if x_ext == xA and ec_mul(x_ext, P, p, a) == QA:
            two_tx_ecdlp_ok += 1

        # 3. 5-hop decorrelated Lightning PTLC backward cascade (hop-by-hop signature extraction!)
        n_hops = 5
        t0 = rng.randrange(2, r - 1)
        T0 = ec_mul(t0, P, p, a)
        deltas = [rng.randrange(2, r - 1) for _ in range(n_hops)]
        # Build adaptor points T_0 .. T_5
        Ts = [T0]
        for j in range(n_hops):
            Ts.append(ec_add(Ts[-1], ec_mul(deltas[j], P, p, a), p, a))
        # Each hop k in 0..5 has its own key, nonce, challenge, and pre-signature
        Q_h, R_h, c_h, st_h = [], [], [], []
        pre_all = True
        for k in range(n_hops + 1):
            xk = rng.randrange(2, r - 1)
            kk = rng.randrange(2, r - 1)
            Qk = ec_mul(xk, P, p, a)
            Rk = ec_mul(kk, P, p, a)
            ck = hash_scalar("ptlc", [prefix, trial, k, Qk, ec_add(Rk, Ts[k], p, a)], r)
            stk = (kk + ck * xk) % r
            if not schnorr_verify(c, Qk, Rk, ck, stk):
                pre_all = False
            Q_h.append(Qk)
            R_h.append(Rk)
            c_h.append(ck)
            st_h.append(stk)
        # Final receiver unlocks hop 5 using t_5 = t_0 + sum deltas
        t_final = (t0 + sum(deltas)) % r
        s_curr = (st_h[n_hops] + t_final) % r
        cascade_ok = pre_all and schnorr_verify(
            c, Q_h[n_hops], ec_add(R_h[n_hops], Ts[n_hops], p, a), c_h[n_hops], s_curr
        )
        # Backward hop-by-hop cascade from k = 5 down to 0
        for k in range(n_hops, 0, -1):
            tk_extracted = (s_curr - st_h[k]) % r
            if ec_mul(tk_extracted, P, p, a) != Ts[k]:
                cascade_ok = False
            t_prev = (tk_extracted - deltas[k - 1]) % r
            if ec_mul(t_prev, P, p, a) != Ts[k - 1]:
                cascade_ok = False
            s_prev = (st_h[k - 1] + t_prev) % r
            if not schnorr_verify(
                c, Q_h[k - 1], ec_add(R_h[k - 1], Ts[k - 1], p, a), c_h[k - 1], s_prev
            ):
                cascade_ok = False
            s_curr = s_prev
        if cascade_ok and (s_curr - st_h[0]) % r == t0:
            ptlc_5hop_ok += 1

    return {
        f"{prefix}_swap_ok": swap_ok,
        f"{prefix}_tamper_reject_ok": tamper_reject_ok,
        f"{prefix}_two_tx_ecdlp_ok": two_tx_ecdlp_ok,
        f"{prefix}_ptlc_5hop_ok": ptlc_5hop_ok,
    }


def main():
    p24 = certify_24bit_curve()
    assert certify_curve(SECP256K1)

    rng = random.Random(202612202474)
    res = {
        "curves_certified": 2,
        "p24_p": p24["p"],
        "p24_r": p24["r"],
        "p24_r_bits": p24["r"].bit_length(),
        "secp256k1_r_bits": SECP256K1["r"].bit_length(),
    }
    res.update(check_zmod7_hvzk_and_ptlc())
    res.update(check_curve(p24, "p24", rng, trials=8))
    res.update(check_curve(SECP256K1, "secp", rng, trials=5))

    all_passed = (
        res["curves_certified"] == 2
        and res["zmod7_hvzk_pairs"] == 49
        and res["zmod7_hvzk_checks"] == 2401
        and res["zmod7_hvzk_zero_tvd"]
        and res["zmod7_ptlc_1hop_unlink_ok"]
        and res["zmod7_ptlc_3hop_unlink_ok"]
        and all(
            res[f"{pref}_{k}"] == exp
            for pref, exp in (("p24", 8), ("secp", 5))
            for k in ("swap_ok", "tamper_reject_ok", "two_tx_ecdlp_ok", "ptlc_5hop_ok")
        )
    )
    res["all_passed"] = all_passed
    assert all_passed, "Verification failed"
    print(json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
