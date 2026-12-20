#!/usr/bin/env python3
"""
T-2466 Independent Pure-Python Stdlib Verifier:
1. Exhaustive Blind Schnorr perfect blindness over ZMod 7 (49 valid transcripts x 49 blinding
   pairs = 2,401 checks; plus all 49 x 49 = 2,401 (transcript, signature) pairs verifying exact
   singleton linking fiber card = 1 and zero statistical distance).
2. Exhaustive ROS collision-failure bound over ZMod 7, l = 3 (7^6 = 117,649 challenge pairs:
   exact failure count 43,561 / 117,649 = 127 / 343 <= 3 / 7, plus exact binary ROS solver
   check across all 74,088 non-colliding pairs x all 7 target challenges c* = 518,616 checks).
3. Genuine adaptive EUROCRYPT 2021 Benhamouda-Lepoint-Loss-Orru-Raykova binary ROS attacks on:
   - Certified 24-bit prime-order curve E/F_16777213 : y^2 = x^3 + x + 94 (r = 16776623,
     certified via unique Hasse-interval BSGS): 24 concurrent sessions -> 25 valid signatures
     with c* = H(R*, m*) computed AFTER fixing R* = sum [rho_j]R_j and adaptively solved via
     binary bit decomposition of (c* - offset) mod r!
   - secp256k1: 256 concurrent sessions -> 257 valid signatures with genuine adaptive
     c* = H(R*, m*) solved via 256-bit binary decomposition!
   - Both curves also verify single-session two-transcript ECDLP extraction and tampered-sig
     rejection.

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


def check_blindness_zmod7():
    r = 7
    x = 3
    Q = x % r
    valid_sigs = [(R, c, (R + c * x) % r) for R in range(r) for c in range(r)]
    assert len(valid_sigs) == 49
    # Forward blinding check across all 49 transcripts x 49 (alpha, beta) = 2,401 pairs
    pairs = 0
    complete_ok = True
    dists = []
    for R, c, s in valid_sigs:
        hist = {}
        for alpha in range(r):
            for beta in range(r):
                Rp = (R + alpha + beta * Q) % r
                cp = (c - beta) % r
                sp = (s + alpha) % r
                pairs += 1
                if sp != (Rp + cp * Q) % r:
                    complete_ok = False
                if (alpha, beta) != ((sp - s) % r, (c - cp) % r):
                    complete_ok = False
                sig = (Rp, cp, sp)
                hist[sig] = hist.get(sig, 0) + 1
        dists.append(hist)
    # Exact singleton fiber & zero statistical distance across all 49 x 49 pairs
    singleton_ok = all(len(h) == 49 and all(v == 1 for v in h.values()) for h in dists)
    tvd_zero = all(h == dists[0] for h in dists)
    return {
        "blind_zmod7_pairs": pairs,
        "blind_zmod7_complete_ok": complete_ok,
        "blind_zmod7_singleton_fiber": singleton_ok,
        "blind_zmod7_tvd_zero": tvd_zero,
    }


def check_ros_zmod7_l3():
    r = 7
    l = 3
    assert r <= (1 << l)
    tot = 0
    fail = 0
    solver_checks = 0
    solver_ok = True
    # Precompute modular inverses mod 7
    invs = [0] + [pow(d, -1, r) for d in range(1, r)]
    for c00 in range(r):
        for c10 in range(r):
            d0 = (c10 - c00) % r
            for c01 in range(r):
                for c11 in range(r):
                    d1 = (c11 - c01) % r
                    for c02 in range(r):
                        for c12 in range(r):
                            d2 = (c12 - c02) % r
                            tot += 1
                            if d0 == 0 or d1 == 0 or d2 == 0:
                                fail += 1
                                continue
                            rho0 = invs[d0]
                            rho1 = (2 * invs[d1]) % r
                            rho2 = (4 * invs[d2]) % r
                            off = (rho0 * c00 + rho1 * c01 + rho2 * c02) % r
                            for c_star in range(r):
                                target = (c_star - off) % r
                                ch0 = c10 if (target & 1) else c00
                                ch1 = c11 if (target & 2) else c01
                                ch2 = c12 if (target & 4) else c02
                                lhs = (rho0 * ch0 + rho1 * ch1 + rho2 * ch2) % r
                                solver_checks += 1
                                if lhs != c_star:
                                    solver_ok = False
    return {
        "ros_zmod7_tuples": tot,
        "ros_zmod7_fail_count": fail,
        "ros_zmod7_fail_frac": round(fail / tot, 6),
        "ros_zmod7_bound_l_over_r": round(l / r, 6),
        "ros_zmod7_bound_holds": fail * r <= l * tot,
        "ros_zmod7_solver_checks": solver_checks,
        "ros_zmod7_solver_ok": solver_ok,
    }


def hash_scalar(tag, parts, r):
    h = hashlib.sha256()
    h.update(tag.encode("ascii"))
    for item in parts:
        h.update(b"|")
        h.update(str(item).encode("ascii"))
    return int.from_bytes(h.digest(), "big") % r


def run_adaptive_binary_ros_attack(c, prefix, seed_tag):
    """
    Genuine EUROCRYPT 2021 adaptive binary ROS attack:
    1. Open l = r.bit_length() concurrent sessions; receive R_j = [k_j]G from signer.
    2. For each session j, compute two distinct hash challenges c0_j = H(R_j, m_j, 0) and
       c1_j = H(R_j, m_j, 1), and compute rho_j = 2^j * (c1_j - c0_j)^-1 mod r.
    3. Compute the forged commitment R* = sum [rho_j]R_j FIRST, and query the hash oracle on
       the forged message m* to obtain target c* = H(R*, m*) AFTER R* is fixed!
    4. Decompose target = (c* - sum rho_j * c0_j) mod r into its l binary bits b_j = (target >> j) & 1,
       select adaptive session challenge c_j = c1_j if b_j else c0_j, and query the signer for s_j.
    5. Verify all l session signatures AND the (l+1)-th forged signature (R*, c* = H(R*, m*), s*)
       on m*, plus tampered-signature rejection and single-session two-transcript ECDLP extraction.
    """
    p, a, r, G = c["p"], c["a"], c["r"], c["G"]
    l = r.bit_length()
    assert r <= (1 << l)
    rng = random.Random(seed_tag)
    x = rng.randrange(2, r - 1)
    Q = ec_mul(x, G, p, a)
    assert ec_mul(r, Q, p, a) is None

    # Round 1: signer opens l concurrent sessions with nonces k_j -> R_j = [k_j]G
    ks = [rng.randrange(2, r - 1) for _ in range(l)]
    Rs = [ec_mul(k, G, p, a) for k in ks]

    # Attacker forms two hash challenges per session (distinct message branches 0 and 1)
    c0s = []
    c1s = []
    rhos = []
    R_star = None
    pow2 = 1
    for j in range(l):
        c0 = hash_scalar("ros_ch", [seed_tag, Rs[j], f"msg-{j}-0"], r)
        c1 = hash_scalar("ros_ch", [seed_tag, Rs[j], f"msg-{j}-1"], r)
        assert c0 != c1, "Hash collision in challenge pair"
        rho = (pow2 * pow((c1 - c0) % r, -1, r)) % r
        c0s.append(c0)
        c1s.append(c1)
        rhos.append(rho)
        R_star = ec_add(R_star, ec_mul(rho, Rs[j], p, a), p, a)
        pow2 = (pow2 * 2) % r

    # Target forged challenge c* = H(R*, m*) computed AFTER R* is fixed!
    m_star = f"FORGED-MESSAGE-{seed_tag}"
    c_star = hash_scalar("ros_forge", [seed_tag, R_star, m_star], r)
    offset = sum(rhos[j] * c0s[j] for j in range(l)) % r
    target_int = (c_star - offset) % r
    assert 0 <= target_int < r <= (1 << l)

    # Adaptive bit-selected session challenges & honest signer responses
    cs = []
    ss = []
    sessions_ok = 0
    for j in range(l):
        bit = (target_int >> j) & 1
        cj = c1s[j] if bit else c0s[j]
        sj = (ks[j] + cj * x) % r
        cs.append(cj)
        ss.append(sj)
        # Verify each of the l session signatures
        if ec_mul(sj, G, p, a) == ec_add(Rs[j], ec_mul(cj, Q, p, a), p, a):
            sessions_ok += 1

    # Verify exact ROS linear equation sum rho_j * c_j == c* = H(R*, m*)
    ros_sum = sum(rhos[j] * cs[j] for j in range(l)) % r
    ros_eq_ok = (ros_sum == c_star)

    # Form the (l+1)-th forged signature on m* (without using x!)
    s_star = sum(rhos[j] * ss[j] for j in range(l)) % r
    forgery_ok = ec_mul(s_star, G, p, a) == ec_add(R_star, ec_mul(c_star, Q, p, a), p, a)
    tamper_reject_ok = ec_mul((s_star + 1) % r, G, p, a) != ec_add(R_star, ec_mul(c_star, Q, p, a), p, a)

    # Single-session two-transcript ECDLP rewinding contrast
    k_rw = rng.randrange(2, r - 1)
    R_rw = ec_mul(k_rw, G, p, a)
    cA = rng.randrange(1, r)
    cB = (cA + rng.randrange(1, r - 1)) % r
    sA = (k_rw + cA * x) % r
    sB = (k_rw + cB * x) % r
    assert ec_mul(sA, G, p, a) == ec_add(R_rw, ec_mul(cA, Q, p, a), p, a)
    assert ec_mul(sB, G, p, a) == ec_add(R_rw, ec_mul(cB, Q, p, a), p, a)
    x_ext = ((sA - sB) * pow((cA - cB) % r, -1, r)) % r
    two_tx_ok = (x_ext == x and ec_mul(x_ext, G, p, a) == Q)

    return {
        f"{prefix}_sessions": l,
        f"{prefix}_sigs_total": l + 1,
        f"{prefix}_sessions_verified": sessions_ok,
        f"{prefix}_ros_eq_ok": ros_eq_ok,
        f"{prefix}_forgery_ok": forgery_ok,
        f"{prefix}_tamper_reject_ok": tamper_reject_ok,
        f"{prefix}_two_tx_ecdlp_ok": two_tx_ok,
    }


def main():
    p24 = certify_24bit_curve()
    assert certify_curve(SECP256K1)

    res = {
        "curves_certified": 2,
        "p24_p": p24["p"],
        "p24_r": p24["r"],
        "p24_r_bits": p24["r"].bit_length(),
        "secp256k1_r_bits": SECP256K1["r"].bit_length(),
    }
    res.update(check_blindness_zmod7())
    res.update(check_ros_zmod7_l3())
    res.update(run_adaptive_binary_ros_attack(p24, "p24", 202612202466))
    res.update(run_adaptive_binary_ros_attack(SECP256K1, "secp", 202612202566))

    all_passed = (
        res["curves_certified"] == 2
        and res["blind_zmod7_pairs"] == 2401
        and res["blind_zmod7_complete_ok"]
        and res["blind_zmod7_singleton_fiber"]
        and res["blind_zmod7_tvd_zero"]
        and res["ros_zmod7_tuples"] == 117649
        and res["ros_zmod7_fail_count"] == 43561
        and res["ros_zmod7_bound_holds"]
        and res["ros_zmod7_solver_checks"] == 518616
        and res["ros_zmod7_solver_ok"]
        and res["p24_sessions"] == 24
        and res["p24_sigs_total"] == 25
        and res["p24_sessions_verified"] == 24
        and res["p24_ros_eq_ok"]
        and res["p24_forgery_ok"]
        and res["p24_tamper_reject_ok"]
        and res["p24_two_tx_ecdlp_ok"]
        and res["secp_sessions"] == 256
        and res["secp_sigs_total"] == 257
        and res["secp_sessions_verified"] == 256
        and res["secp_ros_eq_ok"]
        and res["secp_forgery_ok"]
        and res["secp_tamper_reject_ok"]
        and res["secp_two_tx_ecdlp_ok"]
    )
    res["all_passed"] = all_passed
    assert all_passed, "Verification failed"
    print(json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
