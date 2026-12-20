#!/usr/bin/env python3
"""
T-2434 Companion Pure-Python Stdlib Verifier:
1. Exhaustive Shamir (t, n) information-theoretic perfect secrecy verification over small
   prime fields (r=5 with t=3, coalitions |T|=1 and |T|=2; r=7 with t=3, |T|=2):
   enumerates ALL r^t polynomials, checks that for every coalition T (0 not in T) and every
   observed share vector y, every candidate secret s in F_r has IDENTICAL exact count
   r^(t - 1 - |T|) and exact rational posterior Fraction(1, r), plus Lagrange interpolation
   reconstruction and sum(lambda_i) == 1 across all subsets.
2. Full 3-of-5 multi-dealer joint DKG + Feldman VSS + FROST two-nonce threshold Schnorr
   across ALL C(5, 3) = 10 signing subsets + cheater rejection (both Feldman VSS corrupted
   share rejection AND FROST identifiable abort for corrupted partial signature) + exact
   two-transcript special-soundness ECDLP extraction (verifying [x_rec]P == Q and r*Q == O)
   on BOTH:
   - a freshly certified 24-bit prime-order curve (p = 16777213, a = 1, b = 94, r = 16776623)
   - secp256k1 (p = 2^256 - 2^32 - 977, a = 0, b = 7, r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141)
"""
import hashlib
import itertools
import json
import math
import random
from fractions import Fraction


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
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


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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


def ec_mul(k, P, p, a):
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p, a)
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R


def ec_sum(points, p, a):
    acc = None
    for pt in points:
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


def lagrange_coeff_at_zero(subset, i, r):
    num = 1
    den = 1
    for j in subset:
        if j != i:
            num = (num * (-j)) % r
            den = (den * (i - j)) % r
    return (num * pow(den, -1, r)) % r


def eval_poly(coeffs, x, r):
    acc = 0
    xp = 1
    for c in coeffs:
        acc = (acc + c * xp) % r
        xp = (xp * x) % r
    return acc


def hash_to_scalar(tag, parts, r):
    h = hashlib.sha256()
    h.update(tag.encode("utf-8"))
    for item in parts:
        h.update(b"|")
        h.update(str(item).encode("utf-8"))
    val = int.from_bytes(h.digest(), "big") % r
    return val if val != 0 else 1


def verify_exhaustive_shamir():
    # Exhaustive check on (r=5, t=3, |T| in {1, 2}) and (r=7, t=3, |T|=2)
    configs = [(5, 3, 1), (5, 3, 2), (7, 3, 2)]
    all_counts_uniform = True
    all_posteriors_inv_r = True
    lagrange_sum_one_ok = True
    lagrange_recon_ok = True
    coalitions_checked = 0

    for r, t, k_coal in configs:
        nonzero = list(range(1, r))
        all_polys = list(itertools.product(range(r), repeat=t))
        expected_per_secret = r ** (t - 1 - k_coal)
        for T in itertools.combinations(nonzero, k_coal):
            coalitions_checked += 1
            by_view = {}
            for coeffs in all_polys:
                view = tuple(eval_poly(coeffs, x, r) for x in T)
                s = coeffs[0]
                if view not in by_view:
                    by_view[view] = [0] * r
                by_view[view][s] += 1
            for view, counts in by_view.items():
                total = sum(counts)
                for s in range(r):
                    if counts[s] != expected_per_secret:
                        all_counts_uniform = False
                    if Fraction(counts[s], total) != Fraction(1, r):
                        all_posteriors_inv_r = False

        # Exhaustive Lagrange checks on all t-element subsets of F_r \ {0}
        rng = random.Random(2434 + r)
        for S in itertools.combinations(nonzero, t):
            lams = [lagrange_coeff_at_zero(S, i, r) for i in S]
            if sum(lams) % r != 1:
                lagrange_sum_one_ok = False
            for _ in range(5):
                coeffs = [rng.randrange(0, r) for _ in range(t)]
                recon = sum(eval_poly(coeffs, i, r) * lam for i, lam in zip(S, lams)) % r
                if recon != coeffs[0]:
                    lagrange_recon_ok = False

    return {
        "shamir_coalitions_checked": coalitions_checked,
        "shamir_counts_uniform_exact": all_counts_uniform,
        "shamir_posteriors_inv_r_exact": all_posteriors_inv_r,
        "lagrange_sum_one_exact": lagrange_sum_one_ok,
        "lagrange_recon_exact": lagrange_recon_ok,
    }


def run_protocol_suite(name, p, a, b, r, P, seed, do_bsgs=False):
    # Curve certification
    assert is_prime(p) and is_prime(r)
    assert (4 * a * a * a + 27 * b * b) % p != 0
    assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
    assert ec_mul(r, P, p, a) is None
    if do_bsgs:
        orders = bsgs_unique_order(P, p, a)
        assert orders == [r] and r > 4 * math.isqrt(p)

    rng = random.Random(seed)
    t, n = 3, 5
    participants = [1, 2, 3, 4, 5]

    # 1. Multi-dealer 3-of-5 Joint DKG + Feldman VSS
    dealer_polys = {}
    dealer_commits = {}
    for d in participants:
        coeffs = [rng.randrange(1, r) for _ in range(t)]
        dealer_polys[d] = coeffs
        dealer_commits[d] = [ec_mul(c, P, p, a) for c in coeffs]

    # Individual Feldman VSS verification for all 25 dealer->recipient shares
    vss_honest_ok = 0
    vss_cheater_rejected = 0
    for d in participants:
        C_d = dealer_commits[d]
        for i in participants:
            s_di = eval_poly(dealer_polys[d], i, r)
            rhs = ec_sum([ec_mul(pow(i, k, r), C_d[k], p, a) for k in range(t)], p, a)
            assert ec_mul(s_di, P, p, a) == rhs
            vss_honest_ok += 1
            # Corrupted share must fail verification
            bad_s = (s_di + 1) % r
            assert ec_mul(bad_s, P, p, a) != rhs
            vss_cheater_rejected += 1

    # Aggregated DKG secret polynomial, joint commitments, joint shares, joint PK Q
    joint_coeffs = [sum(dealer_polys[d][k] for d in participants) % r for k in range(t)]
    joint_commits = [ec_sum([dealer_commits[d][k] for d in participants], p, a) for k in range(t)]
    Q = joint_commits[0]
    secret_x = joint_coeffs[0]
    assert Q == ec_mul(secret_x, P, p, a)
    assert ec_mul(r, Q, p, a) is None  # Prime-order subgroup check r*Q == O

    joint_shares = {}
    pub_shares = {}
    for i in participants:
        s_i = sum(eval_poly(dealer_polys[d], i, r) for d in participants) % r
        joint_shares[i] = s_i
        pub_shares[i] = ec_mul(s_i, P, p, a)
        # Joint Feldman VSS verification
        rhs = ec_sum([ec_mul(pow(i, k, r), joint_commits[k], p, a) for k in range(t)], p, a)
        assert pub_shares[i] == rhs

    # 2. All C(5,3) = 10 subsets: Lagrange-in-exponent PK + FROST signing + identifiable abort
    subsets = list(itertools.combinations(participants, t))
    assert len(subsets) == 10
    lagrange_pk_ok = 0
    frost_subsets_ok = 0
    frost_abort_detected = 0

    for S in subsets:
        lams = {i: lagrange_coeff_at_zero(S, i, r) for i in S}
        assert sum(lams.values()) % r == 1
        # Lagrange-in-the-exponent PK reconstruction
        Q_rec = ec_sum([ec_mul(lams[i], pub_shares[i], p, a) for i in S], p, a)
        assert Q_rec == Q
        lagrange_pk_ok += 1

        # FROST two-nonce commitment round
        msg = "T-2434-FROST-%s-%s" % (name, S)
        nonces = {}
        D_pts = {}
        E_pts = {}
        for i in S:
            d_i = rng.randrange(1, r)
            e_i = rng.randrange(1, r)
            nonces[i] = (d_i, e_i)
            D_pts[i] = ec_mul(d_i, P, p, a)
            E_pts[i] = ec_mul(e_i, P, p, a)

        bind_ctx = [(i, D_pts[i], E_pts[i]) for i in S]
        rhos = {i: hash_to_scalar("FROST-rho", [msg, i, bind_ctx], r) for i in S}
        R_pts = {i: ec_add(D_pts[i], ec_mul(rhos[i], E_pts[i], p, a), p, a) for i in S}
        R = ec_sum([R_pts[i] for i in S], p, a)
        ch = hash_to_scalar("FROST-ch", [R, Q, msg], r)

        # Partial signatures + individual accountability + identifiable abort check
        z_parts = {}
        for i in S:
            d_i, e_i = nonces[i]
            z_i = (d_i + rhos[i] * e_i + ch * lams[i] * joint_shares[i]) % r
            z_parts[i] = z_i
            lhs_i = ec_mul(z_i, P, p, a)
            rhs_i = ec_add(R_pts[i], ec_mul((ch * lams[i]) % r, pub_shares[i], p, a), p, a)
            assert lhs_i == rhs_i

        # Corrupt one signer's partial signature -> identifiable abort must catch exact cheater
        cheater = S[0]
        bad_z = (z_parts[cheater] + 1) % r
        rhs_cheat = ec_add(
            R_pts[cheater],
            ec_mul((ch * lams[cheater]) % r, pub_shares[cheater], p, a),
            p,
            a,
        )
        assert ec_mul(bad_z, P, p, a) != rhs_cheat
        frost_abort_detected += 1

        # Aggregated FROST signature verifies as standard Schnorr: [z]P == R + [ch]Q
        z = sum(z_parts.values()) % r
        assert ec_mul(z, P, p, a) == ec_add(R, ec_mul(ch, Q, p, a), p, a)
        frost_subsets_ok += 1

    # 3. Exact Two-Transcript Special-Soundness ECDLP Extraction (on subset (1, 2, 3))
    S0 = (1, 2, 3)
    lams0 = {i: lagrange_coeff_at_zero(S0, i, r) for i in S0}
    nonces0 = {i: (rng.randrange(1, r), rng.randrange(1, r)) for i in S0}
    D0 = {i: ec_mul(nonces0[i][0], P, p, a) for i in S0}
    E0 = {i: ec_mul(nonces0[i][1], P, p, a) for i in S0}
    rhos0 = {i: hash_to_scalar("FROST-fork-rho", [i, D0[i], E0[i]], r) for i in S0}
    R0 = ec_sum([ec_add(D0[i], ec_mul(rhos0[i], E0[i], p, a), p, a) for i in S0], p, a)
    ch1 = hash_to_scalar("FROST-fork-1", [R0, Q], r)
    ch2 = hash_to_scalar("FROST-fork-2", [R0, Q], r)
    if ch2 == ch1:
        ch2 = (ch1 + 1) % r
    z1 = sum(
        (nonces0[i][0] + rhos0[i] * nonces0[i][1] + ch1 * lams0[i] * joint_shares[i]) % r
        for i in S0
    ) % r
    z2 = sum(
        (nonces0[i][0] + rhos0[i] * nonces0[i][1] + ch2 * lams0[i] * joint_shares[i]) % r
        for i in S0
    ) % r
    assert ec_mul(z1, P, p, a) == ec_add(R0, ec_mul(ch1, Q, p, a), p, a)
    assert ec_mul(z2, P, p, a) == ec_add(R0, ec_mul(ch2, Q, p, a), p, a)
    assert ec_mul(r, Q, p, a) is None
    x_rec = ((z1 - z2) * pow((ch1 - ch2) % r, -1, r)) % r
    ecdlp_ok = (x_rec == secret_x) and (ec_mul(x_rec, P, p, a) == Q)
    assert ecdlp_ok

    return {
        "%s_vss_honest_ok" % name: vss_honest_ok,
        "%s_vss_cheater_rejected" % name: vss_cheater_rejected,
        "%s_lagrange_pk_subsets" % name: lagrange_pk_ok,
        "%s_frost_subsets_ok" % name: frost_subsets_ok,
        "%s_frost_abort_detected" % name: frost_abort_detected,
        "%s_two_transcript_ecdlp_ok" % name: ecdlp_ok,
    }


def main():
    out = verify_exhaustive_shamir()

    # Certified 24-bit prime-order curve: y^2 = x^3 + x + 94 over F_16777213, r = 16776623
    c24_p = 16777213
    c24_a = 1
    c24_b = 94
    c24_r = 16776623
    c24_P = (2, 15147000)
    out.update(run_protocol_suite("c24", c24_p, c24_a, c24_b, c24_r, c24_P, 20262434, do_bsgs=True))
    out["c24_p"] = c24_p
    out["c24_r"] = c24_r

    # secp256k1 standard parameters
    s_p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
    s_a = 0
    s_b = 7
    s_r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    s_P = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    out.update(run_protocol_suite("secp256k1", s_p, s_a, s_b, s_r, s_P, 20262435, do_bsgs=False))

    out["all_passed"] = (
        out["shamir_counts_uniform_exact"]
        and out["shamir_posteriors_inv_r_exact"]
        and out["lagrange_sum_one_exact"]
        and out["lagrange_recon_exact"]
        and out["c24_vss_honest_ok"] == 25
        and out["c24_vss_cheater_rejected"] == 25
        and out["c24_lagrange_pk_subsets"] == 10
        and out["c24_frost_subsets_ok"] == 10
        and out["c24_frost_abort_detected"] == 10
        and out["c24_two_transcript_ecdlp_ok"]
        and out["secp256k1_vss_honest_ok"] == 25
        and out["secp256k1_vss_cheater_rejected"] == 25
        and out["secp256k1_lagrange_pk_subsets"] == 10
        and out["secp256k1_frost_subsets_ok"] == 10
        and out["secp256k1_frost_abort_detected"] == 10
        and out["secp256k1_two_transcript_ecdlp_ok"]
    )
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
