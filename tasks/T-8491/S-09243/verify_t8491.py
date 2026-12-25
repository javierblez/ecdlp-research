#!/usr/bin/env python3
"""
T-8491 Verifier: Small-Subgroup & Invalid-Curve CRT Key Recovery on E_{0,7}(F_p)
vs. Full Curve-Membership & Subgroup Validation (pure Python stdlib, deterministic).

Domain parameters (all inline):
  - Prime field p = 140737488391627 (48-bit prime, p == 7 mod 12)
  - Target curve E_{0,7}: y^2 = x^3 + 7 (mod p), j = 0, prime order n = 140737488836533 (48-bit)
  - Generator G = (2, 97559788240923)
  - 6 invalid curves E_{0,b_i}(F_p) (b_i in {5, 10, 20, 4, 15, 6}, all != 7) with
    coprime prime factors q_i in {2551, 601, 577, 487, 313, 181} in [100, 10^4],
    prod q_i = 24,406,899,754,839,397 > 173 * n.
"""

import hashlib
import json
import math

P = 140737488391627
A = 0
B = 7
N = 140737488836533
G = (2, 97559788240923)

# 6 distinct invalid curves (b_i, q_i, group_order_i, P_i)
INVALID_CURVES = [
    (5, 2551, 140737508713372, (44897536743147, 14917224026405)),
    (10, 601, 140737487946723, (81992776264137, 33397206612822)),
    (20, 577, 140737467624979, (115065103860418, 137887581366662)),
    (4, 487, 140737509158277, (112730554996269, 9031436056278)),
    (15, 313, 140737487946723, (124376689816314, 62692725590987)),
    (6, 181, 140737509158277, (91996814265405, 105835495921794)),
]

N_TRIALS = 30
SEED_TAG = b"T-8491-invalid-curve-crt-v1"


def is_prime_64(m):
    """Deterministic Miller-Rabin for all integers m < 2^64."""
    if m < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if m == sp:
            return True
        if m % sp == 0:
            return False
    d = m - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % m == 0:
            continue
        x = pow(a, d, m)
        if x == 1 or x == m - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % m
            if x == m - 1:
                break
        else:
            return False
    return True


def on_curve(pt, b_coeff):
    if pt is None:
        return True
    x, y = pt
    if not (0 <= x < P and 0 <= y < P):
        return False
    return (y * y - (x * x * x + A * x + b_coeff)) % P == 0


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def ec_add_b_independent(p1, p2):
    """
    Short-Weierstrass addition/doubling for y^2 = x^3 + A*x + b (A = 0).
    Notice this formula NEVER references b, so it silently operates on
    whatever curve E_{0, b_i} the input points lie on.
    """
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow((2 * y1) % P, P - 2, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, P - 2, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, pt):
    """
    Unreduced binary double-and-add using b-independent short-Weierstrass arithmetic.
    Never reduces k mod n so order checks [n]G=O and [q_i]P_i=O are exact.
    Returns (result_point, group_ops).
    """
    if k == 0 or pt is None:
        return None, 0
    if k < 0:
        k = -k
        pt = ec_neg(pt)
    res = None
    cur = pt
    ops = 0
    while k > 0:
        if k & 1:
            if res is None:
                res = cur
            else:
                res = ec_add_b_independent(res, cur)
                ops += 1
        k >>= 1
        if k > 0:
            cur = ec_add_b_independent(cur, cur)
            ops += 1
    return res, ops


def oracle_unvalidated(pt, secret_d):
    """Vulnerable ECDH oracle: computes [d]P without checking y^2 == x^3 + 7 (mod p)."""
    q_pt, ops = ec_mul_unreduced(secret_d, pt)
    return q_pt, ops


def oracle_validated(pt, secret_d):
    """
    Hardened ECDH oracle:
      1. Rejects O and out-of-range coordinates.
      2. Enforces on-curve check y^2 == x^3 + 7 (mod p).
      3. Enforces prime-order subgroup check [n]P == O.
    Returns (accepted, reason, result_point).
    """
    if pt is None:
        return False, "point_at_infinity", None
    x, y = pt
    if not (0 <= x < P and 0 <= y < P):
        return False, "out_of_range", None
    if (y * y - (x * x * x + A * x + B)) % P != 0:
        return False, "off_curve", None
    chk, _ = ec_mul_unreduced(N, pt)
    if chk is not None:
        return False, "wrong_subgroup", None
    q_pt, _ = ec_mul_unreduced(secret_d, pt)
    return True, "ok", q_pt


def bsgs_small_order(base_pt, target_pt, order_q):
    """
    Exact Baby-Step Giant-Step for target_pt = [r] base_pt with r in [0, order_q - 1].
    Counts every elliptic-curve group operation performed (baby steps + stride + giant steps).
    Returns (r, group_ops).
    """
    m = math.isqrt(order_q)
    if m * m < order_q:
        m += 1

    ops = 0
    baby = {None: 0}
    cur = None
    for j in range(1, m):
        cur = base_pt if cur is None else ec_add_b_independent(cur, base_pt)
        if j > 1:
            ops += 1
        if cur not in baby:
            baby[cur] = j

    # Stride = [m] base_pt = cur + base_pt (1 group op)
    m_base = base_pt if m == 1 else ec_add_b_independent(cur, base_pt)
    if m > 1:
        ops += 1
    neg_stride = ec_neg(m_base)

    gamma = target_pt
    for i in range(m + 1):
        if gamma in baby:
            r = i * m + baby[gamma]
            if r < order_q:
                return r, ops
        gamma = ec_add_b_independent(gamma, neg_stride)
        ops += 1
    return None, ops


def crt_combine(residues, moduli):
    """Exact Chinese Remainder Theorem for pairwise coprime moduli."""
    x = 0
    prod = 1
    for r, m in zip(residues, moduli):
        inv = pow(prod, -1, m)
        t = ((r - x) % m) * inv % m
        x += prod * t
        prod *= m
    return x, prod


def generate_secrets(count, tag):
    """Deterministically generate `count` 48-bit secrets in [1, N - 1]."""
    out = []
    ctr = 0
    while len(out) < count:
        h = hashlib.sha256(tag + ctr.to_bytes(8, "big")).digest()
        ctr += 1
        val = int.from_bytes(h[:8], "big") % N
        if 1 <= val < N:
            out.append(val)
    return out


def main():
    violations = 0

    # 1. Certify target curve E_{0,7}(F_p)
    p_is_prime = is_prime_64(P)
    n_is_prime = is_prime_64(N)
    hasse_ok = abs(N - (P + 1)) <= 2 * math.isqrt(P)
    g_on_target = on_curve(G, B)
    nG, _ = ec_mul_unreduced(N, G)
    nm1G, _ = ec_mul_unreduced(N - 1, G)
    order_nG_is_O = (nG is None)
    order_nm1G_is_negG = (nm1G == ec_neg(G))
    for ok in (p_is_prime, n_is_prime, hasse_ok, g_on_target, order_nG_is_O, order_nm1G_is_negG):
        if not ok:
            violations += 1

    # 2. Certify all 6 invalid curves & low-order points P_i in E_{0, b_i}[q_i]
    bs = [row[0] for row in INVALID_CURVES]
    qs = [row[1] for row in INVALID_CURVES]
    distinct_b_ok = (len(set(bs)) == len(bs)) and (B not in bs)
    q_prime_and_range_ok = all(is_prime_64(q) and (100 <= q <= 10000) for q in qs)
    q_coprime_ok = (len(set(qs)) == len(qs))

    crt_M = 1
    for q in qs:
        crt_M *= q
    crt_M_gt_n = (crt_M > N)

    invalid_pts_certified = 0
    for b_i, q_i, ord_i, p_i in INVALID_CURVES:
        on_inv = on_curve(p_i, b_i)
        off_tgt = not on_curve(p_i, B)
        div_ok = (ord_i % q_i == 0)
        qP, _ = ec_mul_unreduced(q_i, p_i)
        qm1P, _ = ec_mul_unreduced(q_i - 1, p_i)
        ord_ok = (p_i is not None) and (qP is None) and (qm1P == ec_neg(p_i))
        if on_inv and off_tgt and div_ok and ord_ok:
            invalid_pts_certified += 1
        else:
            violations += 1

    for ok in (distinct_b_ok, q_prime_and_range_ok, q_coprime_ok, crt_M_gt_n):
        if not ok:
            violations += 1

    # 3. Run invalid-curve CRT key recovery across 30 deterministic 48-bit secrets
    secrets = generate_secrets(N_TRIALS, SEED_TAG)
    recovered_exact = 0
    pubkey_verified = 0
    residue_checks = 0
    residue_matches = 0
    bsgs_ops_list = []
    oracle_ops_list = []
    combined_ops_list = []

    for d in secrets:
        residues = []
        trial_bsgs_ops = 0
        trial_oracle_ops = 0
        for b_i, q_i, ord_i, p_i in INVALID_CURVES:
            q_resp, o_ops = oracle_unvalidated(p_i, d)
            trial_oracle_ops += o_ops
            # Verify oracle silently stayed on invalid curve E_{0, b_i}
            if not on_curve(q_resp, b_i):
                violations += 1
            r_i, b_ops = bsgs_small_order(p_i, q_resp, q_i)
            trial_bsgs_ops += b_ops
            residue_checks += 1
            if r_i == d % q_i:
                residue_matches += 1
            else:
                violations += 1
            residues.append(r_i)

        d_rec, m_prod = crt_combine(residues, qs)
        if m_prod != crt_M:
            violations += 1
        if d_rec == d:
            recovered_exact += 1
        else:
            violations += 1

        # Cross-check reconstructed secret reproduces exact target public key [d]G
        pub_true, _ = ec_mul_unreduced(d, G)
        pub_rec, _ = ec_mul_unreduced(d_rec, G)
        if pub_rec == pub_true and on_curve(pub_rec, B):
            pubkey_verified += 1
        else:
            violations += 1

        bsgs_ops_list.append(trial_bsgs_ops)
        oracle_ops_list.append(trial_oracle_ops)
        combined_ops_list.append(trial_bsgs_ops + trial_oracle_ops)

    max_bsgs_ops = max(bsgs_ops_list)
    mean_bsgs_ops = sum(bsgs_ops_list) / N_TRIALS
    max_combined_ops = max(combined_ops_list)
    mean_combined_ops = sum(combined_ops_list) / N_TRIALS
    ops_under_10k = (max_bsgs_ops < 10000) and (max_combined_ops < 10000)
    if not ops_under_10k:
        violations += 1

    # 4. Defense verification: on-curve membership + prime-order subgroup validation
    adv_queries_total = 0
    adv_rejected_off_curve = 0
    for d in secrets:
        for _, _, _, p_i in INVALID_CURVES:
            adv_queries_total += 1
            acc, reason, _ = oracle_validated(p_i, d)
            if (not acc) and (reason == "off_curve"):
                adv_rejected_off_curve += 1
            else:
                violations += 1

    # Malformed edge inputs: point at infinity, out-of-range x=P, off-curve (2, 0)
    malformed_inputs = [None, (P, 1), (2, 0)]
    malformed_rejected = 0
    for bad_pt in malformed_inputs:
        acc, _, _ = oracle_validated(bad_pt, secrets[0])
        if not acc:
            malformed_rejected += 1
        else:
            violations += 1

    # Valid E_{0,7}(F_p) queries: must be accepted 100% and match [d*u]G
    valid_scalars = generate_secrets(N_TRIALS, SEED_TAG + b"-valid-pts")
    valid_accepted = 0
    for idx, (d, u) in enumerate(zip(secrets, valid_scalars)):
        pt_valid, _ = ec_mul_unreduced(u, G)
        acc, reason, q_pt = oracle_validated(pt_valid, d)
        expected_q, _ = ec_mul_unreduced((d * u) % N, G)
        if acc and reason == "ok" and q_pt == expected_q and on_curve(q_pt, B):
            valid_accepted += 1
        else:
            violations += 1

    out = {
        "task": "T-8491",
        "p": P,
        "p_bits": P.bit_length(),
        "p_is_prime": p_is_prime,
        "a": A,
        "b": B,
        "n": N,
        "n_bits": N.bit_length(),
        "n_is_prime": n_is_prime,
        "hasse_ok": hasse_ok,
        "gx": G[0],
        "gy": G[1],
        "g_on_target": g_on_target,
        "order_nG_is_O": order_nG_is_O,
        "order_nm1G_is_negG": order_nm1G_is_negG,
        "num_invalid_curves": len(INVALID_CURVES),
        "invalid_b_list": ",".join(str(x) for x in bs),
        "invalid_q_list": ",".join(str(x) for x in qs),
        "distinct_b_ok": distinct_b_ok,
        "q_prime_and_range_ok": q_prime_and_range_ok,
        "q_coprime_ok": q_coprime_ok,
        "invalid_pts_certified": invalid_pts_certified,
        "crt_modulus_M_str": str(crt_M),
        "crt_M_gt_n": crt_M_gt_n,
        "crt_M_over_n": round(crt_M / N, 2),
        "n_trials": N_TRIALS,
        "residue_checks": residue_checks,
        "residue_matches": residue_matches,
        "recovered_exact": recovered_exact,
        "pubkey_verified": pubkey_verified,
        "recovery_rate_pct": round(100.0 * recovered_exact / N_TRIALS, 2),
        "min_bsgs_ops": min(bsgs_ops_list),
        "mean_bsgs_ops": round(mean_bsgs_ops, 2),
        "max_bsgs_ops": max_bsgs_ops,
        "mean_oracle_ops": round(sum(oracle_ops_list) / N_TRIALS, 2),
        "mean_combined_ops": round(mean_combined_ops, 2),
        "max_combined_ops": max_combined_ops,
        "ops_under_10k": ops_under_10k,
        "adv_queries_total": adv_queries_total,
        "adv_rejected_off_curve": adv_rejected_off_curve,
        "adv_rejection_rate_pct": round(100.0 * adv_rejected_off_curve / adv_queries_total, 2),
        "malformed_checks": len(malformed_inputs),
        "malformed_rejected": malformed_rejected,
        "valid_queries_total": N_TRIALS,
        "valid_accepted": valid_accepted,
        "violations": violations,
        "hypothesis_supported": (
            violations == 0
            and recovered_exact == N_TRIALS
            and adv_rejected_off_curve == adv_queries_total
            and ops_under_10k
        ),
    }

    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
