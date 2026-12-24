#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8476:
ECDSA nonce-reuse, known affine-linear nonce relation, and unknown small-offset
nonce recovery over exact secp256k1 parameters.

Exact inline curve (y^2 = x^3 + 7 mod p):
  p  = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
  n  = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
  G  = standard secp256k1 base point.

For 50 deterministic SHA-256-seeded keypairs for each of:
  (a) exact nonce reuse k2=k1,
  (b) known affine LCG relation k2 = a*k1 + b (mod n),
and 20 keypairs for:
  (c) unknown small offset k2 = k1 + delta with 0 < |delta| < 2^14, where
      delta is recovered by BSGS on the public points R2 - R1 = delta*G,
the verifier:
  - generates two distinct-message ECDSA signatures (z1,k1,R1,r1,s1) and
    (z2,k2,R2,r2,s2), rejecting degenerate r/s=0 deterministic retries;
  - recovers the private key d via O(1) modular inversions (cases a,b) or
    after delta-BSGS + O(1) modular inversions (case c);
  - checks d_rec == d and d_rec*G == Q on every trial;
  - independently verifies both ECDSA signatures under public key Q via
    u1*G + u2*Q and x-coordinate equality.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only;
deploys only in scenarios where nonce correlation is already known/leaked;
no general ECDLP complexity or security claim.
"""
import hashlib
import json
import math

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
A = 0
B_CURVE = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

REUSE_TRIALS = 50
AFFINE_TRIALS = 50
SMALL_OFFSET_TRIALS = 20
SMALL_BITS = 14
SMALL_BOUND = 1 << SMALL_BITS


def det_int(label, mod):
    """Deterministic integer in [1, mod-1] from SHA-256(label)."""
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (mod - 1))


def det_bit(label):
    return hashlib.sha256(label.encode("ascii")).digest()[0] & 1


def ec_neg(Pt):
    if Pt is None:
        return None
    return (Pt[0], (-Pt[1]) % P)


def ec_add_aff(Pt, Qt):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def jac_double(Pt):
    if Pt is None:
        return None
    X, Y, Z = Pt
    if Y == 0 or Z == 0:
        return None
    Y2 = (Y * Y) % P
    S = (4 * X * Y2) % P
    M = (3 * X * X) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)


def jac_add(Pt, Qt):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    X1, Y1, Z1 = Pt
    X2, Y2, Z2 = Qt
    Z1sq = (Z1 * Z1) % P
    Z2sq = (Z2 * Z2) % P
    U1 = (X1 * Z2sq) % P
    U2 = (X2 * Z1sq) % P
    S1 = (Y1 * Z2sq * Z2) % P
    S2 = (Y2 * Z1sq * Z1) % P
    if U1 == U2:
        if S1 == S2:
            return jac_double(Pt)
        return None
    H = (U2 - U1) % P
    R = (S2 - S1) % P
    H2 = (H * H) % P
    H3 = (H2 * H) % P
    U1H2 = (U1 * H2) % P
    X3 = (R * R - H3 - 2 * U1H2) % P
    Y3 = (R * (U1H2 - X3) - S1 * H3) % P
    Z3 = (H * Z1 * Z2) % P
    return (X3, Y3, Z3)


def jac_to_aff(Pt):
    if Pt is None:
        return None
    X, Y, Z = Pt
    if Z % P == 0:
        return None
    invZ = pow(Z, -1, P)
    z2 = (invZ * invZ) % P
    z3 = (z2 * invZ) % P
    return ((X * z2) % P, (Y * z3) % P)


def ec_mul(k, Pt):
    """Unreduced binary scalar multiplication with Jacobian coordinates."""
    if k < 0:
        return ec_mul(-k, ec_neg(Pt))
    if Pt is None or k == 0:
        return None
    acc = None
    base = (Pt[0], Pt[1], 1)
    n = k
    while n > 0:
        if n & 1:
            acc = jac_add(acc, base)
        base = jac_double(base)
        n >>= 1
    return jac_to_aff(acc)


def ecdsa_sign(d, z, k):
    """Produce (r,s,R) for deterministic message z and nonce k; None if degenerate."""
    R = ec_mul(k, G)
    if R is None:
        return None
    r = R[0] % N
    if r == 0:
        return None
    s = (pow(k, -1, N) * (z + r * d)) % N
    if s == 0:
        return None
    return r, s, R


def ecdsa_verify(z, r, s, Q):
    if not (1 <= r < N and 1 <= s < N) or Q is None:
        return False
    w = pow(s, -1, N)
    u1 = (z * w) % N
    u2 = (r * w) % N
    R = ec_add_aff(ec_mul(u1, G), ec_mul(u2, Q))
    return R is not None and (R[0] % N) == r


def find_signed_delta(target_aff, max_abs):
    """BSGS recovery of nonzero delta with |delta| <= max_abs and
    delta*G = target_aff.  Searches positive multiples for target and -target.
    """
    bound = max_abs + 1  # allow 0..max_abs
    m = math.isqrt(bound)
    if m * m < bound:
        m += 1
    # Baby table j*G for j=0..m-1.
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add_aff(cur, G)
    step = ec_neg(cur)  # -m*G
    for sign, T in ((1, target_aff), (-1, ec_neg(target_aff))):
        gamma = T
        max_q = (bound + m - 1) // m
        for q in range(max_q + 1):
            if gamma in baby:
                cand = q * m + baby[gamma]
                if 0 < cand <= max_abs:
                    if ec_mul(cand, G) == T:
                        return sign * cand
            gamma = ec_add_aff(gamma, step)
    return None


def main():
    violations = 0
    total_signatures = 0
    total_signatures_ok = 0
    total_recovered_match = 0
    total_ec_verified = 0

    # Exact inline secp256k1 parameter sanity checks.
    g_on_curve = (GY * GY - (pow(GX, 3, P) + B_CURVE)) % P == 0
    nG_O = ec_mul(N, G) is None
    nm1G_neg = ec_mul(N - 1, G) == ec_neg(G)
    params_ok = g_on_curve and nG_O and nm1G_neg
    if not params_ok:
        violations += 1

    # --- (a) Exact nonce reuse ---
    reuse_trials = 0
    reuse_k_ok = 0
    reuse_d_ok = 0
    reuse_ec_ok = 0
    reuse_sig_ok = 0
    for idx in range(REUSE_TRIALS):
        attempt = 0
        while True:
            attempt += 1
            lab = f"T-8476:reuse:{idx}:{attempt}"
            d = det_int(lab + ":d", N)
            z1 = det_int(lab + ":z1", N)
            z2 = det_int(lab + ":z2", N)
            if z2 == z1:
                z2 = 1 if z1 != 1 else 2
            k1 = det_int(lab + ":k", N)
            Q = ec_mul(d, G)
            sig1 = ecdsa_sign(d, z1, k1)
            sig2 = ecdsa_sign(d, z2, k1)
            if sig1 is None or sig2 is None:
                continue
            r1, s1, R1 = sig1
            r2, s2, R2 = sig2
            if r1 != r2:
                continue
            denom_k = (s1 - s2) % N
            if denom_k == 0 or (r1 % N) == 0:
                continue
            break
        reuse_trials += 1
        k_rec = ((z1 - z2) * pow(denom_k, -1, N)) % N
        d_rec = ((s1 * k_rec - z1) * pow(r1, -1, N)) % N
        ok_k = k_rec == k1
        ok_d = d_rec == d
        ok_ec = ec_mul(d_rec, G) == Q and ec_mul(d_rec, G) is not None
        v1 = ecdsa_verify(z1, r1, s1, Q)
        v2 = ecdsa_verify(z2, r2, s2, Q)
        if ok_k:
            reuse_k_ok += 1
        else:
            violations += 1
        if ok_d:
            reuse_d_ok += 1
            total_recovered_match += 1
        else:
            violations += 1
        if ok_ec:
            reuse_ec_ok += 1
            total_ec_verified += 1
        else:
            violations += 1
        total_signatures += 2
        if v1 and v2:
            reuse_sig_ok += 2
            total_signatures_ok += 2
        else:
            violations += 1
            total_signatures_ok += (1 if v1 else 0) + (1 if v2 else 0)

    # --- (b) Known affine relation k2 = a*k1 + b (mod n) ---
    affine_trials = 0
    affine_d_ok = 0
    affine_ec_ok = 0
    affine_sig_ok = 0
    affine_condition_nonzero = 0
    affine_task_condition_nonzero = 0
    for idx in range(AFFINE_TRIALS):
        attempt = 0
        while True:
            attempt += 1
            lab = f"T-8476:affine:{idx}:{attempt}"
            d = det_int(lab + ":d", N)
            z1 = det_int(lab + ":z1", N)
            z2 = det_int(lab + ":z2", N)
            if z2 == z1:
                z2 = 1 if z1 != 1 else 2
            a_lin = det_int(lab + ":a", N)
            b_lin = det_int(lab + ":b", N)
            k1 = det_int(lab + ":k1", N)
            k2 = (a_lin * k1 + b_lin) % N
            if k2 == 0:
                continue
            Q = ec_mul(d, G)
            sig1 = ecdsa_sign(d, z1, k1)
            sig2 = ecdsa_sign(d, z2, k2)
            if sig1 is None or sig2 is None:
                continue
            r1, s1, R1 = sig1
            r2, s2, R2 = sig2
            denom = (r2 * s1 - a_lin * r1 * s2) % N
            task_cond = (r1 * s2 - a_lin * r2 * s1) % N
            if denom == 0:
                continue
            break
        affine_trials += 1
        if denom != 0:
            affine_condition_nonzero += 1
        if task_cond != 0:
            affine_task_condition_nonzero += 1
        rhs = (a_lin * z1 * s2 + b_lin * s1 * s2 - z2 * s1) % N
        d_rec = (rhs * pow(denom, -1, N)) % N
        ok_d = d_rec == d
        ok_ec = ec_mul(d_rec, G) == Q and ec_mul(d_rec, G) is not None
        v1 = ecdsa_verify(z1, r1, s1, Q)
        v2 = ecdsa_verify(z2, r2, s2, Q)
        if ok_d:
            affine_d_ok += 1
            total_recovered_match += 1
        else:
            violations += 1
        if ok_ec:
            affine_ec_ok += 1
            total_ec_verified += 1
        else:
            violations += 1
        total_signatures += 2
        if v1 and v2:
            affine_sig_ok += 2
            total_signatures_ok += 2
        else:
            violations += 1
            total_signatures_ok += (1 if v1 else 0) + (1 if v2 else 0)

    # --- (c) Unknown small offset k2 = k1 + delta, |delta| < 2^14 ---
    small_trials = 0
    small_delta_ok = 0
    small_d_ok = 0
    small_ec_ok = 0
    small_sig_ok = 0
    small_pos_count = 0
    small_neg_count = 0
    max_abs_delta = 0
    for idx in range(SMALL_OFFSET_TRIALS):
        attempt = 0
        while True:
            attempt += 1
            lab = f"T-8476:small:{idx}:{attempt}"
            d = det_int(lab + ":d", N)
            z1 = det_int(lab + ":z1", N)
            z2 = det_int(lab + ":z2", N)
            if z2 == z1:
                z2 = 1 if z1 != 1 else 2
            mag = 1 + (int.from_bytes(hashlib.sha256((lab + ":mag").encode("ascii")).digest(), "big") % (SMALL_BOUND - 1))
            delta = -mag if det_bit(lab + ":sgn") else mag
            if delta == 0 or abs(delta) >= SMALL_BOUND:
                continue
            k1 = det_int(lab + ":k1", N)
            k2 = (k1 + delta) % N
            if k2 == 0:
                continue
            Q = ec_mul(d, G)
            sig1 = ecdsa_sign(d, z1, k1)
            sig2 = ecdsa_sign(d, z2, k2)
            if sig1 is None or sig2 is None:
                continue
            r1, s1, R1 = sig1
            r2, s2, R2 = sig2
            denom = (s2 * r1 - s1 * r2) % N
            if denom == 0:
                continue
            break
        small_trials += 1
        if delta > 0:
            small_pos_count += 1
        else:
            small_neg_count += 1
        max_abs_delta = max(max_abs_delta, abs(delta))
        # Public R points: R2 - R1 = delta * G.
        Rdiff = ec_add_aff(R2, ec_neg(R1))
        delta_rec = find_signed_delta(Rdiff, SMALL_BOUND - 1)
        ok_delta = delta_rec == delta
        rhs = (s1 * z2 - s2 * z1 - s1 * s2 * delta_rec) % N if delta_rec is not None else 0
        d_rec = (rhs * pow(denom, -1, N)) % N if delta_rec is not None else 0
        ok_d = d_rec == d
        ok_ec = ec_mul(d_rec, G) == Q and ec_mul(d_rec, G) is not None
        v1 = ecdsa_verify(z1, r1, s1, Q)
        v2 = ecdsa_verify(z2, r2, s2, Q)
        if ok_delta:
            small_delta_ok += 1
        else:
            violations += 1
        if ok_d:
            small_d_ok += 1
            total_recovered_match += 1
        else:
            violations += 1
        if ok_ec:
            small_ec_ok += 1
            total_ec_verified += 1
        else:
            violations += 1
        total_signatures += 2
        if v1 and v2:
            small_sig_ok += 2
            total_signatures_ok += 2
        else:
            violations += 1
            total_signatures_ok += (1 if v1 else 0) + (1 if v2 else 0)

    out = {
        "task_id": "T-8476",
        "curve": "secp256k1",
        "p_hex": hex(P),
        "n_hex": hex(N),
        "Gx_hex": hex(GX),
        "Gy_hex": hex(GY),
        "curve_a": A,
        "curve_b": B_CURVE,
        "G_on_curve_ok": g_on_curve,
        "unreduced_nG_eq_O_ok": nG_O,
        "unreduced_nm1G_eq_negG_ok": nm1G_neg,
        "secp256k1_params_sanity_ok": params_ok,
        "reuse_trials": reuse_trials,
        "reuse_k_recovered_ok": reuse_k_ok,
        "reuse_d_recovered_ok": reuse_d_ok,
        "reuse_ec_dG_eq_Q_ok": reuse_ec_ok,
        "reuse_signatures_verified_ok": reuse_sig_ok,
        "affine_trials": affine_trials,
        "affine_d_recovered_ok": affine_d_ok,
        "affine_ec_dG_eq_Q_ok": affine_ec_ok,
        "affine_signatures_verified_ok": affine_sig_ok,
        "affine_system_det_nonzero_ok": affine_condition_nonzero,
        "affine_task_condition_nonzero_ok": affine_task_condition_nonzero,
        "small_offset_trials": small_trials,
        "small_offset_bits": SMALL_BITS,
        "small_offset_delta_recovered_ok": small_delta_ok,
        "small_offset_d_recovered_ok": small_d_ok,
        "small_offset_ec_dG_eq_Q_ok": small_ec_ok,
        "small_offset_signatures_verified_ok": small_sig_ok,
        "small_offset_positive_delta_count": small_pos_count,
        "small_offset_negative_delta_count": small_neg_count,
        "small_offset_max_abs_delta": max_abs_delta,
        "total_signatures": total_signatures,
        "signatures_verified_ok": total_signatures_ok,
        "all_signatures_valid_ok": total_signatures_ok == total_signatures,
        "all_recovered_keys_match_ok": total_recovered_match ==
            reuse_trials + affine_trials + small_trials,
        "all_ec_dG_eq_Q_ok": total_ec_verified ==
            reuse_trials + affine_trials + small_trials,
        "no_o_sqrt_n_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and params_ok
            and reuse_trials == REUSE_TRIALS
            and affine_trials == AFFINE_TRIALS
            and small_trials == SMALL_OFFSET_TRIALS
            and reuse_k_ok == reuse_trials
            and reuse_d_ok == reuse_trials
            and reuse_ec_ok == reuse_trials
            and reuse_sig_ok == 2 * reuse_trials
            and affine_d_ok == affine_trials
            and affine_ec_ok == affine_trials
            and affine_sig_ok == 2 * affine_trials
            and affine_condition_nonzero == affine_trials
            and small_delta_ok == small_trials
            and small_d_ok == small_trials
            and small_ec_ok == small_trials
            and small_sig_ok == 2 * small_trials
            and total_signatures_ok == total_signatures
        ),
    }
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8476 secp256k1 ECDSA nonce-correlation recovery verifier.")
    print(
        f"reuse={reuse_d_ok}/{reuse_trials}, affine={affine_d_ok}/{affine_trials}, "
        f"small_offset={small_d_ok}/{small_trials} (delta {small_delta_ok}/{small_trials}), "
        f"signatures={total_signatures_ok}/{total_signatures}, violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
