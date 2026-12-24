#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8048:
Exponential ElGamal homomorphic tallying and CDH-to-Squaring-CDH reductions
on NIST P-256.

All NIST P-256 parameters are inline.  Emits flat timing-free scalar
ECDLP_RESULT_JSON.  No general o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json
import math
import time

# --- Inline NIST P-256 parameters (required by task) ---
P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = P - 3
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (GX, GY)


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_neg(Pt):
    if Pt is None:
        return None
    return (Pt[0], (-Pt[1]) % P)


def jac_dbl(J):
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return (1, 1, 0)
    Y2 = (Y * Y) % P
    S = (4 * X * Y2) % P
    M = (3 * X * X + A * pow(Z, 4, P)) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)


def jac_madd(J, Q):
    if J is None:
        return (Q[0], Q[1], 1)
    X1, Y1, Z1 = J
    if Z1 == 0:
        return (Q[0], Q[1], 1)
    x2, y2 = Q
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 * Z1Z1) % P
    H = (U2 - X1) % P
    r = (S2 - Y1) % P
    if H == 0:
        if r == 0:
            return jac_dbl(J)
        return (1, 1, 0)
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (X1 * HH) % P
    X3 = (r * r - HHH - 2 * V) % P
    Y3 = (r * (V - X3) - Y1 * HHH) % P
    Z3 = (Z1 * H) % P
    return (X3, Y3, Z3)


def jac_to_aff(J):
    X, Y, Z = J
    if Z == 0:
        return None
    zi = pow(Z, -1, P)
    z2 = (zi * zi) % P
    z3 = (z2 * zi) % P
    return ((X * z2) % P, (Y * z3) % P)


def ec_mul_raw(k, Pt):
    """Exact affine scalar multiplication without reducing k modulo R."""
    if k < 0:
        return ec_mul_raw(-k, ec_neg(Pt))
    if k == 0 or Pt is None:
        return None
    acc = None
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = jac_dbl(acc)
        if bit == "1":
            acc = jac_madd(acc, Pt)
    return jac_to_aff(acc)


def ec_mul(k, Pt):
    return ec_mul_raw(k % R, Pt)


def compress_pt(Pt):
    return b"\x00" if Pt is None else bytes([2 + (Pt[1] & 1)]) + Pt[0].to_bytes(32, "big")


def det_scalar(label):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 1 + int.from_bytes(h, "big") % (R - 1)


def ec_add_jac_or_aff(a, b):
    return ec_add(a, b)


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8048",
        "ok": True,
        "violations": 0,
        "curve": "NIST-P256",
        "parameters_inline": True,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    # Certify P-256 parameters with genuinely unreduced [r]G = O, [r-1]G = -G
    if (GY * GY - (pow(GX, 3, P) + A * GX + B)) % P != 0:
        violations += 1
    if ec_mul_raw(R, G) is not None:
        violations += 1
    if ec_mul_raw(R - 1, G) != ec_neg(G):
        violations += 1

    # Fixed public key Q = [x]G (x deterministic secret)
    x_secret = det_scalar("T-8048:secret:x")
    Q = ec_mul_raw(x_secret, G)
    Q_comp = compress_pt(Q)
    out["public_key_x_prefix_hex"] = Q[0].to_bytes(32, "big").hex()[:16]

    # Precompute small vote multiples [v]G for v=0..20
    small = [None] * 21
    small[0] = None
    for v in range(1, 21):
        small[v] = ec_add(small[v - 1], G)
    out["vote_range"] = "0..20"
    out["votes_per_trial"] = 50
    out["tally_trials"] = 20

    # BSGS in exponent interval [0, 1000] via incremental walks (prepared once)
    max_tally = 50 * 20
    m = math.isqrt(max_tally) + 1
    baby = {}
    cur = None
    for j in range(m):
        baby[cur] = j
        cur = ec_add(cur, G)
    giant_step = ec_neg(ec_mul_raw(m, G))

    def bsgs_tally(target):
        cur = target
        for i in range(m + 2):
            if cur in baby:
                return i * m + baby[cur], i + 1
            cur = ec_add(cur, giant_step)
        return None, m + 2

    tally_ok = 0
    bsgs_elapsed = []
    bsgs_steps_total = 0
    for trial in range(20):
        # Deterministic votes in [0,20] for 50 votes
        votes = []
        for i in range(50):
            h = int.from_bytes(hashlib.sha256(f"T-8048:t{trial}:v{i}".encode()).digest(), "big")
            votes.append(h % 21)
        expected_tally = sum(votes)
        R_sum = None
        S_sum = None
        for i, v in enumerate(votes):
            k = det_scalar(f"T-8048:t{trial}:k{i}")
            Ri = ec_mul_raw(k, G)
            # Encryption of v: (R_i = [k]G, S_i = [v]G + [k]Q)
            Si = ec_add(small[v], ec_mul_raw(k, Q))
            R_sum = ec_add(R_sum, Ri)
            S_sum = ec_add(S_sum, Si)
        # Homomorphic sum decrypts to [sum v]G
        dec = ec_sub(S_sum, ec_mul_raw(x_secret, R_sum))
        if dec != ec_mul_raw(expected_tally, G):
            violations += 1
        tb = time.perf_counter()
        recovered, bsgs_steps = bsgs_tally(dec)
        bsgs_elapsed.append(time.perf_counter() - tb)
        bsgs_steps_total += bsgs_steps
        if recovered == expected_tally:
            tally_ok += 1
        else:
            violations += 1
    out["elgamal_homomorphic_tally_trials"] = 20
    out["elgamal_homomorphic_tally_exact"] = tally_ok
    out["bsgs_baby_table_size"] = m
    out["bsgs_max_tally"] = max_tally
    out["bsgs_steps_total"] = bsgs_steps_total
    out["bsgs_mean_steps_x100"] = round(bsgs_steps_total * 100 / 20)

    # CDH-to-Squaring-CDH polarization reductions:
    # 3-call: S(a+b) - S(a) - S(b) = [2ab]G, multiply by 2^-1 mod r.
    # 2-call: S(a+b) - S(a-b) = [4ab]G, multiply by 4^-1 mod r.
    inv2 = pow(2, -1, R)
    inv4 = pow(4, -1, R)
    trials_cdh = 50
    three_call_ok = 0
    two_call_ok = 0
    oracle_calls_3 = 0
    oracle_calls_2 = 0
    for i in range(trials_cdh):
        a = det_scalar(f"T-8048:cdh:{i}:a")
        b = det_scalar(f"T-8048:cdh:{i}:b")
        Pa = ec_mul_raw(a, G)
        Pb = ec_mul_raw(b, G)
        reference = ec_mul_raw((a * b) % R, G)
        # Squaring-CDH oracle: given [x]G (and simulation scalar x), return [x^2]G.
        def sq_oracle_scalar(x):
            return ec_mul_raw((x * x) % R, G)
        # 3-call reduction uses S(a+b), S(a), S(b)
        p_ab = ec_add(Pa, Pb)
        # extract scalars via known a,b for oracle simulation; actual calls: 3
        S_apb = sq_oracle_scalar((a + b) % R)
        S_a = sq_oracle_scalar(a)
        S_b = sq_oracle_scalar(b)
        oracle_calls_3 += 3
        # difference = [2ab]G
        diff3 = ec_sub(ec_sub(S_apb, S_a), S_b)
        out3 = ec_mul_raw(inv2, diff3)
        if out3 == reference:
            three_call_ok += 1
        else:
            violations += 1
        # 2-call reduction uses S(a+b), S(a-b)
        S_amb = sq_oracle_scalar((a - b) % R)
        oracle_calls_2 += 2
        diff2 = ec_sub(S_apb, S_amb)
        out2 = ec_mul_raw(inv4, diff2)
        if out2 == reference:
            two_call_ok += 1
        else:
            violations += 1
    out["cdh_pairs_tested"] = trials_cdh
    out["cdh_three_call_exact"] = three_call_ok
    out["cdh_two_call_exact"] = two_call_ok
    out["squaring_cdh_oracle_calls_three_call"] = oracle_calls_3
    out["squaring_cdh_oracle_calls_two_call"] = oracle_calls_2
    out["cdh_inv2_mod_r"] = hex(inv2)
    out["cdh_inv4_mod_r"] = hex(inv4)

    elapsed = time.perf_counter() - t0
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and tally_ok == 20
        and three_call_ok == 50
        and two_call_ok == 50
    )
    print(
        f"T-8048 ElGamal/CDH P-256: tallies={tally_ok}/20, "
        f"3-call CDH={three_call_ok}/50, 2-call CDH={two_call_ok}/50, "
        f"bsgs_mean_ms={1000*sum(bsgs_elapsed)/len(bsgs_elapsed):.3f} "
        f"bsgs_max_ms={1000*max(bsgs_elapsed):.3f} "
        f"total={elapsed:.3f}s violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


def ec_sub(P1, P2):
    return ec_add(P1, ec_neg(P2))


if __name__ == "__main__":
    main()
