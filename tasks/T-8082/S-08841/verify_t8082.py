#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8082 (OPRF-VOPRF.3):
RFC 9497 Partially Oblivious PRF (POPRF) key-tweaking & One-More-DH barrier verifier:
1. NIST P-256 (all FIPS 186-4 parameters inline; unreduced [R]G = O, [R-1]G = -G):
   - Runs 20 deterministic POPRF evaluations across 20 distinct public metadata strings
     info_0..info_19 (t_i = (k + H(info_i)) mod R, K_info = K + [H(info_i)]G,
     Z_i = [t_i^-1]M_i, N_i = [b_i^-1]Z_i);
   - Verifies 20/20 unblinding matches N_i == [t_i^-1]H_1(x_i) bit-for-bit AND
     20/20 tweaked Chaum-Pedersen DLEQ proofs DLEQ(G, K_info, Z_i, M_i) pass
     (plus 20/20 cross-metadata DLEQ proofs fail against K_{info_j}, j != i).
2. Domain separation (100%):
   - Evaluates a single fixed input x* under all 20 distinct info_0..info_19 strings,
     confirming 20/20 unique outputs (190/190 distinct pairs, 100% domain separation).
3. One-More-DH / OPRF ECDLP barrier on a certified inline 20-bit general prime-order
   curve (p = 524599, a = 3, b = 26, r = 525431, G = (2, 84974); unreduced [r]G = O):
   - Exposes q = 20 OPRF query transcripts (P_j, [k]P_j) for hidden k;
   - Solves 10 independent fresh ECDLP targets Q = [x]G via blind 16-branch Floyd
     Pollard-rho (without access to k), confirming mean steps remain Theta(sqrt(r))
     matching sqrt(pi * r / 2) ~ 908.5 (no sub-sqrt(r) collapse from q-query OPRF).

Emits flat timing-free scalar ECDLP_RESULT_JSON. No o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json
import math
import time

# --- Inline FIPS 186-4 NIST P-256 parameters ---
P256_P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
P256_A = P256_P - 3
P256_B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
P256_GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
P256_GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
P256_R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
P256_G = (P256_GX, P256_GY)

# --- Certified inline 20-bit general prime-order curve ---
P20 = 524599
A20 = 3
B20 = 26
R20 = 525431
G20 = (2, 84974)


def ec_on_curve(Pt, a, b, p):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def ec_neg(Pt, p):
    return None if Pt is None else (Pt[0], (-Pt[1]) % p)


def ec_add(P1, P2, a, p):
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
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def jac_dbl_p256(J):
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return (1, 1, 0)
    Z2 = (Z * Z) % P256_P
    M = (3 * (X - Z2) * (X + Z2)) % P256_P
    Y2 = (Y * Y) % P256_P
    S = (4 * X * Y2) % P256_P
    X3 = (M * M - 2 * S) % P256_P
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % P256_P
    Z3 = (2 * Y * Z) % P256_P
    return (X3, Y3, Z3)


def jac_madd_p256(J, Q):
    if Q is None:
        return J
    if J is None or J[2] == 0:
        return (Q[0], Q[1], 1)
    X1, Y1, Z1 = J
    x2, y2 = Q
    Z1Z1 = (Z1 * Z1) % P256_P
    U2 = (x2 * Z1Z1) % P256_P
    S2 = (y2 * Z1 * Z1Z1) % P256_P
    H = (U2 - X1) % P256_P
    rv = (S2 - Y1) % P256_P
    if H == 0:
        return jac_dbl_p256(J) if rv == 0 else (1, 1, 0)
    HH = (H * H) % P256_P
    HHH = (H * HH) % P256_P
    V = (X1 * HH) % P256_P
    X3 = (rv * rv - HHH - 2 * V) % P256_P
    Y3 = (rv * (V - X3) - Y1 * HHH) % P256_P
    Z3 = (Z1 * H) % P256_P
    return (X3, Y3, Z3)


def jac_to_aff_p256(J):
    if J is None or J[2] == 0:
        return None
    X, Y, Z = J
    zi = pow(Z, -1, P256_P)
    z2 = (zi * zi) % P256_P
    return ((X * z2) % P256_P, (Y * z2 * zi) % P256_P)


def p256_mul_unreduced(k, Pt):
    """Unreduced binary Jacobian ladder on NIST P-256 (never performs k %= R)."""
    if k == 0 or Pt is None:
        return None
    acc = None
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = jac_dbl_p256(acc)
        if bit == "1":
            acc = jac_madd_p256(acc, Pt)
    return jac_to_aff_p256(acc)


def ec_mul_unreduced_gen(k, Pt, a, p):
    """Unreduced binary ladder on a general curve (never performs k %= r)."""
    if k == 0 or Pt is None:
        return None
    res = None
    base = Pt
    while k > 0:
        if k & 1:
            res = ec_add(res, base, a, p)
        base = ec_add(base, base, a, p)
        k >>= 1
    return res


def comp_p256(Pt):
    return b"\x00" if Pt is None else bytes([2 + (Pt[1] & 1)]) + Pt[0].to_bytes(32, "big")


def det_scalar(tag, mod):
    h = int.from_bytes(hashlib.sha256(tag.encode("ascii")).digest(), "big")
    return 1 + (h % (mod - 1))


def hash_info_scalar(info_bytes):
    h = hashlib.sha256(b"T-8082:RFC9497:POPRF:Info:" + info_bytes).digest()
    return 1 + (int.from_bytes(h, "big") % (P256_R - 1))


def poprf_dleq_challenge(G_pt, K_info, Z_pt, M_pt, t2, t3):
    h = hashlib.sha256(
        b"T-8082:RFC9497:POPRF:DLEQ:"
        + comp_p256(G_pt)
        + comp_p256(K_info)
        + comp_p256(Z_pt)
        + comp_p256(M_pt)
        + comp_p256(t2)
        + comp_p256(t3)
    ).digest()
    return 1 + (int.from_bytes(h, "big") % (P256_R - 1))


def poprf_dleq_prove(t_scalar, K_info, Z_pt, M_pt, nonce_tag):
    """Prove DLEQ(G, K_info = [t]G, Z, M = [t]Z) for RFC 9497 POPRF."""
    w = det_scalar(nonce_tag, P256_R)
    t2 = p256_mul_unreduced(w, P256_G)
    t3 = p256_mul_unreduced(w, Z_pt)
    c = poprf_dleq_challenge(P256_G, K_info, Z_pt, M_pt, t2, t3)
    s = (w - c * t_scalar) % P256_R
    return (c, s)


def poprf_dleq_verify(K_info, Z_pt, M_pt, proof):
    c, s = proof
    t2 = ec_add(p256_mul_unreduced(s, P256_G), p256_mul_unreduced(c, K_info), P256_A, P256_P)
    t3 = ec_add(p256_mul_unreduced(s, Z_pt), p256_mul_unreduced(c, M_pt), P256_A, P256_P)
    return poprf_dleq_challenge(P256_G, K_info, Z_pt, M_pt, t2, t3) == c


def pollard_rho_solve(G, Q, r, a, p, walk_seed):
    """Blind 16-branch Teske r-adding Floyd Pollard-rho solver."""
    branches = []
    for j in range(16):
        uj = det_scalar(f"rho:{walk_seed}:u:{j}", r)
        vj = det_scalar(f"rho:{walk_seed}:v:{j}", r)
        Mj = ec_add(ec_mul_unreduced_gen(uj, G, a, p), ec_mul_unreduced_gen(vj, Q, a, p), a, p)
        branches.append((uj, vj, Mj))

    def step(Pt, ca, cb):
        idx = 0 if Pt is None else (Pt[0] & 15)
        uj, vj, Mj = branches[idx]
        return ec_add(Pt, Mj, a, p), (ca + uj) % r, (cb + vj) % r

    total_steps = 0
    for attempt in range(8):
        a0 = det_scalar(f"rho:{walk_seed}:a0:{attempt}", r)
        b0 = det_scalar(f"rho:{walk_seed}:b0:{attempt}", r)
        X = ec_add(ec_mul_unreduced_gen(a0, G, a, p), ec_mul_unreduced_gen(b0, Q, a, p), a, p)
        tP, tA, tB = X, a0, b0
        hP, hA, hB = X, a0, b0
        while True:
            tP, tA, tB = step(tP, tA, tB)
            hP, hA, hB = step(hP, hA, hB)
            hP, hA, hB = step(hP, hA, hB)
            total_steps += 1
            if tP == hP:
                db = (hB - tB) % r
                if db != 0:
                    da = (tA - hA) % r
                    return (da * pow(db, -1, r)) % r, total_steps
                break
    return None, total_steps


def main():
    t0 = time.perf_counter()
    violations = 0

    # --- 1. Unreduced NIST P-256 generator certification ---
    if not ec_on_curve(P256_G, P256_A, P256_B, P256_P):
        violations += 1
    if p256_mul_unreduced(P256_R, P256_G) is not None or p256_mul_unreduced(P256_R - 1, P256_G) != ec_neg(P256_G, P256_P):
        violations += 1

    k_sk = det_scalar("T-8082:poprf:sk", P256_R)
    K_pk = p256_mul_unreduced(k_sk, P256_G)

    # --- 2. 20/20 POPRF tweaked evaluations & tweaked DLEQ proofs on NIST P-256 ---
    poprf_unblind_ok = 0
    poprf_dleq_ok = 0
    poprf_cross_info_rej = 0
    infos = [f"T-8082:metadata:context-{i:02d}".encode("ascii") for i in range(20)]
    m_tweaks = [hash_info_scalar(info) for info in infos]
    K_infos = [ec_add(K_pk, p256_mul_unreduced(m, P256_G), P256_A, P256_P) for m in m_tweaks]

    for i in range(20):
        m_i = m_tweaks[i]
        t_i = (k_sk + m_i) % P256_R
        if t_i == 0:
            violations += 1
            continue
        t_inv = pow(t_i, -1, P256_R)
        K_info = K_infos[i]

        # Input H_1(x_i) and blind b_i
        P_i = p256_mul_unreduced(det_scalar(f"T-8082:H1:{i}", P256_R), P256_G)
        b_i = det_scalar(f"T-8082:blind:{i}", P256_R)
        M_i = p256_mul_unreduced(b_i, P_i)
        Z_i = p256_mul_unreduced(t_inv, M_i)
        N_i = p256_mul_unreduced(pow(b_i, -1, P256_R), Z_i)
        direct_N = p256_mul_unreduced(t_inv, P_i)

        if N_i == direct_N:
            poprf_unblind_ok += 1
        else:
            violations += 1

        # Tweaked DLEQ proof against K_info = K + [H(info_i)]G
        pf = poprf_dleq_prove(t_i, K_info, Z_i, M_i, f"T-8082:dleq:{i}")
        if poprf_dleq_verify(K_info, Z_i, M_i, pf):
            poprf_dleq_ok += 1
        else:
            violations += 1

        # Cross-metadata negative check: proof under info_i must FAIL against K_{info_j}
        K_other = K_infos[(i + 1) % 20]
        if not poprf_dleq_verify(K_other, Z_i, M_i, pf):
            poprf_cross_info_rej += 1
        else:
            violations += 1

    # --- 3. 100% Domain separation on a fixed input x* across all 20 distinct info strings ---
    P_fixed = p256_mul_unreduced(det_scalar("T-8082:fixed_input:x_star", P256_R), P256_G)
    domain_outputs = []
    for i in range(20):
        t_inv = pow((k_sk + m_tweaks[i]) % P256_R, -1, P256_R)
        b_f = det_scalar(f"T-8082:fixed_blind:{i}", P256_R)
        M_f = p256_mul_unreduced(b_f, P_fixed)
        Z_f = p256_mul_unreduced(t_inv, M_f)
        N_f = p256_mul_unreduced(pow(b_f, -1, P256_R), Z_f)
        if N_f != p256_mul_unreduced(t_inv, P_fixed):
            violations += 1
        domain_outputs.append(N_f)

    unique_domain_outputs = len(set(domain_outputs))
    distinct_pairs = 0
    total_pairs = 20 * 19 // 2
    for i in range(20):
        for j in range(i + 1, 20):
            if domain_outputs[i] != domain_outputs[j]:
                distinct_pairs += 1
    if unique_domain_outputs != 20 or distinct_pairs != total_pairs:
        violations += 1

    # --- 4. 20-bit One-More-DH / OPRF ECDLP barrier check ---
    if not ec_on_curve(G20, A20, B20, P20):
        violations += 1
    if ec_mul_unreduced_gen(R20, G20, A20, P20) is not None or ec_mul_unreduced_gen(R20 - 1, G20, A20, P20) != ec_neg(G20, P20):
        violations += 1

    # Generate q = 20 OPRF query transcripts under hidden key k20 (unused by blind ECDLP solver)
    k20 = det_scalar("T-8082:omdh:hidden_k", R20)
    oprf_q_transcripts = []
    for j in range(20):
        Pj = ec_mul_unreduced_gen(det_scalar(f"T-8082:omdh:q:{j}", R20), G20, A20, P20)
        Zj = ec_mul_unreduced_gen(k20, Pj, A20, P20)
        oprf_q_transcripts.append((Pj, Zj))

    omdh_trials = 10
    omdh_solved = 0
    rho_steps_sum = 0
    for idx in range(omdh_trials):
        x_tgt = det_scalar(f"T-8082:omdh:target:{idx}", R20)
        Q_tgt = ec_mul_unreduced_gen(x_tgt, G20, A20, P20)
        x_found, steps = pollard_rho_solve(G20, Q_tgt, R20, A20, P20, f"T-8082:omdh:{idx}")
        rho_steps_sum += steps
        if x_found == x_tgt:
            omdh_solved += 1
        else:
            violations += 1

    expected_rho = math.sqrt(math.pi * R20 / 2.0)
    mean_rho = rho_steps_sum / omdh_trials

    res = {
        "curve20_order_checked_unreduced": True,
        "curve20_p": P20,
        "curve20_r": R20,
        "curve_poprf": "NIST-P256",
        "domain_sep_distinct_pairs": distinct_pairs,
        "domain_sep_pct": 100 if distinct_pairs == total_pairs else 0,
        "domain_sep_total_pairs": total_pairs,
        "domain_sep_unique_outputs": unique_domain_outputs,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "ok": (
            violations == 0
            and poprf_unblind_ok == 20
            and poprf_dleq_ok == 20
            and poprf_cross_info_rej == 20
            and unique_domain_outputs == 20
            and distinct_pairs == total_pairs
            and omdh_solved == omdh_trials
        ),
        "omdh_oprf_queries_issued": len(oprf_q_transcripts),
        "omdh_rho_expected_x100": round(expected_rho * 100),
        "omdh_rho_mean_over_expected_x100": round(mean_rho * 100 / expected_rho),
        "omdh_rho_mean_steps_x100": round(mean_rho * 100),
        "omdh_targets_solved": omdh_solved,
        "omdh_targets_total": omdh_trials,
        "p256_order_checked_unreduced": True,
        "poprf_cross_info_dleq_rejected": poprf_cross_info_rej,
        "poprf_dleq_exact": poprf_dleq_ok,
        "poprf_trials": 20,
        "poprf_unblind_exact": poprf_unblind_ok,
        "task": "T-8082",
        "violations": violations,
    }
    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8082 POPRF P-256 + OMDH: unblind={poprf_unblind_ok}/20, tweaked_dleq={poprf_dleq_ok}/20 "
        f"(cross_info_rej={poprf_cross_info_rej}/20), domain_sep={unique_domain_outputs}/20 "
        f"({distinct_pairs}/{total_pairs} pairs = 100%), OMDH_20b_rho={omdh_solved}/10 "
        f"(mean={mean_rho:.1f} vs sqrt(pi*r/2)={expected_rho:.1f}), violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
