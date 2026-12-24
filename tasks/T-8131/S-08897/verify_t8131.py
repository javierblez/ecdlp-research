#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8131 (ECDLP.R385J0.H3):
BLS aggregate signature completeness, concrete rogue-key forgery on naive BLS,
and Boneh-Drijvers-Neven (BDN) delinearization defense over a j = 0 pairing curve.

Implements a live Miller-loop modified Tate pairing e: E(F_p)[r] x E(F_p)[r] -> mu_r
inside F_{p^2}* = (F_p[i]/(i^2 + 1))* on the certified 48-bit j = 0 supersingular curve:
  E: y^2 = x^3 + 1  over  p = 211106232535091 = 12 * r - 1  (p = 11 mod 12),
  prime subgroup order r = 17592186044591 (45-bit prime),
  distortion map psi(x, y) = (omega * x, y) where omega = (-1 + sqrt(-3))/2 in F_{p^2}.

Verifies:
  1. Certification of E(F_p)[r] (unreduced [r]G = O, [r-1]G = -G) and pairing
     non-degeneracy e(G, G) != 1, e(G, G)^r == 1, bilinearity e([a]G, [b]G) == e(G, G)^(a*b).
  2. Across 20 deterministic trials on live pairing checks:
     - Honest 2-signer naive BLS aggregate signature passes e(sig_1 + sig_2, G) == e(H(m), pk_1 + pk_2) (20/20);
     - Concrete rogue-key forgery on naive BLS: attacker knowing ONLY pk_1 (NOT x_1!)
       registers pk_2_rogue = [x_2']G - pk_1 and produces sig_rogue = [x_2']H(m),
       and live pairing verification ACCEPTS e(sig_rogue, G) == e(H(m), pk_1 + pk_2_rogue) (20/20);
     - Honest 2-signer & 4-signer BDN delinearized aggregate signatures pass live pairing
       verification (20/20 each);
     - BDN delinearization DEFEATS the rogue-key attack: with t_i = H_1(pk_i, pk_set),
       attacker forgery sig_att = [t_2 * x_2']H(m) is REJECTED by live pairing check (20/20),
       and the exact pairing discrepancy e(H(m), apk_bdn) / e(sig_att, G) equals
       e(H(m), G)^((t_1 - t_2) * x_1) != 1 (20/20), matching H3 verbatim.
  3. Live BLS12-381 (y^2 = x^3 + 4, 255-bit prime r) G1 point-level rogue-key cancellation
     vs BDN delinearization check (20/20) + unreduced [r]G_bls = O.
"""
import hashlib
import json

# 48-bit j=0 pairing curve y^2 = x^3 + 1 over p = 12*r - 1 (p = 11 mod 12)
P = 211106232535091
R = 17592186044591
COFACTOR = 12
NUM_TRIALS = 20


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


# ---- F_{p^2} = F_p[i] / (i^2 + 1) ----
def fp2_add(a, b):
    return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)


def fp2_sub(a, b):
    return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)


def fp2_mul(a, b):
    return ((a[0] * b[0] - a[1] * b[1]) % P, (a[0] * b[1] + a[1] * b[0]) % P)


def fp2_inv(a):
    n = (a[0] * a[0] + a[1] * a[1]) % P
    inv_n = pow(n, -1, P)
    return ((a[0] * inv_n) % P, (-a[1] * inv_n) % P)


def fp2_pow(a, e: int):
    if e < 0:
        a = fp2_inv(a)
        e = -e
    res = (1, 0)
    cur = a
    while e > 0:
        if e & 1:
            res = fp2_mul(res, cur)
        cur = fp2_mul(cur, cur)
        e >>= 1
    return res


# ---- Elliptic curve E: y^2 = x^3 + b over F_p ----
def ec_add(P1, P2, p: int):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(Pt, p: int):
    return None if Pt is None else (Pt[0], (-Pt[1]) % p)


def ec_mul_unreduced(k: int, Pt, p: int):
    if k < 0:
        k = -k
        Pt = ec_neg(Pt, p)
    res = None
    cur = Pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return res


def line_eval_fp2(A, B, Q2):
    """Evaluate chord/tangent line through A, B in E(F_p) at Q2 in E(F_{p^2}) minus E(F_p)."""
    qx, qy = Q2
    if A is None or B is None:
        return (1, 0)
    x1, y1 = A
    x2, y2 = B
    if x1 == x2 and (y1 + y2) % P == 0:
        # Vertical line x - x1
        return fp2_sub(qx, (x1, 0))
    if x1 == x2:
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    # y - y1 - lam * (x - x1)
    dx = fp2_sub(qx, (x1, 0))
    dy = fp2_sub(qy, (y1, 0))
    return fp2_sub(dy, fp2_mul((lam, 0), dx))


def modified_tate_pairing(P_pt, Q_pt, omega):
    """Live Miller-loop modified Tate pairing e(P, Q) = f_{R, P}(psi(Q))^((P^2 - 1) / R)."""
    if P_pt is None or Q_pt is None:
        return (1, 0)
    # Distortion map psi(x, y) = (omega * x, y) in E(F_{p^2})
    Q2 = (fp2_mul(omega, (Q_pt[0], 0)), (Q_pt[1], 0))
    f = (1, 0)
    T = P_pt
    bits = R.bit_length()
    for i in range(bits - 2, -1, -1):
        # Double step: f <- f^2 * l_{T, T}(Q2) / v_{2T}(Q2)
        f = fp2_mul(f, f)
        l_tt = line_eval_fp2(T, T, Q2)
        T = ec_add(T, T, P)
        f = fp2_mul(f, l_tt)
        if T is not None:
            v_2t = fp2_sub(Q2[0], (T[0], 0))
            f = fp2_mul(f, fp2_inv(v_2t))
        if (R >> i) & 1:
            l_tp = line_eval_fp2(T, P_pt, Q2)
            T = ec_add(T, P_pt, P)
            f = fp2_mul(f, l_tp)
            if T is not None:
                v_tp = fp2_sub(Q2[0], (T[0], 0))
                f = fp2_mul(f, fp2_inv(v_tp))
    assert T is None  # [R]P == O
    # Final exponentiation: (P^2 - 1) / R = (P - 1) * (P + 1) / R = 12 * (P - 1)
    final_exp = (P * P - 1) // R
    return fp2_pow(f, final_exp)


def bdn_weight(pk, pk_list, r: int) -> int:
    h = hashlib.sha256(b"T-8131:BDN_WEIGHT:")
    h.update(f"{pk}|".encode())
    for qk in pk_list:
        h.update(f"{qk},".encode())
    t = int.from_bytes(h.digest()[:16], "big") % r
    return t if t != 0 else 1


def det_scalar(tag: str, idx: int, r: int) -> int:
    h = hashlib.sha256(f"T-8131:{tag}:{idx}".encode()).digest()
    v = int.from_bytes(h[:16], "big") % r
    return v if v != 0 else 1


def main():
    violations = 0

    p_prime = is_probable_prime(P)
    r_prime = is_probable_prime(R)
    order_rel = (P + 1 == COFACTOR * R and P % 12 == 11)
    if not (p_prime and r_prime and order_rel):
        violations += 1

    # Construct primitive cube root of unity omega = (-1 + sqrt(3)*i) / 2 in F_{p^2}
    sqrt3 = pow(3, (P + 1) // 4, P)
    inv2 = (P + 1) // 2
    omega = ((-inv2) % P, (sqrt3 * inv2) % P)
    omega_ok = (
        omega != (1, 0)
        and fp2_add(fp2_add(fp2_mul(omega, omega), omega), (1, 0)) == (0, 0)
        and fp2_mul(fp2_mul(omega, omega), omega) == (1, 0)
    )
    if not omega_ok:
        violations += 1

    # Find generator G of E(F_p)[R]
    G = None
    for x in range(1, 500):
        rhs = (pow(x, 3, P) + 1) % P
        if rhs == 0:
            continue
        y = pow(rhs, (P + 1) // 4, P)
        if (y * y) % P == rhs:
            cand = ec_mul_unreduced(COFACTOR, (x, y), P)
            if cand is not None and ec_mul_unreduced(R, cand, P) is None:
                G = cand
                break
    rG_O = (G is not None and ec_mul_unreduced(R, G, P) is None)
    rm1G_neg = (G is not None and ec_mul_unreduced(R - 1, G, P) == ec_neg(G, P))

    # Certify live modified Tate pairing non-degeneracy & bilinearity
    eGG = modified_tate_pairing(G, G, omega)
    pairing_nondeg = (eGG != (1, 0) and fp2_pow(eGG, R) == (1, 0))
    bilin_ok = (
        modified_tate_pairing(ec_mul_unreduced(17, G, P), ec_mul_unreduced(29, G, P), omega)
        == fp2_pow(eGG, 17 * 29)
    )
    if not (rG_O and rm1G_neg and pairing_nondeg and bilin_ok):
        violations += 1

    naive_honest_ok = 0
    naive_rogue_forgery_accepted = 0
    bdn_honest_2_ok = 0
    bdn_honest_4_ok = 0
    bdn_rogue_rejected = 0
    bdn_discrepancy_exact_ok = 0

    for idx in range(NUM_TRIALS):
        x1 = det_scalar("x1", idx, R)
        x2 = det_scalar("x2", idx, R)
        x2p = det_scalar("x2p", idx, R)
        h_sc = det_scalar("msg_h", idx, R)

        pk1 = ec_mul_unreduced(x1, G, P)
        pk2 = ec_mul_unreduced(x2, G, P)
        H_m = ec_mul_unreduced(h_sc, G, P)

        # 1. Honest 2-signer naive BLS aggregate signature
        sig1 = ec_mul_unreduced(x1, H_m, P)
        sig2 = ec_mul_unreduced(x2, H_m, P)
        sig_naive = ec_add(sig1, sig2, P)
        apk_naive = ec_add(pk1, pk2, P)
        if modified_tate_pairing(sig_naive, G, omega) == modified_tate_pairing(H_m, apk_naive, omega):
            naive_honest_ok += 1
        else:
            violations += 1

        # 2. Concrete rogue-key forgery on naive BLS (attacker only knows pk1, NOT x1!)
        pk2_rogue = ec_add(ec_mul_unreduced(x2p, G, P), ec_neg(pk1, P), P)
        sig_rogue = ec_mul_unreduced(x2p, H_m, P)
        apk_naive_rogue = ec_add(pk1, pk2_rogue, P)
        if modified_tate_pairing(sig_rogue, G, omega) == modified_tate_pairing(H_m, apk_naive_rogue, omega):
            naive_rogue_forgery_accepted += 1
        else:
            violations += 1

        # 3. Honest 2-signer BDN delinearization
        t1_h = bdn_weight(pk1, [pk1, pk2], R)
        t2_h = bdn_weight(pk2, [pk1, pk2], R)
        sig_bdn_h = ec_add(ec_mul_unreduced(t1_h, sig1, P), ec_mul_unreduced(t2_h, sig2, P), P)
        apk_bdn_h = ec_add(ec_mul_unreduced(t1_h, pk1, P), ec_mul_unreduced(t2_h, pk2, P), P)
        if modified_tate_pairing(sig_bdn_h, G, omega) == modified_tate_pairing(H_m, apk_bdn_h, omega):
            bdn_honest_2_ok += 1
        else:
            violations += 1

        # 4. Honest 4-signer BDN delinearization
        xs4 = [det_scalar(f"x4_{j}", idx, R) for j in range(4)]
        pks4 = [ec_mul_unreduced(xj, G, P) for xj in xs4]
        ts4 = [bdn_weight(pkj, pks4, R) for pkj in pks4]
        sig4 = None
        apk4 = None
        for xj, pkj, tj in zip(xs4, pks4, ts4):
            sig4 = ec_add(sig4, ec_mul_unreduced((tj * xj) % R, H_m, P), P)
            apk4 = ec_add(apk4, ec_mul_unreduced(tj, pkj, P), P)
        if modified_tate_pairing(sig4, G, omega) == modified_tate_pairing(H_m, apk4, omega):
            bdn_honest_4_ok += 1
        else:
            violations += 1

        # 5. BDN delinearization defeats the rogue-key attack
        t1 = bdn_weight(pk1, [pk1, pk2_rogue], R)
        t2 = bdn_weight(pk2_rogue, [pk1, pk2_rogue], R)
        if (t1 - t2) % R == 0:
            violations += 1
            continue
        apk_bdn_rogue = ec_add(
            ec_mul_unreduced(t1, pk1, P),
            ec_mul_unreduced(t2, pk2_rogue, P),
            P,
        )
        sig_att = ec_mul_unreduced((t2 * x2p) % R, H_m, P)
        lhs_p = modified_tate_pairing(sig_att, G, omega)
        rhs_p = modified_tate_pairing(H_m, apk_bdn_rogue, omega)
        if lhs_p != rhs_p:
            bdn_rogue_rejected += 1
        else:
            violations += 1

        # Verify exact H3 pairing discrepancy: rhs_p / lhs_p == e(H_m, G)^((t1 - t2) * x1) != 1
        discrep = fp2_mul(rhs_p, fp2_inv(lhs_p))
        expected_discrep = fp2_pow(modified_tate_pairing(H_m, G, omega), ((t1 - t2) * x1) % R)
        if discrep == expected_discrep and discrep != (1, 0):
            bdn_discrepancy_exact_ok += 1
        else:
            violations += 1

    # 6. Live BLS12-381 G1 check (y^2 = x^3 + 4, 255-bit prime r)
    z_bls = -0xD201000000010000
    r_bls = z_bls**4 - z_bls**2 + 1
    h1_bls = ((z_bls - 1) ** 2) // 3
    p_bls = z_bls + h1_bls * r_bls
    G_bls = None
    for x in range(1, 200):
        rhs = (pow(x, 3, p_bls) + 4) % p_bls
        y = pow(rhs, (p_bls + 1) // 4, p_bls)
        if (y * y) % p_bls == rhs:
            cand = ec_mul_unreduced(h1_bls, (x, y), p_bls)
            if cand is not None and ec_mul_unreduced(r_bls, cand, p_bls) is None:
                G_bls = cand
                break
    bls381_rG_O = (G_bls is not None and ec_mul_unreduced(r_bls, G_bls, p_bls) is None)
    bls381_bdn_ok = 0
    for idx in range(NUM_TRIALS):
        x1 = det_scalar("bls_x1", idx, r_bls)
        x2p = det_scalar("bls_x2p", idx, r_bls)
        pk1 = ec_mul_unreduced(x1, G_bls, p_bls)
        pk2_rogue = ec_add(ec_mul_unreduced(x2p, G_bls, p_bls), ec_neg(pk1, p_bls), p_bls)
        # Naive cancels pk1 exactly: pk1 + pk2_rogue == [x2p]G_bls
        naive_cancel = (ec_add(pk1, pk2_rogue, p_bls) == ec_mul_unreduced(x2p, G_bls, p_bls))
        t1 = bdn_weight(pk1, [pk1, pk2_rogue], r_bls)
        t2 = bdn_weight(pk2_rogue, [pk1, pk2_rogue], r_bls)
        apk_bdn = ec_add(
            ec_mul_unreduced(t1, pk1, p_bls),
            ec_mul_unreduced(t2, pk2_rogue, p_bls),
            p_bls,
        )
        # BDN leaves residual [(t1 - t2)*x1]G_bls != O
        residual = ec_add(apk_bdn, ec_neg(ec_mul_unreduced((t2 * x2p) % r_bls, G_bls, p_bls), p_bls), p_bls)
        expected_res = ec_mul_unreduced(((t1 - t2) * x1) % r_bls, G_bls, p_bls)
        if naive_cancel and residual == expected_res and residual is not None:
            bls381_bdn_ok += 1
        else:
            violations += 1

    if not bls381_rG_O:
        violations += 1

    out = {
        "task": "T-8131",
        "pairing_curve_p": P,
        "pairing_curve_r": R,
        "omega_cube_root_ok": omega_ok,
        "pairing_curve_unreduced_rG_O": rG_O,
        "pairing_nondegenerate": pairing_nondeg,
        "pairing_bilinear_ok": bilin_ok,
        "trials": NUM_TRIALS,
        "naive_honest_agg_ok": naive_honest_ok,
        "naive_rogue_key_forgery_accepted": naive_rogue_forgery_accepted,
        "bdn_honest_2signer_ok": bdn_honest_2_ok,
        "bdn_honest_4signer_ok": bdn_honest_4_ok,
        "bdn_rogue_key_forgery_rejected": bdn_rogue_rejected,
        "bdn_exact_h3_discrepancy_ok": bdn_discrepancy_exact_ok,
        "bls12_381_unreduced_rG_O": bls381_rG_O,
        "bls12_381_rogue_vs_bdn_ok": bls381_bdn_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and naive_rogue_forgery_accepted == NUM_TRIALS
            and bdn_rogue_rejected == NUM_TRIALS
            and bls381_bdn_ok == NUM_TRIALS
        ),
    }
    print("T-8131 BLS rogue-key forgery & BDN delinearization verifier: live j=0 pairings + BLS12-381.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
