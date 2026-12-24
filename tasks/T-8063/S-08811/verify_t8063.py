#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8063 (Blind-Schnorr.1):
Concrete secp256k1 verification accompanying BlindSchnorr.lean:
1. Unreduced [r]G = O and [r-1]G = -G certification on secp256k1.
2. Blind Schnorr completeness (50/50 trials): R' = R + [alpha]G + [beta]PK,
   c = (c' + beta) mod r, s = (k + c*x) mod r, s' = (s + alpha) mod r,
   checking [s']G == R' + [c']PK.
3. Perfect unlinkability & uniqueness mod r (50/50 cross-links): for arbitrary
   independent valid signer transcript (R1, c1, s1) and valid signature (R2', c2', s2'),
   reconstruct unique linking (alpha_link, beta_link) mod r, verify exact
   R1 + [alpha_link]G + [beta_link]PK == R2', and verify that any perturbed
   (alpha_link + da, beta_link + db) with da, db in 1..r-1 fails to link.
4. Linear ROS identity (20/20 trials across ell = 8 parallel sessions):
   given ell valid transcripts (R_i, c_i, s_i), random weights rho_i and shift t,
   verify R* = sum(rho_i R_i) + [t]G, c* = sum(rho_i c_i) mod r,
   s* = (sum(rho_i s_i) + t) mod r satisfies [s*]G == R* + [c*]PK.

Emits flat timing-free scalar ECDLP_RESULT_JSON. No o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json
import time

# secp256k1 parameters (inline)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)


def ec_neg(Pt):
    return None if Pt is None else (Pt[0], (-Pt[1]) % P)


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
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def jac_dbl(J):
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return (1, 1, 0)
    Y2 = (Y * Y) % P
    S = (4 * X * Y2) % P
    M = (3 * X * X) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)


def jac_madd(J, Q):
    if J is None or J[2] == 0:
        return (Q[0], Q[1], 1)
    X1, Y1, Z1 = J
    x2, y2 = Q
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 * Z1Z1) % P
    H = (U2 - X1) % P
    r = (S2 - Y1) % P
    if H == 0:
        return jac_dbl(J) if r == 0 else (1, 1, 0)
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (X1 * HH) % P
    X3 = (r * r - HHH - 2 * V) % P
    Y3 = (r * (V - X3) - Y1 * HHH) % P
    Z3 = (Z1 * H) % P
    return (X3, Y3, Z3)


def jac_to_aff(J):
    if J is None or J[2] == 0:
        return None
    X, Y, Z = J
    zi = pow(Z, -1, P)
    z2 = (zi * zi) % P
    return ((X * z2) % P, (Y * z2 * zi) % P)


def ec_mul_unreduced(k, Pt):
    """Unreduced binary Jacobian ladder (never performs k %= R)."""
    if k == 0 or Pt is None:
        return None
    acc = None
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = jac_dbl(acc)
        if bit == "1":
            acc = jac_madd(acc, Pt)
    return jac_to_aff(acc)


def det_scalar(tag):
    h = int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big")
    return 1 + (h % (R - 1))


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Unreduced secp256k1 generator order check
    if (GY * GY - (pow(GX, 3, P) + 7)) % P != 0:
        violations += 1
    if ec_mul_unreduced(R, G) is not None:
        violations += 1
    if ec_mul_unreduced(R - 1, G) != ec_neg(G):
        violations += 1

    x = det_scalar("T-8063:sk")
    PK = ec_mul_unreduced(x, G)

    # 2. Blind Schnorr completeness (50 trials)
    transcripts = []
    signatures = []
    complete_ok = 0
    for i in range(50):
        k = det_scalar(f"T-8063:k:{i}")
        alpha = det_scalar(f"T-8063:alpha:{i}")
        beta = det_scalar(f"T-8063:beta:{i}")
        c_prime = det_scalar(f"T-8063:cprime:{i}")

        R_pt = ec_mul_unreduced(k, G)
        R_prime = ec_add(ec_add(R_pt, ec_mul_unreduced(alpha, G)), ec_mul_unreduced(beta, PK))
        c = (c_prime + beta) % R
        s = (k + c * x) % R
        s_prime = (s + alpha) % R

        lhs = ec_mul_unreduced(s_prime, G)
        rhs = ec_add(R_prime, ec_mul_unreduced(c_prime, PK))
        if lhs == rhs:
            complete_ok += 1
        else:
            violations += 1
        transcripts.append((R_pt, c, s))
        signatures.append((R_prime, c_prime, s_prime))

    # 3. Perfect unlinkability & uniqueness mod r (50 cross-links)
    unlink_ok = 0
    unique_reject_ok = 0
    for i in range(50):
        R1, c1, s1 = transcripts[i]
        R2p, c2p, s2p = signatures[(i + 17) % 50]
        a_link = (s2p - s1) % R
        b_link = (c1 - c2p) % R
        R_recon = ec_add(ec_add(R1, ec_mul_unreduced(a_link, G)), ec_mul_unreduced(b_link, PK))
        if ((c2p + b_link) % R == c1
                and (s1 + a_link) % R == s2p
                and R_recon == R2p):
            unlink_ok += 1
        else:
            violations += 1

        # Perturb alpha and beta by non-zero mod r -> uniqueness violation rejected
        a_bad = (a_link + det_scalar(f"T-8063:da:{i}")) % R
        b_bad = (b_link + det_scalar(f"T-8063:db:{i}")) % R
        if (s1 + a_bad) % R != s2p and (c2p + b_bad) % R != c1:
            unique_reject_ok += 1
        else:
            violations += 1

    # 4. Linear ROS identity across ell = 8 parallel sessions (20 trials)
    ell = 8
    ros_ok = 0
    for trial in range(20):
        sess = transcripts[trial : trial + ell]
        rhos = [det_scalar(f"T-8063:ros:{trial}:rho:{j}") for j in range(ell)]
        t_shift = det_scalar(f"T-8063:ros:{trial}:t")

        R_star = ec_mul_unreduced(t_shift, G)
        c_star = 0
        s_star = t_shift % R
        for (Rj, cj, sj), rho in zip(sess, rhos):
            R_star = ec_add(R_star, ec_mul_unreduced(rho, Rj))
            c_star = (c_star + rho * cj) % R
            s_star = (s_star + rho * sj) % R

        if ec_mul_unreduced(s_star, G) == ec_add(R_star, ec_mul_unreduced(c_star, PK)):
            ros_ok += 1
        else:
            violations += 1

    res = {
        "blind_schnorr_complete_exact": complete_ok,
        "blind_schnorr_complete_trials": 50,
        "curve": "secp256k1",
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "ok": (
            violations == 0
            and complete_ok == 50
            and unlink_ok == 50
            and unique_reject_ok == 50
            and ros_ok == 20
        ),
        "order_checked_unreduced": True,
        "ros_ell": ell,
        "ros_linear_exact": ros_ok,
        "ros_linear_trials": 20,
        "task": "T-8063",
        "unlink_cross_links_exact": unlink_ok,
        "unlink_uniqueness_perturbations_rejected": unique_reject_ok,
        "violations": violations,
    }
    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8063 BlindSchnorr: complete={complete_ok}/50, unlink={unlink_ok}/50, "
        f"unique_reject={unique_reject_ok}/50, ros_linear(ell={ell})={ros_ok}/20, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
