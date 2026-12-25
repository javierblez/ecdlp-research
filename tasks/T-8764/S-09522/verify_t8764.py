#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8764.

Derives BOTH nontrivial cube roots of unity beta_1, beta_2 (mod p) and
lambda_1, lambda_2 (mod n) directly from exact secp256k1 parameters (p, n, G)
without hardcoding beta or lambda, identifies the unique pairing phi(G) = [lambda]G,
and verifies across 100 deterministic random points P_i = [k_i]G and pairs (P_i, Q_i):
  (a) phi(P_i) = [lambda]P_i, phi^2(P_i) = [lambda^2 mod n]P_i = [-1 - lambda]P_i,
      and phi^3(P_i) = P_i (plus conjugate pairing);
  (b) P_i + phi(P_i) + phi^2(P_i) = O;
  (c) exact homomorphism phi(P_i + Q_i) = phi(P_i) + phi(Q_i) plus doubling/inverse edges.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_G = (SECP_GX, SECP_GY)
TRIALS = 100
SEED = 8764


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def derive_cube_roots_of_unity(mod):
    """Derive both nontrivial cube roots of unity mod `mod` directly via g^((mod-1)//3)."""
    if (mod - 1) % 3 != 0:
        raise ValueError("mod != 1 (mod 3)")
    exp = (mod - 1) // 3
    for base in range(2, 100):
        r1 = pow(base, exp, mod)
        if r1 != 1 and (r1 * r1 + r1 + 1) % mod == 0:
            r2 = (r1 * r1) % mod
            return base, r1, r2
    raise RuntimeError("Failed to find nontrivial cube root of unity")


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (pow(x, 3, SECP_P) + 7)) % SECP_P == 0


def aff_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % SECP_P)


def aff_add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    x1, y1 = A
    x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % SECP_P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % SECP_P, -1, SECP_P) % SECP_P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % SECP_P, -1, SECP_P) % SECP_P
    x3 = (lam * lam - x1 - x2) % SECP_P
    y3 = (lam * (x1 - x3) - y1) % SECP_P
    return (x3, y3)


def jac_dbl(X, Y, Z):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    A = X * X % SECP_P
    B = Y * Y % SECP_P
    C = B * B % SECP_P
    D = 2 * ((X + B) * (X + B) - A - C) % SECP_P
    E = 3 * A % SECP_P
    F = E * E % SECP_P
    X3 = (F - 2 * D) % SECP_P
    Y3 = (E * (D - X3) - 8 * C) % SECP_P
    Z3 = 2 * Y * Z % SECP_P
    return (X3, Y3, Z3)


def jac_madd(X, Y, Z, x2, y2):
    if Z == 0:
        return (x2, y2, 1)
    Z2 = Z * Z % SECP_P
    U2 = x2 * Z2 % SECP_P
    S2 = y2 * Z % SECP_P * Z2 % SECP_P
    H = (U2 - X) % SECP_P
    r = 2 * (S2 - Y) % SECP_P
    if H == 0:
        if r == 0:
            return jac_dbl(X, Y, Z)
        return (0, 1, 0)
    HH = H * H % SECP_P
    I = 4 * HH % SECP_P
    J = H * I % SECP_P
    V = X * I % SECP_P
    X3 = (r * r - J - 2 * V) % SECP_P
    Y3 = (r * (V - X3) - 2 * Y * J) % SECP_P
    Z3 = ((Z + H) * (Z + H) - Z2 - HH) % SECP_P
    return (X3, Y3, Z3)


def jac_to_aff(Q):
    X, Y, Z = Q
    if Z == 0:
        return None
    inv = pow(Z, -1, SECP_P)
    inv2 = inv * inv % SECP_P
    inv3 = inv2 * inv % SECP_P
    return (X * inv2 % SECP_P, Y * inv3 % SECP_P)


def unreduced_scalar_mul(k, pt):
    """Exact unreduced MSB-first binary double-and-add; never reduces k."""
    if k == 0 or pt is None:
        return None
    X, Y, Z = pt[0], pt[1], 1
    for bit in bin(k)[3:]:
        X, Y, Z = jac_dbl(X, Y, Z)
        if bit == "1":
            X, Y, Z = jac_madd(X, Y, Z, pt[0], pt[1])
    return jac_to_aff((X, Y, Z))


def phi_map(pt, beta):
    if pt is None:
        return None
    return ((beta * pt[0]) % SECP_P, pt[1])


def main():
    t0 = time.perf_counter()
    violations = 0

    p_prime = is_probable_prime(SECP_P)
    n_prime = is_probable_prime(SECP_N)
    g_on_curve = on_curve(SECP_G)
    g_order_unreduced = (
        unreduced_scalar_mul(SECP_N, SECP_G) is None
        and unreduced_scalar_mul(SECP_N - 1, SECP_G) == aff_neg(SECP_G)
    )
    if not (p_prime and n_prime and g_on_curve and g_order_unreduced):
        violations += 1

    # Derive both nontrivial cube roots of unity directly from p and n
    beta_base, beta1, beta2 = derive_cube_roots_of_unity(SECP_P)
    lam_base, lam1, lam2 = derive_cube_roots_of_unity(SECP_N)

    # Canonical ordering: choose the smaller root as primary beta
    if beta2 < beta1:
        beta1, beta2 = beta2, beta1

    beta_roots_ok = (
        beta1 != 1
        and beta2 != 1
        and beta1 != beta2
        and (beta1 * beta1 + beta1 + 1) % SECP_P == 0
        and (beta2 * beta2 + beta2 + 1) % SECP_P == 0
        and (beta1 * beta1) % SECP_P == beta2
        and (beta1 + beta2 + 1) % SECP_P == 0
        and (beta1 * beta2) % SECP_P == 1
    )
    lam_roots_ok = (
        lam1 != 1
        and lam2 != 1
        and lam1 != lam2
        and (lam1 * lam1 + lam1 + 1) % SECP_N == 0
        and (lam2 * lam2 + lam2 + 1) % SECP_N == 0
        and (lam1 * lam1) % SECP_N == lam2
        and (lam1 + lam2 + 1) % SECP_N == 0
        and (lam1 * lam2) % SECP_N == 1
    )
    if not (beta_roots_ok and lam_roots_ok):
        violations += 1

    # Identify unique pairing among all 4 (beta_a, lam_b) combinations on G
    phi_b1_G = phi_map(SECP_G, beta1)
    phi_b2_G = phi_map(SECP_G, beta2)
    l1_G = unreduced_scalar_mul(lam1, SECP_G)
    l2_G = unreduced_scalar_mul(lam2, SECP_G)

    matches = []
    for b_idx, (bv, pb) in enumerate(((beta1, phi_b1_G), (beta2, phi_b2_G))):
        for l_idx, (lv, pl) in enumerate(((lam1, l1_G), (lam2, l2_G))):
            if pb == pl:
                matches.append((b_idx, l_idx, bv, lv))

    unique_pairing_ok = (
        len(matches) == 2
        and matches[0][0] == 0
        and matches[1][0] == 1
        and matches[0][1] != matches[1][1]
    )
    if not unique_pairing_ok:
        violations += 1
        sys.exit(1)

    beta = matches[0][2]
    lam = matches[0][3]
    beta_conj = matches[1][2]
    lam_conj = matches[1][3]
    lam_sq = (lam * lam) % SECP_N
    neg1_minus_lam = (-1 - lam) % SECP_N
    lam_sq_eq_neg1_minus_lam = (lam_sq == neg1_minus_lam == lam_conj)
    if not lam_sq_eq_neg1_minus_lam:
        violations += 1

    # Verify all identities across 100 deterministic random points P_i and Q_i
    rng = random.Random(SEED)
    phi_eq_lam_ok = 0
    phi2_eq_lam2_ok = 0
    phi3_eq_id_ok = 0
    conj_pairing_ok = 0
    orbit_sum_O_ok = 0
    hom_add_ok = 0
    hom_dbl_ok = 0
    hom_inv_ok = 0

    for _ in range(TRIALS):
        k = rng.randrange(1, SECP_N)
        m = rng.randrange(1, SECP_N)
        P = unreduced_scalar_mul(k, SECP_G)
        Q = unreduced_scalar_mul(m, SECP_G)

        phiP = phi_map(P, beta)
        phi2P = phi_map(phiP, beta)
        phi3P = phi_map(phi2P, beta)
        lamP = unreduced_scalar_mul(lam, P)
        lam2P = unreduced_scalar_mul(lam_sq, P)

        if on_curve(phiP) and phiP == lamP:
            phi_eq_lam_ok += 1
        else:
            violations += 1

        if on_curve(phi2P) and phi2P == lam2P:
            phi2_eq_lam2_ok += 1
        else:
            violations += 1

        if phi3P == P:
            phi3_eq_id_ok += 1
        else:
            violations += 1

        if phi_map(P, beta_conj) == unreduced_scalar_mul(lam_conj, P):
            conj_pairing_ok += 1
        else:
            violations += 1

        if aff_add(aff_add(P, phiP), phi2P) is None:
            orbit_sum_O_ok += 1
        else:
            violations += 1

        phiQ = phi_map(Q, beta)
        if phi_map(aff_add(P, Q), beta) == aff_add(phiP, phiQ):
            hom_add_ok += 1
        else:
            violations += 1

        if phi_map(aff_add(P, P), beta) == aff_add(phiP, phiP):
            hom_dbl_ok += 1
        else:
            violations += 1

        negP = aff_neg(P)
        if (
            phi_map(aff_add(P, negP), beta) is None
            and aff_add(phiP, phi_map(negP, beta)) is None
        ):
            hom_inv_ok += 1
        else:
            violations += 1

    ok = (
        violations == 0
        and p_prime
        and n_prime
        and g_on_curve
        and g_order_unreduced
        and beta_roots_ok
        and lam_roots_ok
        and unique_pairing_ok
        and lam_sq_eq_neg1_minus_lam
        and phi_eq_lam_ok == TRIALS
        and phi2_eq_lam2_ok == TRIALS
        and phi3_eq_id_ok == TRIALS
        and conj_pairing_ok == TRIALS
        and orbit_sum_O_ok == TRIALS
        and hom_add_ok == TRIALS
        and hom_dbl_ok == TRIALS
        and hom_inv_ok == TRIALS
    )

    out = {
        "task": "T-8764",
        "curve": "secp256k1",
        "seed": SEED,
        "trials": TRIALS,
        "p_probable_prime_ok": p_prime,
        "n_probable_prime_ok": n_prime,
        "g_on_curve_ok": g_on_curve,
        "g_order_unreduced_ok": g_order_unreduced,
        "beta_derivation_base": beta_base,
        "lambda_derivation_base": lam_base,
        "beta_hex": hex(beta),
        "beta_conj_hex": hex(beta_conj),
        "lambda_hex": hex(lam),
        "lambda_conj_hex": hex(lam_conj),
        "beta_roots_ok": beta_roots_ok,
        "lambda_roots_ok": lam_roots_ok,
        "unique_pairing_matches_of_4": len(matches),
        "unique_pairing_ok": unique_pairing_ok,
        "lambda_sq_eq_neg1_minus_lambda": lam_sq_eq_neg1_minus_lam,
        "phi_eq_lambda_ok": phi_eq_lam_ok,
        "phi2_eq_lambda2_ok": phi2_eq_lam2_ok,
        "phi3_eq_id_ok": phi3_eq_id_ok,
        "conj_pairing_ok": conj_pairing_ok,
        "orbit_sum_O_ok": orbit_sum_O_ok,
        "hom_add_ok": hom_add_ok,
        "hom_dbl_ok": hom_dbl_ok,
        "hom_inv_ok": hom_inv_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8764 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
