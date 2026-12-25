#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9142:
Explicit Velu 2-isogeny phi: E -> E' and dual hat_phi: E' -> E'' on 255-bit
Curve25519 (p = 2^255 - 19, A = 486662, order 8*r).

Verifies:
  1. Short Weierstrass conversion x = x_M + A/3, 2-torsion kernel T0 = (A/3, 0);
  2. Explicit Velu 2-isogeny phi: E -> E' and dual hat_phi: E' -> E'' at (-2*r0, 0),
     confirming exact isomorphism (a'', b'') == (16*a, 64*b), j(E) != j(E'), and j(E'') == j(E);
  3. Base point G (Montgomery x_M = 9) and G' = phi(G) have exact prime order r
     via strictly unreduced double-and-add [r]G = O and [r]G' = O (plus MR primality of p, r);
  4. 50/50 seeded random homomorphism checks phi(k1*G + k2*G) == phi(k1*G) + phi(k2*G);
  5. 50/50 seeded random dual-composition checks hat_phi(phi(k*G)) == (4*x([2k]G), 8*y([2k]G))
     and 50/50 reverse dual checks phi(iota(hat_phi(k*G'))) == [2k]G'.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the last stdout line
(large integers serialized as decimal/hex strings). No ECDLP security claim.
"""
import json
import random
import sys
import time

SEED = 9142
N_PAIRS = 50
N_DUAL = 50

P = (1 << 255) - 19
A_MONT = 486662
R_ORDER = (1 << 252) + 27742317777372353535851937790883648493


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
             47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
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


def sqrt_mod_p25519(n: int) -> int:
    """Square root mod p = 2^255 - 19 (p = 5 mod 8), returning canonical even root."""
    n %= P
    if n == 0:
        return 0
    x = pow(n, (P + 3) // 8, P)
    if (x * x) % P != n:
        x = (x * pow(2, (P - 1) // 4, P)) % P
    if (x * x) % P != n:
        raise ValueError("Non-residue in sqrt_mod_p25519")
    return x if (x & 1) == 0 else (P - x)


def on_sw(Pt, a: int, b: int) -> bool:
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, P) + a * x + b)) % P == 0


def j_invariant(a: int, b: int) -> int:
    a3_4 = (4 * pow(a, 3, P)) % P
    disc = (a3_4 + 27 * b * b) % P
    if disc == 0:
        raise ValueError("Singular curve")
    return (1728 * a3_4 * pow(disc, -1, P)) % P


def sw_add_aff(P1, P2, a: int):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


# Jacobian projective arithmetic for fast, exact, strictly unreduced scalar multiplication
def jac_dbl(Q, a: int):
    X1, Y1, Z1 = Q
    if Z1 == 0 or Y1 == 0:
        return (1, 1, 0)
    Y1_sq = (Y1 * Y1) % P
    S = (4 * X1 * Y1_sq) % P
    Z1_sq = (Z1 * Z1) % P
    M = (3 * X1 * X1 + a * Z1_sq * Z1_sq) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * Y1_sq * Y1_sq) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_add(Q1, Q2, a: int):
    X1, Y1, Z1 = Q1
    X2, Y2, Z2 = Q2
    if Z1 == 0:
        return Q2
    if Z2 == 0:
        return Q1
    Z1_sq = (Z1 * Z1) % P
    Z2_sq = (Z2 * Z2) % P
    U1 = (X1 * Z2_sq) % P
    U2 = (X2 * Z1_sq) % P
    S1 = (Y1 * Z2 * Z2_sq) % P
    S2 = (Y2 * Z1 * Z1_sq) % P
    if U1 == U2:
        if S1 != S2:
            return (1, 1, 0)
        return jac_dbl(Q1, a)
    H = (U2 - U1) % P
    R = (S2 - S1) % P
    H_sq = (H * H) % P
    H_cu = (H * H_sq) % P
    U1_H_sq = (U1 * H_sq) % P
    X3 = (R * R - H_cu - 2 * U1_H_sq) % P
    Y3 = (R * (U1_H_sq - X3) - S1 * H_cu) % P
    Z3 = (H * Z1 * Z2) % P
    return (X3, Y3, Z3)


def jac_to_aff(Q):
    X, Y, Z = Q
    if Z == 0:
        return None
    invZ = pow(Z, -1, P)
    invZ2 = (invZ * invZ) % P
    return ((X * invZ2) % P, (Y * invZ2 * invZ) % P)


def sw_mul(k: int, Pt, a: int):
    """Strictly unreduced double-and-add scalar multiplication (never reduces k mod r)."""
    if k == 0 or Pt is None:
        return None
    if k < 0:
        Pt = (Pt[0], (-Pt[1]) % P)
        k = -k
    R = (1, 1, 0)
    Q = (Pt[0], Pt[1], 1)
    m = k
    while m > 0:
        if m & 1:
            R = jac_add(R, Q, a)
        Q = jac_dbl(Q, a)
        m >>= 1
    return jac_to_aff(R)


def velu2_eval(Pt, r0: int, t: int):
    """Explicit Velu 2-isogeny with kernel <(r0, 0)> and t = 3*r0^2 + a:
    X = x + t/(x - r0), Y = y*(1 - t/(x - r0)^2)."""
    if Pt is None:
        return None
    x, y = Pt
    dx = (x - r0) % P
    if dx == 0:
        return None  # Kernel point (r0, 0) maps to O
    inv_dx = pow(dx, -1, P)
    inv_dx2 = (inv_dx * inv_dx) % P
    X = (x + t * inv_dx) % P
    Y = (y * (1 - t * inv_dx2)) % P
    return (X, Y)


def main() -> int:
    t0 = time.perf_counter()
    violations = 0

    p_prime = is_probable_prime(P)
    r_prime = is_probable_prime(R_ORDER)
    if not (p_prime and r_prime):
        violations += 1

    # 1. Convert Curve25519 to short Weierstrass E: y^2 = x^3 + a*x + b
    inv3 = pow(3, -1, P)
    r0 = (A_MONT * inv3) % P
    a = (1 - A_MONT * A_MONT * inv3) % P
    b = (2 * pow(A_MONT, 3, P) * pow(27, -1, P) - A_MONT * inv3) % P

    # Verify T0 = (r0, 0) is an exact 2-torsion point on E
    T0 = (r0, 0)
    t0_on_E = on_sw(T0, a, b) and (sw_add_aff(T0, T0, a) is None)
    if not t0_on_E:
        violations += 1

    # 2. Construct Velu 2-isogeny phi: E -> E'
    t_velu = (3 * r0 * r0 + a) % P
    w_velu = (r0 * t_velu) % P
    a_p = (a - 5 * t_velu) % P
    b_p = (b - 7 * w_velu) % P

    # Construct dual Velu 2-isogeny hat_phi: E' -> E'' at T1 = (-2*r0, 0)
    r1 = (-2 * r0) % P
    T1 = (r1, 0)
    t1_on_Ep = on_sw(T1, a_p, b_p) and (sw_add_aff(T1, T1, a_p) is None)
    if not t1_on_Ep:
        violations += 1

    t_dual = (3 * r1 * r1 + a_p) % P
    w_dual = (r1 * t_dual) % P
    a_pp = (a_p - 5 * t_dual) % P
    b_pp = (b_p - 7 * w_dual) % P

    # Check exact isomorphism (a'', b'') == (16*a, 64*b)
    iso_rescaling_ok = (a_pp == (16 * a) % P) and (b_pp == (64 * b) % P)
    if not iso_rescaling_ok:
        violations += 1

    # Compute j-invariants and verify j(E) != j(E') and j(E'') == j(E)
    j_E = j_invariant(a, b)
    j_Ep = j_invariant(a_p, b_p)
    j_Epp = j_invariant(a_pp, b_pp)
    j_distinct = (j_E != j_Ep)
    j_dual_eq = (j_Epp == j_E)
    if not (j_distinct and j_dual_eq):
        violations += 1

    # 3. Construct Curve25519 base point G (x_M = 9) on E and G' = phi(G) on E'
    xM_G = 9
    rhs_G = (pow(xM_G, 3, P) + A_MONT * xM_G * xM_G + xM_G) % P
    y_G = sqrt_mod_p25519(rhs_G)
    G = ((xM_G + r0) % P, y_G)
    if not on_sw(G, a, b):
        violations += 1

    # Certify exact prime order r of G (unreduced [r]G = O, G != O)
    G_order_ok = (G is not None) and (sw_mul(R_ORDER, G, a) is None)
    if not G_order_ok:
        violations += 1

    # Map G -> G' = phi(G) on E' and certify exact prime order r (unreduced [r]G' = O, G' != O)
    Gp = velu2_eval(G, r0, t_velu)
    Gp_on_Ep = (Gp is not None) and on_sw(Gp, a_p, b_p)
    Gp_order_ok = Gp_on_Ep and (sw_mul(R_ORDER, Gp, a_p) is None)
    if not (Gp_on_Ep and Gp_order_ok):
        violations += 1

    # Verify kernel annihilations
    ker_phi_ok = (velu2_eval(T0, r0, t_velu) is None)
    ker_hat_ok = (velu2_eval(T1, r1, t_dual) is None)
    if not (ker_phi_ok and ker_hat_ok):
        violations += 1

    # 4. 50/50 random homomorphism pairs phi(k1*G + k2*G) == phi(k1*G) + phi(k2*G)
    rng = random.Random(SEED)
    hom_ok = 0
    for _ in range(N_PAIRS):
        k1 = rng.randrange(1, R_ORDER)
        k2 = rng.randrange(1, R_ORDER)
        P1 = sw_mul(k1, G, a)
        P2 = sw_mul(k2, G, a)
        Psum = sw_add_aff(P1, P2, a)
        lhs = velu2_eval(Psum, r0, t_velu)
        phi_P1 = velu2_eval(P1, r0, t_velu)
        phi_P2 = velu2_eval(P2, r0, t_velu)
        rhs = sw_add_aff(phi_P1, phi_P2, a_p)
        if (lhs == rhs) and on_sw(lhs, a_p, b_p) and on_sw(phi_P1, a_p, b_p) and on_sw(phi_P2, a_p, b_p):
            hom_ok += 1
        else:
            violations += 1

    # 5. 50/50 random dual-composition checks:
    #    hat_phi(phi(k*G)) == (4*x([2k]G), 8*y([2k]G)) on E''
    #    and iota(hat_phi(phi(k*G))) == [2k]G on E,
    #    plus reverse dual phi(iota(hat_phi(k*G'))) == [2k]G' on E'
    inv4 = pow(4, -1, P)
    inv8 = pow(8, -1, P)
    dual_fwd_ok = 0
    dual_rev_ok = 0
    for _ in range(N_DUAL):
        k = rng.randrange(1, R_ORDER)
        Pk = sw_mul(k, G, a)
        P2k = sw_add_aff(Pk, Pk, a)
        Q1 = velu2_eval(Pk, r0, t_velu)
        Q2 = velu2_eval(Q1, r1, t_dual)
        expected_Epp = ((4 * P2k[0]) % P, (8 * P2k[1]) % P)
        rescaled_E = ((Q2[0] * inv4) % P, (Q2[1] * inv8) % P)
        if on_sw(Q2, a_pp, b_pp) and (Q2 == expected_Epp) and (rescaled_E == P2k):
            dual_fwd_ok += 1
        else:
            violations += 1

        # Reverse dual on E': phi(iota(hat_phi(k*G'))) == [2k]G'
        Rp = sw_mul(k, Gp, a_p)
        R2p = sw_add_aff(Rp, Rp, a_p)
        Hpp = velu2_eval(Rp, r1, t_dual)
        H_E = ((Hpp[0] * inv4) % P, (Hpp[1] * inv8) % P)
        back_Ep = velu2_eval(H_E, r0, t_velu)
        if on_sw(H_E, a, b) and (back_Ep == R2p):
            dual_rev_ok += 1
        else:
            violations += 1

    hyp_ok = (
        violations == 0
        and p_prime and r_prime
        and t0_on_E and t1_on_Ep
        and iso_rescaling_ok and j_distinct and j_dual_eq
        and G_order_ok and Gp_order_ok
        and ker_phi_ok and ker_hat_ok
        and hom_ok == N_PAIRS
        and dual_fwd_ok == N_DUAL
        and dual_rev_ok == N_DUAL
    )

    out = {
        "task": "T-9142",
        "seed": SEED,
        "curve": "Curve25519",
        "p_bits": P.bit_length(),
        "r_bits": R_ORDER.bit_length(),
        "p_probable_prime": p_prime,
        "r_probable_prime": r_prime,
        "t0_kernel_ok": t0_on_E and ker_phi_ok,
        "t1_dual_kernel_ok": t1_on_Ep and ker_hat_ok,
        "iso_16a_64b_ok": iso_rescaling_ok,
        "j_E_hex": hex(j_E),
        "j_Ep_hex": hex(j_Ep),
        "j_Epp_hex": hex(j_Epp),
        "j_E_neq_j_Ep": j_distinct,
        "j_Epp_eq_j_E": j_dual_eq,
        "G_order_r_ok": G_order_ok,
        "Gp_on_Ep_ok": Gp_on_Ep,
        "Gp_order_r_ok": Gp_order_ok,
        "hom_pairs_tested": N_PAIRS,
        "hom_pairs_ok": hom_ok,
        "dual_fwd_tested": N_DUAL,
        "dual_fwd_ok": dual_fwd_ok,
        "dual_rev_tested": N_DUAL,
        "dual_rev_ok": dual_rev_ok,
        "hypothesis_verdict": "verified" if hyp_ok else "falsified",
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": hyp_ok,
    }

    elapsed = time.perf_counter() - t0
    print(f"j(E)   = {hex(j_E)}", file=sys.stderr)
    print(f"j(E')  = {hex(j_Ep)}", file=sys.stderr)
    print(f"j(E'') = {hex(j_Epp)} (== j(E): {j_dual_eq}, != j(E'): {j_distinct})", file=sys.stderr)
    print(
        f"Completed T-9142 in {elapsed:.3f}s: [r]G=O:{G_order_ok}, [r]phi(G)=O:{Gp_order_ok}, "
        f"hom={hom_ok}/{N_PAIRS}, dual_fwd={dual_fwd_ok}/{N_DUAL}, dual_rev={dual_rev_ok}/{N_DUAL}, "
        f"iso(16a,64b)={iso_rescaling_ok}, verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON: {compact}")
    return 0 if hyp_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
