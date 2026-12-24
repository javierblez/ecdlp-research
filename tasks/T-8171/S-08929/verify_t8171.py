#!/usr/bin/env python3
"""Pure-stdlib verifier for T-8171 (ECDLP.R388J0.H3).

Checks Meloni's Co-Z conjugate addition ZADDC on 50 deterministic secp256k1 pairs:
  * ZADDC returns P+Q and P-Q with a shared Jacobian Z3 = Z*(X2-X1);
  * both outputs lie on y^2 = x^3 + 7 and match affine point addition/negation;
  * the coordinate gap X3^- - X3^+ equals 4*Y1*Y2 in the co-Z coordinates;
  * for a nontrivial cube root beta^3 = 1 (mod p), W1, W2, A1 and X3+/Y3+/X3-/Y3-
    are exactly phi-invariant under (X1,X2) -> (beta*X1,beta*X2), Z3 maps to beta*Z3,
    and (X3:Y3:beta*Z3) is projectively equivalent to (beta*X3:Y3:Z3).
All arithmetic is standard library only and deterministic.
"""

import hashlib
import json

# secp256k1: y^2 = x^3 + 7 over F_p, generator G of prime order r.
P_MOD = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A_COEF = 0
B_COEF = 7
N_ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
INF = None  # point at infinity in affine/Jacobian-compatible routines (0,0,1)


def inv(x, p=P_MOD):
    return pow(x % p, -1, p)


def on_curve_affine(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A_COEF * x + B_COEF)) % P_MOD == 0


def jac_double(pt):
    if pt is None:
        return None
    X, Y, Z = pt
    if Z % P_MOD == 0 or Y % P_MOD == 0:
        return None
    p = P_MOD
    A = X * X % p
    B = Y * Y % p
    C = B * B % p
    D = 2 * ((X + B) * (X + B) - A - C) % p
    E = 3 * A % p
    F = E * E % p
    X3 = (F - 2 * D) % p
    Y3 = (E * (D - X3) - 8 * C) % p
    Z3 = 2 * Y * Z % p
    return (X3, Y3, Z3)


def jac_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    p = P_MOD
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    Z1Z1 = Z1 * Z1 % p
    Z2Z2 = Z2 * Z2 % p
    U1 = X1 * Z2Z2 % p
    U2 = X2 * Z1Z1 % p
    S1 = Y1 * Z2 % p * Z2Z2 % p
    S2 = Y2 * Z1 % p * Z1Z1 % p
    H = (U2 - U1) % p
    R = (S2 - S1) % p
    if H == 0:
        if R == 0:
            return jac_double(P1)
        return None
    HH = H * H % p
    HHH = H * HH % p
    V = U1 * HH % p
    X3 = (R * R - HHH - 2 * V) % p
    Y3 = (R * (V - X3) - S1 * HHH) % p
    Z3 = Z1 * Z2 % p * H % p
    return (X3, Y3, Z3)


def jac_to_affine(pt):
    if pt is None:
        return None
    X, Y, Z = pt
    if Z % P_MOD == 0:
        return None
    zi = inv(Z)
    zi2 = zi * zi % P_MOD
    return (X * zi2 % P_MOD, Y * zi2 % P_MOD * zi % P_MOD)


def affine_double(pt):
    if pt is None:
        return None
    x, y = pt
    if y % P_MOD == 0:
        return None
    p = P_MOD
    lam = (3 * x * x + A_COEF) * inv(2 * y) % p
    x3 = (lam * lam - 2 * x) % p
    y3 = (lam * (x - x3) - y) % p
    return (x3, y3)


def affine_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    p = P_MOD
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        return affine_double(P1)
    lam = (y2 - y1) * inv(x2 - x1) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def affine_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P_MOD)


def ec_mul(k, pt):
    """Double-and-add scalar multiplication, returning a Jacobian point."""
    k %= N_ORDER
    if k == 0 or pt is None:
        return None
    # Convert affine input to Jacobian (X:Y:1).
    acc = None
    base = (pt[0], pt[1], 1)
    while k:
        if k & 1:
            acc = jac_add(acc, base)
        base = jac_double(base)
        k >>= 1
    return acc


def derive_scalar(tag, limit=N_ORDER):
    h = hashlib.sha256(("T-8171:" + tag).encode("ascii")).digest()
    return int.from_bytes(h, "big") % (limit - 1) + 1


def zaddc(X1, Y1, X2, Y2, Z):
    """Meloni Co-Z conjugate addition; returns P+Q and P-Q with shared Z3."""
    p = P_MOD
    u = (X2 - X1) % p
    u2 = u * u % p
    u3 = u2 * u % p
    W1 = X1 * u2 % p
    W2 = X2 * u2 % p
    A1 = Y1 * u3 % p
    A2 = Y2 * u3 % p
    Z3 = Z * u % p
    X3p = ((Y2 - Y1) * (Y2 - Y1) - W1 - W2) % p
    Y3p = ((Y2 - Y1) * (W1 - X3p) - A1) % p
    X3m = ((Y1 + Y2) * (Y1 + Y2) - W1 - W2) % p
    Y3m = (-(Y1 + Y2) * (W1 - X3m) - A1) % p
    return {
        "u": u, "W1": W1, "W2": W2, "A1": A1, "A2": A2, "Z3": Z3,
        "X3p": X3p, "Y3p": Y3p, "X3m": X3m, "Y3m": Y3m,
    }


def jac_curve_ok(X, Y, Z):
    return (Y * Y - (X * X * X + B_COEF * pow(Z, 6, P_MOD))) % P_MOD == 0


def find_beta():
    p = P_MOD
    exp = (p - 1) // 3
    g = 2
    while True:
        beta = pow(g, exp, p)
        if beta != 1 and pow(beta, 3, p) == 1:
            return beta
        g += 1


def main():
    p = P_MOD
    beta = find_beta()
    assert beta != 1 and pow(beta, 3, p) == 1
    assert (beta * beta + beta + 1) % p == 0

    # Subgroup and generator sanity checks (unreduced scalar multiples).
    G = (GX, GY)
    assert on_curve_affine(G)
    assert jac_to_affine(ec_mul(N_ORDER, G)) is None
    assert jac_to_affine(ec_mul(N_ORDER - 1, G)) == affine_neg(G)

    pairs_tested = 50
    sum_checks = 0
    gap_checks = 0
    phi_checks = 0
    proj_checks = 0

    for i in range(pairs_tested):
        k1 = derive_scalar(f"pair:{i}:k1")
        k2 = derive_scalar(f"pair:{i}:k2")
        # Ensure distinct, non-opposite affine points (x1 != x2).
        while True:
            PA = jac_to_affine(ec_mul(k1, G))
            QB = jac_to_affine(ec_mul(k2, G))
            if PA is not None and QB is not None and PA[0] != QB[0]:
                break
            k2 = (k2 + 1) % (N_ORDER - 1) + 1

        Z = derive_scalar(f"pair:{i}:Z")
        z2 = Z * Z % p
        z3 = z2 * Z % p
        X1 = PA[0] * z2 % p
        Y1 = PA[1] * z3 % p
        X2 = QB[0] * z2 % p
        Y2 = QB[1] * z3 % p
        assert jac_curve_ok(X1, Y1, Z) and jac_curve_ok(X2, Y2, Z)

        out = zaddc(X1, Y1, X2, Y2, Z)
        Z3 = out["Z3"]
        assert Z3 != 0
        assert Z3 == Z * (X2 - X1) % p

        # Both outputs use the same Z3 and lie on the curve.
        assert jac_curve_ok(out["X3p"], out["Y3p"], Z3)
        assert jac_curve_ok(out["X3m"], out["Y3m"], Z3)
        Pplus = jac_to_affine((out["X3p"], out["Y3p"], Z3))
        Pminus = jac_to_affine((out["X3m"], out["Y3m"], Z3))

        # Outputs match affine P+Q and P-Q.
        if Pplus == affine_add(PA, QB) and Pminus == affine_add(PA, affine_neg(QB)):
            sum_checks += 1
        else:
            raise AssertionError(f"sum mismatch at pair {i}")

        # Exact conjugate coordinate gap X3^- - X3^+ = 4 Y1 Y2 (mod p).
        if (out["X3m"] - out["X3p"]) % p == (4 * Y1 * Y2) % p:
            gap_checks += 1
        else:
            raise AssertionError(f"gap mismatch at pair {i}")

        # Apply CM phi to the co-Z inputs: (X,Y,Z) -> (beta*X,Y,Z).
        X1b = beta * X1 % p
        X2b = beta * X2 % p
        assert jac_curve_ok(X1b, Y1, Z) and jac_curve_ok(X2b, Y2, Z)
        out_phi = zaddc(X1b, Y1, X2b, Y2, Z)

        # Exact invariance of W1, W2, A1 and all output coordinates.
        inv_ok = (
            out_phi["W1"] == out["W1"]
            and out_phi["W2"] == out["W2"]
            and out_phi["A1"] == out["A1"]
            and out_phi["A2"] == out["A2"]
            and out_phi["X3p"] == out["X3p"]
            and out_phi["Y3p"] == out["Y3p"]
            and out_phi["X3m"] == out["X3m"]
            and out_phi["Y3m"] == out["Y3m"]
            and out_phi["Z3"] == beta * out["Z3"] % p
        )
        if inv_ok:
            phi_checks += 1
        else:
            raise AssertionError(f"phi invariance mismatch at pair {i}")

        # Projective equivalence:
        # ZADDC(phi(P),phi(Q)) = (X3:Y3:beta*Z3) ~ phi(ZADDC(P,Q)) = (beta*X3:Y3:Z3).
        Zphi = out_phi["Z3"]
        proj_ok = True
        for xk, yk in (("X3p", "Y3p"), ("X3m", "Y3m")):
            Xout = out[xk]
            Yout = out[yk]
            Xphi = out_phi[xk]
            Yphi = out_phi[yk]
            # Projective Jacobian equivalence: X1*Z2^2 = X2*Z1^2, Y1*Z2^3 = Y2*Z1^3.
            proj_ok &= (Xphi * (Z3 * Z3 % p)) % p == ((beta * Xout % p) * (Zphi * Zphi % p)) % p
            proj_ok &= (Yphi * pow(Z3, 3, p)) % p == (Yout * pow(Zphi, 3, p)) % p
        # Also check affine phi-commutativity directly.
        A_p = jac_to_affine((out_phi["X3p"], out_phi["Y3p"], Zphi))
        B_p = (beta * Pplus[0] % p, Pplus[1])
        A_m = jac_to_affine((out_phi["X3m"], out_phi["Y3m"], Zphi))
        B_m = (beta * Pminus[0] % p, Pminus[1])
        proj_ok &= (A_p == B_p and A_m == B_m)
        if proj_ok:
            proj_checks += 1
        else:
            raise AssertionError(f"projective phi commutativity mismatch at pair {i}")

    result = {
        "ok": True,
        "pairs": pairs_tested,
        "sum_pm_checks": sum_checks,
        "gap_checks": gap_checks,
        "phi_invariance_checks": phi_checks,
        "projective_phi_commutativity_checks": proj_checks,
        "beta_cube_root": beta,
        "beta_nontrivial": beta != 1,
        "beta_cubed_is_one": pow(beta, 3, p) == 1,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
