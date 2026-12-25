#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8771.

Verifies the Montgomery <-> Short-Weierstrass birational isomorphism
    phi(u, v) = ((u + A/3)/B, v/B)
    phi_inv(x, y) = (B*x - A/3, B*y)
between B*v^2 = u^3 + A*u^2 + u and y^2 = x^3 + a_W*x + b_W where
a_W = (3 - A^2)/(3*B^2), b_W = (2*A^3 - 9*A)/(27*B^3) across BOTH
Curve25519 (p = 2^255 - 19, A = 486662, B = 1, u = 9) and
Curve448   (p = 2^448 - 2^224 - 1, A = 156326, B = 1, u = 5).

For each curve:
  1. Certifies p, ell probable prime, G on Montgomery curve, phi(G) on SW curve,
     and unreduced [ell]G = O, [ell-1]G = -G on BOTH Montgomery and SW models.
  2. Verifies exact j-invariant preservation j_M == j_W (mod p).
  3. Across 100 deterministic random pairs (P, Q): verifies round-trip
     phi_inv(phi(P)) == P, phi(phi_inv(phi(P))) == phi(P), group homomorphism
     phi(P +_M Q) == phi(P) +_W phi(Q), doubling, and negation.
  4. Across 30 random full-order scalars k in [1, ell - 1]: verifies exact
     scalar-multiplication transport phi([k]_M G) == [k]_W phi(G).

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

C25519_P = (1 << 255) - 19
C25519_A = 486662
C25519_B = 1
C25519_U = 9
C25519_ELL = (1 << 252) + 27742317777372353535851937790883648493

C448_P = (1 << 448) - (1 << 224) - 1
C448_A = 156326
C448_B = 1
C448_U = 5
C448_ELL = (1 << 446) - 13818066809895115352007386748515426880336692474882178609894547503885

PAIR_TRIALS = 100
SCALAR_TRIALS = 30
SEED = 8771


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


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        if (r * r) % p == n:
            return r
        raise ValueError("No sqrt")
    if p % 8 == 5:
        r = pow(n, (p + 3) // 8, p)
        if (r * r) % p == n:
            return r
        r = (r * pow(2, (p - 1) // 4, p)) % p
        if (r * r) % p == n:
            return r
        raise ValueError("No sqrt")
    raise ValueError("Unsupported p mod 8")


# Montgomery affine arithmetic: B*v^2 = u^3 + A*u^2 + u (mod p)
def on_mont(pt, A, B, p):
    if pt is None:
        return True
    u, v = pt
    return (B * (v * v % p) - (pow(u, 3, p) + A * (u * u % p) + u)) % p == 0


def mont_neg(pt, p):
    return None if pt is None else (pt[0], (-pt[1]) % p)


def mont_add(P1, P2, A, B, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    u1, v1 = P1
    u2, v2 = P2
    if u1 == u2:
        if (v1 + v2) % p == 0:
            return None
        lam = ((3 * u1 * u1 + 2 * A * u1 + 1) % p) * pow((2 * B * v1) % p, -1, p) % p
    else:
        lam = ((v2 - v1) % p) * pow((u2 - u1) % p, -1, p) % p
    u3 = (B * lam * lam - A - u1 - u2) % p
    v3 = (lam * (u1 - u3) - v1) % p
    return (u3, v3)


def mont_mul_unreduced(k, pt, A, B, p):
    if k == 0 or pt is None:
        return None
    R = None
    Q = pt
    for bit in bin(k)[2:]:
        R = mont_add(R, R, A, B, p)
        if bit == "1":
            R = mont_add(R, Q, A, B, p)
    return R


# Short Weierstrass arithmetic: y^2 = x^3 + aW*x + bW (mod p)
def on_sw(pt, aW, bW, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (pow(x, 3, p) + aW * x + bW)) % p == 0


def sw_neg(pt, p):
    return None if pt is None else (pt[0], (-pt[1]) % p)


def sw_aff_add(P1, P2, aW, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + aW) % p) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def sw_jac_dbl(X, Y, Z, aW, p):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    XX = X * X % p
    YY = Y * Y % p
    YYYY = YY * YY % p
    ZZ = Z * Z % p
    S = 2 * ((X + YY) * (X + YY) - XX - YYYY) % p
    M = (3 * XX + aW * (ZZ * ZZ % p)) % p
    T = (M * M - 2 * S) % p
    X3 = T
    Y3 = (M * (S - T) - 8 * YYYY) % p
    Z3 = (2 * Y * Z) % p
    return (X3, Y3, Z3)


def sw_jac_madd(X, Y, Z, x2, y2, aW, p):
    if Z == 0:
        return (x2, y2, 1)
    Z2 = Z * Z % p
    U2 = x2 * Z2 % p
    S2 = y2 * Z % p * Z2 % p
    H = (U2 - X) % p
    r = 2 * (S2 - Y) % p
    if H == 0:
        if r == 0:
            return sw_jac_dbl(X, Y, Z, aW, p)
        return (0, 1, 0)
    HH = H * H % p
    I = 4 * HH % p
    J = H * I % p
    V = X * I % p
    X3 = (r * r - J - 2 * V) % p
    Y3 = (r * (V - X3) - 2 * Y * J) % p
    Z3 = ((Z + H) * (Z + H) - Z2 - HH) % p
    return (X3, Y3, Z3)


def sw_jac_to_aff(Q, p):
    X, Y, Z = Q
    if Z == 0:
        return None
    inv = pow(Z, -1, p)
    inv2 = inv * inv % p
    inv3 = inv2 * inv % p
    return (X * inv2 % p, Y * inv3 % p)


def sw_mul_unreduced(k, pt, aW, p):
    if k == 0 or pt is None:
        return None
    X, Y, Z = pt[0], pt[1], 1
    for bit in bin(k)[3:]:
        X, Y, Z = sw_jac_dbl(X, Y, Z, aW, p)
        if bit == "1":
            X, Y, Z = sw_jac_madd(X, Y, Z, pt[0], pt[1], aW, p)
    return sw_jac_to_aff((X, Y, Z), p)


def verify_curve(name, p, A, B, base_u, ell, seed):
    violations = 0
    p_prime = is_probable_prime(p)
    ell_prime = is_probable_prime(ell)

    inv3 = pow(3, -1, p)
    inv27 = pow(27, -1, p)
    invB = pow(B, -1, p)
    invB2 = (invB * invB) % p
    invB3 = (invB2 * invB) % p
    A_div_3 = (A * inv3) % p

    aW = ((3 - A * A) % p) * inv3 % p * invB2 % p
    bW = ((2 * pow(A, 3, p) - 9 * A) % p) * inv27 % p * invB3 % p

    def phi(pt):
        if pt is None:
            return None
        u, v = pt
        return (((u + A_div_3) * invB) % p, (v * invB) % p)

    def phi_inv(pt):
        if pt is None:
            return None
        x, y = pt
        return ((B * x - A_div_3) % p, (B * y) % p)

    # Exact j-invariant preservation
    j_mont = (256 * pow((A * A - 3) % p, 3, p) % p) * pow((A * A - 4) % p, -1, p) % p
    num_sw = (1728 * 4 * pow(aW, 3, p)) % p
    den_sw = (4 * pow(aW, 3, p) + 27 * pow(bW, 2, p)) % p
    j_sw = (num_sw * pow(den_sw, -1, p)) % p
    j_match = (den_sw != 0 and j_mont == j_sw)

    # Derive basepoint G = (base_u, v) on Montgomery curve
    rhs = (pow(base_u, 3, p) + A * base_u * base_u + base_u) % p
    v_base = mod_sqrt((rhs * invB) % p, p)
    G_M = (base_u, v_base)
    G_W = phi(G_M)

    g_on_mont = on_mont(G_M, A, B, p)
    g_on_sw = on_sw(G_W, aW, bW, p)
    mont_order_ok = (
        mont_mul_unreduced(ell, G_M, A, B, p) is None
        and mont_mul_unreduced(ell - 1, G_M, A, B, p) == mont_neg(G_M, p)
    )
    sw_order_ok = (
        sw_mul_unreduced(ell, G_W, aW, p) is None
        and sw_mul_unreduced(ell - 1, G_W, aW, p) == sw_neg(G_W, p)
    )
    if not (p_prime and ell_prime and j_match and g_on_mont and g_on_sw and mont_order_ok and sw_order_ok):
        violations += 1

    # Generate 30 random scalars and check phi([k]_M G) == [k]_W phi(G)
    rng = random.Random(seed)
    scalar_transport_ok = 0
    pool_M = []
    for _ in range(SCALAR_TRIALS):
        k = rng.randrange(1, ell)
        P_M = mont_mul_unreduced(k, G_M, A, B, p)
        P_W = sw_mul_unreduced(k, G_W, aW, p)
        if (
            P_M is not None
            and on_mont(P_M, A, B, p)
            and on_sw(P_W, aW, bW, p)
            and phi(P_M) == P_W
            and phi_inv(P_W) == P_M
        ):
            scalar_transport_ok += 1
            pool_M.append(P_M)
        else:
            violations += 1

    # 100 random pairs from pool: round-trip, group homomorphism, doubling, negation
    roundtrip_ok = 0
    hom_add_ok = 0
    hom_dbl_ok = 0
    hom_neg_ok = 0
    for _ in range(PAIR_TRIALS):
        P = pool_M[rng.randrange(len(pool_M))]
        Q = pool_M[rng.randrange(len(pool_M))]
        pP = phi(P)
        pQ = phi(Q)
        if on_sw(pP, aW, bW, p) and phi_inv(pP) == P and phi(phi_inv(pP)) == pP:
            roundtrip_ok += 1
        else:
            violations += 1

        if phi(mont_add(P, Q, A, B, p)) == sw_aff_add(pP, pQ, aW, p):
            hom_add_ok += 1
        else:
            violations += 1

        if phi(mont_add(P, P, A, B, p)) == sw_aff_add(pP, pP, aW, p):
            hom_dbl_ok += 1
        else:
            violations += 1

        if phi(mont_neg(P, p)) == sw_neg(pP, p):
            hom_neg_ok += 1
        else:
            violations += 1

    return {
        f"{name}_p_probable_prime_ok": p_prime,
        f"{name}_ell_probable_prime_ok": ell_prime,
        f"{name}_g_on_mont_ok": g_on_mont,
        f"{name}_g_on_sw_ok": g_on_sw,
        f"{name}_mont_ellG_unreduced_ok": mont_order_ok,
        f"{name}_sw_ellG_unreduced_ok": sw_order_ok,
        f"{name}_j_match_ok": j_match,
        f"{name}_j_hex": hex(j_mont),
        f"{name}_roundtrip_ok": roundtrip_ok,
        f"{name}_hom_add_ok": hom_add_ok,
        f"{name}_hom_dbl_ok": hom_dbl_ok,
        f"{name}_hom_neg_ok": hom_neg_ok,
        f"{name}_scalar_transport_ok": scalar_transport_ok,
    }, violations


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8771",
        "seed": SEED,
        "pair_trials_per_curve": PAIR_TRIALS,
        "scalar_trials_per_curve": SCALAR_TRIALS,
    }

    r1, v1 = verify_curve("c25519", C25519_P, C25519_A, C25519_B, C25519_U, C25519_ELL, SEED * 10 + 1)
    r2, v2 = verify_curve("c448", C448_P, C448_A, C448_B, C448_U, C448_ELL, SEED * 10 + 2)
    out.update(r1)
    out.update(r2)
    violations += v1 + v2

    ok = (
        violations == 0
        and out["c25519_j_match_ok"]
        and out["c448_j_match_ok"]
        and out["c25519_hom_add_ok"] == PAIR_TRIALS
        and out["c448_hom_add_ok"] == PAIR_TRIALS
        and out["c25519_scalar_transport_ok"] == SCALAR_TRIALS
        and out["c448_scalar_transport_ok"] == SCALAR_TRIALS
        and out["c25519_roundtrip_ok"] == PAIR_TRIALS
        and out["c448_roundtrip_ok"] == PAIR_TRIALS
    )
    out.update({
        "total_hom_pairs_ok": out["c25519_hom_add_ok"] + out["c448_hom_add_ok"],
        "total_scalar_transport_ok": out["c25519_scalar_transport_ok"] + out["c448_scalar_transport_ok"],
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8771 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
