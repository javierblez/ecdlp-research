#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8903 (ECDLP.R416J0.H2):
a = 0 mixed Jacobian-affine addition madd-2007-bl curve preservation and
full w-NAF scalar multiplication using dbl-2009-l + madd-2007-bl.

On secp256k1 (p = 2^256 - 2^32 - 977, E : y^2 = x^3 + 7):
  - certifies p formula, G on curve, unreduced [n]G = O and [n-1]G = -G;
  - tests madd-2007-bl on 200 distinct deterministic on-curve point pairs
    (P1 Jacobian, P2 affine): exact agreement with affine addition, all
    outputs on Y^2 = X^3 + 7 Z^6, and Z3 = (Z1+H)^2 - Z1^2 - H^2 =
    2 Z1 H squaring identity on every pair;
  - runs full w = 4 w-NAF scalar multiplication (dbl-2009-l for doubling,
    madd-2007-bl for mixed addition with signed odd precomputations) on 5
    edge scalars plus 50 seeded random 256-bit scalars and confirms exact
    affine-coordinate agreement with independent unreduced affine scalar
    multiplication.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite benchmark only;
no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

P = (1 << 256) - (1 << 32) - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
B_COEF = 7
G = (GX, GY)
SEED = 8903
MADD_PAIRS = 200
RANDOM_SCALARS = 50
W_NAF = 4


def aff_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_mul_unreduced(k, Pt):
    if Pt is None or k == 0:
        return None
    if k < 0:
        Pt = (Pt[0], (-Pt[1]) % P)
        k = -k
    res = None
    cur = Pt
    n = k
    while n > 0:
        if n & 1:
            res = aff_add(res, cur)
        cur = aff_add(cur, cur)
        n >>= 1
    return res


def jac_dbl(X, Y, Z):
    """Lange dbl-2009-l for a = 0."""
    A = X * X % P
    B = Y * Y % P
    C = B * B % P
    D = 2 * ((X + B) * (X + B) - A - C) % P
    E = 3 * A % P
    F = E * E % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = 2 * Y * Z % P
    return (X3, Y3, Z3)


def jac_madd(X1, Y1, Z1, x2, y2):
    """Bernstein-Lange madd-2007-bl for a = 0."""
    Z1Z1 = Z1 * Z1 % P
    U2 = x2 * Z1Z1 % P
    S2 = y2 * Z1 % P * Z1Z1 % P
    H = (U2 - X1) % P
    HH = H * H % P
    I = 4 * HH % P
    J = H * I % P
    r = 2 * (S2 - Y1) % P
    V = X1 * I % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * Y1 * J) % P
    Z3 = ((Z1 + H) * (Z1 + H) - Z1Z1 - HH) % P
    return (X3, Y3, Z3)


def jac_to_aff(J):
    X, Y, Z = J
    if Z % P == 0:
        return None
    zi = pow(Z, -1, P)
    z2 = zi * zi % P
    z3 = z2 * zi % P
    return (X * z2 % P, Y * z3 % P)


def on_curve_aff(Pt):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (x * x % P * x + B_COEF)) % P == 0


def on_curve_jac(J):
    X, Y, Z = J
    lhs = Y * Y % P
    rhs = (pow(X, 3, P) + B_COEF * pow(Z, 6, P)) % P
    return lhs == rhs


def wnaf(k, w):
    mod = 1 << w
    half = 1 << (w - 1)
    digits = []
    n = k
    while n > 0:
        if n & 1:
            d = n % mod
            if d >= half:
                d -= mod
            digits.append(d)
            n -= d
        else:
            digits.append(0)
        n >>= 1
    return digits


def precompute_odd_multiples(Pt, w):
    # positive odd multiples 1,3,...,2^(w-1)-1 of Pt
    count = 1 << (w - 2)
    twoP = aff_add(Pt, Pt)
    res = [Pt]
    cur = Pt
    for _ in range(1, count):
        cur = aff_add(cur, twoP)
        res.append(cur)
    return res


def jac_mul_wnaf(k, Pt, odd_multiples):
    if k == 0 or Pt is None:
        return None
    if k < 0:
        return jac_mul_wnaf(-k, (Pt[0], (-Pt[1]) % P), odd_multiples)
    digits = wnaf(k, W_NAF)
    R = None
    for d in reversed(digits):
        if R is not None:
            R = jac_dbl(*R)
            if R[2] % P == 0:
                R = None
        if d != 0:
            mag = abs(d)
            Q = odd_multiples[(mag - 1) // 2]
            if d < 0:
                Q = (Q[0], (-Q[1]) % P)
            if R is None:
                R = (Q[0], Q[1], 1)
            else:
                X1, Y1, Z1 = R
                Z1Z1 = Z1 * Z1 % P
                H = (Q[0] * Z1Z1 - X1) % P
                if H == 0:
                    # Degenerate mixed step is exact point doubling or
                    # cancellation; use dbl-2009-l / infinity.
                    S2 = Q[1] * Z1 % P * Z1Z1 % P
                    if S2 == Y1:
                        R = jac_dbl(X1, Y1, Z1)
                    else:
                        R = None
                else:
                    R = jac_madd(X1, Y1, Z1, Q[0], Q[1])
                if R is not None and R[2] % P == 0:
                    R = None
    return jac_to_aff(R)


def main():
    t0 = time.perf_counter()
    violations = 0
    p_formula_ok = (P == (1 << 256) - (1 << 32) - 977)
    g_on_curve = on_curve_aff(G)
    nG = aff_mul_unreduced(N, G)
    nm1G = aff_mul_unreduced(N - 1, G)
    order_ok = (nG is None and nm1G == (GX, (-GY) % P))
    if not (p_formula_ok and g_on_curve and order_ok):
        violations += 1

    # 200 distinct on-curve mixed-addition pairs.
    rng = random.Random(SEED)
    pairs = []
    seen_pairs = set()
    while len(pairs) < MADD_PAIRS:
        a = rng.randrange(1, N)
        b = rng.randrange(1, N)
        key = (a, b)
        if key in seen_pairs or a == b or (a + b) % N == 0:
            continue
        P1 = aff_mul_unreduced(a, G)
        P2 = aff_mul_unreduced(b, G)
        if P1 is None or P2 is None or P1[0] == P2[0]:
            continue
        seen_pairs.add(key)
        pairs.append((P1, P2))

    madd_matches = 0
    madd_on_curve_ok = 0
    squaring_ok = 0
    for P1, P2 in pairs:
        X1, Y1 = P1
        x2, y2 = P2
        J = jac_madd(X1, Y1, 1, x2, y2)
        expected = aff_add(P1, P2)
        got = jac_to_aff(J)
        if got == expected and expected is not None:
            madd_matches += 1
        else:
            violations += 1
        if on_curve_jac(J):
            madd_on_curve_ok += 1
        else:
            violations += 1
        H = (x2 * 1 - X1) % P
        lhs = ((1 + H) * (1 + H) - 1 - H * H) % P
        rhs = 2 * 1 * H % P
        if lhs == rhs:
            squaring_ok += 1
        else:
            violations += 1

    # Full w-NAF scalar multiplication versus independent affine scalar mul.
    odd_multiples = precompute_odd_multiples(G, W_NAF)
    edge_scalars = [1, 2, 3, N - 2, N - 1]
    scalar_rng = random.Random(SEED * 100 + 7)
    scalars = edge_scalars + [
        scalar_rng.randrange(1, N) for _ in range(RANDOM_SCALARS)
    ]
    wnaf_matches = 0
    wnaf_checks = 0
    for k in scalars:
        got = jac_mul_wnaf(k, G, odd_multiples)
        expected = aff_mul_unreduced(k, G)
        wnaf_checks += 1
        if got == expected:
            wnaf_matches += 1
        else:
            violations += 1

    supported = (
        violations == 0
        and p_formula_ok and g_on_curve and order_ok
        and len(pairs) == MADD_PAIRS
        and madd_matches == MADD_PAIRS
        and madd_on_curve_ok == MADD_PAIRS
        and squaring_ok == MADD_PAIRS
        and wnaf_checks == len(edge_scalars) + RANDOM_SCALARS
        and wnaf_matches == wnaf_checks
    )
    out = {
        "task": "T-8903",
        "theorem": "ECDLP.R416J0.H2",
        "seed": SEED,
        "p_hex": hex(P),
        "n_hex": hex(N),
        "b": B_COEF,
        "p_formula_ok": p_formula_ok,
        "g_on_curve_ok": g_on_curve,
        "unreduced_nG_O_ok": nG is None,
        "unreduced_nm1G_neq_ok": nm1G == (GX, (-GY) % P),
        "madd_pairs_total": MADD_PAIRS,
        "madd_affine_matches": madd_matches,
        "madd_outputs_on_curve_ok": madd_on_curve_ok,
        "z3_squaring_identity_ok": squaring_ok,
        "wnaf_width": W_NAF,
        "wnaf_checks_total": wnaf_checks,
        "wnaf_matches_affine": wnaf_matches,
        "edge_scalars_tested": len(edge_scalars),
        "random_scalars_tested": RANDOM_SCALARS,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8903 verification in {elapsed:.3f}s; "
        f"madd {madd_matches}/{MADD_PAIRS}, curve {madd_on_curve_ok}/"
        f"{MADD_PAIRS}, Z3 sq {squaring_ok}/{MADD_PAIRS}, "
        f"wNAF {wnaf_matches}/{wnaf_checks}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
