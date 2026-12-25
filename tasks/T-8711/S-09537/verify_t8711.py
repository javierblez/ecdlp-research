#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8711 (R380.1 / ECDLP.R380.H1).

Verifies the cleared-denominator chord-line cubic intersection factorization:
    dx^2 * (t^3 + a*t + b) - (y1*dx + dy*(t - x1))^2
        = (t - x1) * (t - x2) * (dx^2 * t - X3)
where dx = x2 - x1, dy = y2 - y1, X3 = dy^2 - (x1 + x2)*dx^2, plus field-level
factorization, cleared-denominator third-point curve preservation Y3^2 =
X3^3 + a*X3*dx^4 + b*dx^6, and affine chord-addition agreement across:
  - E_{1, 5}(F_{1009}) and E_{0, 11}(F_{1009}) (r = 967 prime)
  - E_{2, 7}(F_{2029}) and E_{0, 10}(F_{2029}) (r = 1951 prime)
  - exact secp256k1 E_{0, 7}(F_p) (unreduced [n]G = O, [n-1]G = -G)

Tests 250 deterministic random pairs per curve x 5 t-values (including x1, x2,
x3, and 2 random t in F_p -> 1,250 evaluations per curve, 6,250 total).
Emits flat, deterministic, timing-free ECDLP_RESULT_JSON.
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
PAIRS_PER_CURVE = 250
SEED = 8711


def on_curve(pt, a, b, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def aff_neg(pt, p):
    return None if pt is None else (pt[0], (-pt[1]) % p)


def aff_add(P1, P2, a, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def jac_dbl(X, Y, Z, a, p):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    XX = X * X % p
    YY = Y * Y % p
    YYYY = YY * YY % p
    ZZ = Z * Z % p
    S = 2 * ((X + YY) * (X + YY) - XX - YYYY) % p
    M = (3 * XX + a * (ZZ * ZZ % p)) % p
    T = (M * M - 2 * S) % p
    X3 = T
    Y3 = (M * (S - T) - 8 * YYYY) % p
    Z3 = (2 * Y * Z) % p
    return (X3, Y3, Z3)


def jac_madd(X, Y, Z, x2, y2, a, p):
    if Z == 0:
        return (x2, y2, 1)
    Z2 = Z * Z % p
    U2 = x2 * Z2 % p
    S2 = y2 * Z % p * Z2 % p
    H = (U2 - X) % p
    r = 2 * (S2 - Y) % p
    if H == 0:
        if r == 0:
            return jac_dbl(X, Y, Z, a, p)
        return (0, 1, 0)
    HH = H * H % p
    I = 4 * HH % p
    J = H * I % p
    V = X * I % p
    X3 = (r * r - J - 2 * V) % p
    Y3 = (r * (V - X3) - 2 * Y * J) % p
    Z3 = ((Z + H) * (Z + H) - Z2 - HH) % p
    return (X3, Y3, Z3)


def jac_to_aff(Q, p):
    X, Y, Z = Q
    if Z == 0:
        return None
    inv = pow(Z, -1, p)
    inv2 = inv * inv % p
    inv3 = inv2 * inv % p
    return (X * inv2 % p, Y * inv3 % p)


def unreduced_scalar_mul(k, pt, a, p):
    if k == 0 or pt is None:
        return None
    X, Y, Z = pt[0], pt[1], 1
    for bit in bin(k)[3:]:
        X, Y, Z = jac_dbl(X, Y, Z, a, p)
        if bit == "1":
            X, Y, Z = jac_madd(X, Y, Z, pt[0], pt[1], a, p)
    return jac_to_aff((X, Y, Z), p)


def enumerate_small(p, a, b):
    sq_root = {}
    for y in range(1, (p + 1) // 2):
        sq_root[(y * y) % p] = y
    pts = []
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif rhs in sq_root:
            y = sq_root[rhs]
            pts.append((x, y))
            pts.append((x, p - y))
    return pts


def verify_curve(name, p, a, b, pool, seed):
    violations = 0
    rng = random.Random(seed)
    cleared_eval_ok = 0
    field_eval_ok = 0
    cleared_curve_ok = 0
    aff_match_ok = 0
    pairs_done = 0

    while pairs_done < PAIRS_PER_CURVE:
        P1 = pool[rng.randrange(len(pool))]
        P2 = pool[rng.randrange(len(pool))]
        if P1[0] == P2[0]:
            continue
        pairs_done += 1
        x1, y1 = P1
        x2, y2 = P2
        dx = (x2 - x1) % p
        dy = (y2 - y1) % p
        dx2 = (dx * dx) % p
        dx3 = (dx2 * dx) % p
        dx4 = (dx2 * dx2) % p
        dx6 = (dx4 * dx2) % p
        X3 = (dy * dy - (x1 + x2) * dx2) % p
        Y3 = (-(y1 * dx3 + dy * (X3 - x1 * dx2))) % p

        inv_dx = pow(dx, -1, p)
        m = (dy * inv_dx) % p
        x3_aff = (m * m - x1 - x2) % p
        y3_aff = (m * (x1 - x3_aff) - y1) % p

        # Check cleared-denominator third-point curve preservation
        if (Y3 * Y3 - (pow(X3, 3, p) + a * X3 % p * dx4 + b * dx6)) % p == 0:
            cleared_curve_ok += 1
        else:
            violations += 1

        # Check affine match against aff_add
        inv_dx2 = (inv_dx * inv_dx) % p
        inv_dx3 = (inv_dx2 * inv_dx) % p
        if (
            (X3 * inv_dx2 % p, Y3 * inv_dx3 % p) == (x3_aff, y3_aff)
            and aff_add(P1, P2, a, p) == (x3_aff, y3_aff)
        ):
            aff_match_ok += 1
        else:
            violations += 1

        # Evaluate factorization at 5 t-values: x1, x2, x3_aff, and 2 random t
        ts = [x1, x2, x3_aff, rng.randrange(p), rng.randrange(p)]
        for t in ts:
            ft = (pow(t, 3, p) + a * t + b) % p
            lin = (y1 * dx + dy * (t - x1)) % p
            lhs = (dx2 * ft - lin * lin) % p
            rhs = ((t - x1) * (t - x2) % p) * ((dx2 * t - X3) % p) % p
            if lhs == rhs:
                cleared_eval_ok += 1
            else:
                violations += 1

            lin_f = (y1 + m * (t - x1)) % p
            lhs_f = (ft - lin_f * lin_f) % p
            rhs_f = ((t - x1) * (t - x2) % p) * ((t - x3_aff) % p) % p
            if lhs_f == rhs_f:
                field_eval_ok += 1
            else:
                violations += 1

    return {
        f"{name}_pairs": pairs_done,
        f"{name}_cleared_eval_ok": cleared_eval_ok,
        f"{name}_field_eval_ok": field_eval_ok,
        f"{name}_cleared_curve_ok": cleared_curve_ok,
        f"{name}_aff_match_ok": aff_match_ok,
    }, violations


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8711",
        "theorem": "ECDLP.R380.H1",
        "pairs_per_curve": PAIRS_PER_CURVE,
        "t_evals_per_pair": 5,
        "seed": SEED,
    }

    small_specs = [
        ("p1009_gen", 1009, 1, 5, 871101),
        ("p1009_j0", 1009, 0, 11, 871102),
        ("p2029_gen", 2029, 2, 7, 871103),
        ("p2029_j0", 2029, 0, 10, 871104),
    ]
    for cname, p, a, b, seed in small_specs:
        pts = enumerate_small(p, a, b)
        res, v = verify_curve(cname, p, a, b, pts, seed)
        out.update(res)
        violations += v

    # Exact secp256k1
    secp_g_ok = (
        on_curve(SECP_G, 0, 7, SECP_P)
        and unreduced_scalar_mul(SECP_N, SECP_G, 0, SECP_P) is None
        and unreduced_scalar_mul(SECP_N - 1, SECP_G, 0, SECP_P) == aff_neg(SECP_G, SECP_P)
    )
    if not secp_g_ok:
        violations += 1

    rng_s = random.Random(871105)
    secp_pool = [SECP_G]
    for _ in range(59):
        k = rng_s.randrange(1, SECP_N)
        secp_pool.append(unreduced_scalar_mul(k, SECP_G, 0, SECP_P))
    res_s, v_s = verify_curve("secp256k1", SECP_P, 0, 7, secp_pool, 871106)
    out.update(res_s)
    violations += v_s

    total_pairs = 5 * PAIRS_PER_CURVE
    total_evals = 5 * total_pairs
    ok = (
        violations == 0
        and secp_g_ok
        and sum(out[f"{nm}_cleared_eval_ok"] for nm in ("p1009_gen", "p1009_j0", "p2029_gen", "p2029_j0", "secp256k1")) == total_evals
        and sum(out[f"{nm}_field_eval_ok"] for nm in ("p1009_gen", "p1009_j0", "p2029_gen", "p2029_j0", "secp256k1")) == total_evals
    )
    out.update({
        "secp256k1_g_order_unreduced": secp_g_ok,
        "total_curves": 5,
        "total_pairs_verified": total_pairs,
        "total_t_evals_verified": total_evals,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8711 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
