#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8965 (ECDLP.R384.H2):
RCB Algorithm 3 a = -3 specialization / Algorithm 6 NIST doubling.

Confirms exact agreement of RCB Algorithm 6 with affine doubling on 100
seeded random multiples of the NIST P-256 base point G, and checks the
projective curve equation Y^2 Z = X^3 - 3 X Z^2 + b Z^3.
Also checks Algorithm 3 specialized at a = -3 equals Algorithm 6 on each
sampled point.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

P = (1 << 256) - (1 << 224) + (1 << 192) + (1 << 96) - 1
A = (P - 3) % P
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (GX, GY)
SEED = 8965
TRIALS = 100


def is_on_curve_aff(Pt, p, a, b):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def aff_add(P1, P2, p, a):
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


def aff_mul(k, Pt, p, a):
    """Unreduced binary double-and-add scalar multiplication."""
    if Pt is None or k == 0:
        return None
    if k < 0:
        Pt = (Pt[0], (-Pt[1]) % p)
        k = -k
    res = None
    cur = Pt
    n = k
    while n > 0:
        if n & 1:
            res = aff_add(res, cur, p, a)
        cur = aff_add(cur, cur, p, a)
        n >>= 1
    return res


def rcb_alg3(a, b, X, Y, Z, p):
    X %= p
    Y %= p
    Z %= p
    b3 = (3 * b) % p
    t0 = X * X % p
    t1 = Y * Y % p
    t2 = Z * Z % p
    t3 = (2 * X * Y) % p
    Z3a = (2 * X * Z) % p
    X3a = (a * Z3a) % p
    Y3a = (b3 * t2 + X3a) % p
    X3b = (t1 - Y3a) % p
    Y3b = (t1 + Y3a) % p
    Y3c = (X3b * Y3b) % p
    X3c = (t3 * X3b) % p
    Z3b = (b3 * Z3a) % p
    t2a = (a * t2) % p
    t3a = (a * (t0 - t2a) + Z3b) % p
    Y3 = (Y3c + (3 * t0 + t2a) * t3a) % p
    t0a = (2 * Y * Z) % p
    X3 = (X3c - t0a * t3a) % p
    Z3 = (4 * t0a * t1) % p
    return (X3, Y3, Z3)


def rcb_alg6(b, X, Y, Z, p):
    X %= p
    Y %= p
    Z %= p
    t0 = X * X % p
    t1 = Y * Y % p
    t2 = Z * Z % p
    t3 = (2 * X * Y) % p
    t4 = (2 * X * Z) % p
    t5 = (2 * Y * Z) % p
    U = (3 * (b * t2 - t4)) % p
    V = (3 * (b * t4 - t0 - 3 * t2)) % p
    W = (3 * (X - Z) * (X + Z)) % p
    X3 = (t3 * (t1 - U) - t5 * V) % p
    Y3 = (W * V + (t1 + U) * (t1 - U)) % p
    Z3 = (4 * t5 * t1) % p
    return (X3, Y3, Z3)


def proj_on_curve(X, Y, Z, p, a, b):
    return (Y * Y * Z - (pow(X, 3, p) + a * X * Z * Z + b * pow(Z, 3, p))) % p == 0


def proj_to_aff(X, Y, Z, p):
    if Z % p == 0:
        return None
    zi = pow(Z, -1, p)
    return (X * zi % p, Y * zi % p)


def main():
    t0 = time.perf_counter()
    violations = 0
    p_formula_ok = (P == (1 << 256) - (1 << 224) + (1 << 192) + (1 << 96) - 1)
    g_on_curve = is_on_curve_aff(G, P, A, B)
    nG = aff_mul(N, G, P, A)
    nm1G = aff_mul(N - 1, G, P, A)
    order_ok = (nG is None and nm1G == (GX, (-GY) % P))
    if not (p_formula_ok and g_on_curve and order_ok):
        violations += 1

    rng = random.Random(SEED)
    used_k = set()
    k_values = []
    while len(k_values) < TRIALS:
        k = rng.randrange(1, N)
        if k in used_k:
            continue
        used_k.add(k)
        k_values.append(k)

    affine_matches = 0
    proj_curve_ok = 0
    alg3_alg6_ok = 0
    for k in k_values:
        Pt = aff_mul(k, G, P, A)
        if Pt is None or not is_on_curve_aff(Pt, P, A, B):
            violations += 1
            continue
        x, y = Pt
        expected = aff_add(Pt, Pt, P, A)
        if expected is None:
            violations += 1
            continue
        exp_x, exp_y = expected
        P3 = rcb_alg6(B, x, y, 1, P)
        proj_curve_ok += 1 if proj_on_curve(P3[0], P3[1], P3[2], P, A, B) else 0
        if not proj_on_curve(P3[0], P3[1], P3[2], P, A, B):
            violations += 1
        got = proj_to_aff(P3[0], P3[1], P3[2], P)
        if got == (exp_x, exp_y):
            affine_matches += 1
        else:
            violations += 1
        P3_alg3 = rcb_alg3(A, B, x, y, 1, P)
        if P3_alg3 == P3:
            alg3_alg6_ok += 1
        else:
            violations += 1

    supported = (
        violations == 0
        and p_formula_ok and g_on_curve and order_ok
        and affine_matches == TRIALS
        and proj_curve_ok == TRIALS
        and alg3_alg6_ok == TRIALS
    )
    out = {
        "task": "T-8965",
        "theorem": "ECDLP.R384.H2",
        "seed": SEED,
        "p_hex": hex(P),
        "n_hex": hex(N),
        "a_hex": hex(A),
        "b_hex": hex(B),
        "gx_hex": hex(GX),
        "gy_hex": hex(GY),
        "p_formula_ok": p_formula_ok,
        "g_on_curve_ok": g_on_curve,
        "unreduced_nG_O_ok": nG is None,
        "unreduced_nm1G_neq_ok": nm1G == (GX, (-GY) % P),
        "trials": TRIALS,
        "rcb_alg6_proj_curve_ok": proj_curve_ok,
        "rcb_alg6_affine_double_matches": affine_matches,
        "alg3_minus3_equals_alg6_matches": alg3_alg6_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        "| curve | p bits | trials | projective curve | affine double | alg3(-3)=alg6 | verdict |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|---:|---|", file=sys.stderr)
    print(
        f"| NIST P-256 | {P.bit_length()} | {TRIALS} | {proj_curve_ok}/{TRIALS} | "
        f"{affine_matches}/{TRIALS} | {alg3_alg6_ok}/{TRIALS} | "
        f"{'PASS' if supported else 'FAIL'} |",
        file=sys.stderr,
    )
    print(
        f"Completed T-8965 verification in {elapsed:.3f}s; "
        f"trials={TRIALS}, affine={affine_matches}, alg3_eq_alg6={alg3_alg6_ok}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if supported else 1


if __name__ == "__main__":
    raise SystemExit(main())
