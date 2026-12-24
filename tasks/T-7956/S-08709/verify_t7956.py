#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7956:
NIST P-256 Jacobian a = -3 doubling, general addition, and mixed addition.

Verifies:
  1. Exact formula operation counts: doubling 3M+5S, general Jacobian
     addition 12M+4S, mixed Jacobian-affine addition 8M+3S.
  2. 500/500 random doublings, 500/500 general additions, 500/500 mixed
     additions agree with affine Weierstrass arithmetic.
  3. 30/30 full 256-bit scalar multiplications [k]G agree with affine
     double-and-add, and [r]G = O.
  4. Exact field-mul/inv counts and wall-clock speedup of Jacobian mixed-add
     double-and-add vs affine double-and-add.

All NIST P-256 parameters are inline (explicitly required by the task).
Emits flat scalar ECDLP_RESULT_JSON including wall-clock timing fields.
"""
import json
import random
import time

# --- Inline NIST P-256 parameters ---
P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = (P - 3) % P
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (GX, GY)


class FieldCtx:
    __slots__ = ("p", "muls", "sqs", "invs")

    def __init__(self, p):
        self.p = p
        self.muls = 0
        self.sqs = 0
        self.invs = 0

    def mul(self, x, y):
        self.muls += 1
        return (x * y) % self.p

    def sq(self, x):
        self.sqs += 1
        return (x * x) % self.p

    def inv(self, x):
        self.invs += 1
        return pow(x % self.p, -1, self.p)


# --- Affine Weierstrass arithmetic ---
def aff_add(ctx, P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    p = ctx.p
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        num = (3 * ctx.sq(x1) + A) % p
        lam = ctx.mul(num, ctx.inv((2 * y1) % p))
    else:
        lam = ctx.mul((y2 - y1) % p, ctx.inv((x2 - x1) % p))
    x3 = (ctx.sq(lam) - x1 - x2) % p
    y3 = (ctx.mul(lam, (x1 - x3) % p) - y1) % p
    return (x3, y3)


def aff_dbl(ctx, P1):
    if P1 is None:
        return None
    x1, y1 = P1
    p = ctx.p
    if y1 == 0:
        return None
    num = (3 * ctx.sq(x1) + A) % p
    lam = ctx.mul(num, ctx.inv((2 * y1) % p))
    x3 = (ctx.sq(lam) - 2 * x1) % p
    y3 = (ctx.mul(lam, (x1 - x3) % p) - y1) % p
    return (x3, y3)


def aff_scalar_mul(ctx, k, Pt):
    k %= R
    res = None
    cur = Pt
    while k > 0:
        if k & 1:
            res = aff_add(ctx, res, cur)
        cur = aff_dbl(ctx, cur)
        k >>= 1
    return res


# --- Jacobian arithmetic with exact formula counts ---
def jac_dbl(ctx, P1):
    if P1 is None:
        return None
    X1, Y1, Z1 = P1
    p = ctx.p
    if Y1 == 0 or Z1 == 0:
        return None
    delta = ctx.sq(Z1)
    gamma = ctx.sq(Y1)
    beta = ctx.mul(X1, gamma)
    alpha = (3 * ctx.mul((X1 - delta) % p, (X1 + delta) % p)) % p
    X3 = (ctx.sq(alpha) - 8 * beta) % p
    Z3 = (ctx.sq((Y1 + Z1) % p) - gamma - delta) % p
    Y3 = (ctx.mul(alpha, (4 * beta - X3) % p) - 8 * ctx.sq(gamma)) % p
    return (X3, Y3, Z3)


def jac_add(ctx, P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    p = ctx.p
    Z1Z1 = ctx.sq(Z1)
    Z2Z2 = ctx.sq(Z2)
    U1 = ctx.mul(X1, Z2Z2)
    U2 = ctx.mul(X2, Z1Z1)
    S1 = ctx.mul(Y1, ctx.mul(Z2, Z2Z2))
    S2 = ctx.mul(Y2, ctx.mul(Z1, Z1Z1))
    H = (U2 - U1) % p
    r = (S2 - S1) % p
    if H == 0:
        if r == 0:
            return jac_dbl(ctx, P1)
        return None
    H2 = ctx.sq(H)
    H3 = ctx.mul(H, H2)
    V = ctx.mul(U1, H2)
    X3 = (ctx.sq(r) - H3 - 2 * V) % p
    Y3 = (ctx.mul(r, (V - X3) % p) - ctx.mul(S1, H3)) % p
    Z3 = ctx.mul(ctx.mul(Z1, Z2), H)
    return (X3, Y3, Z3)


def jac_add_mixed(ctx, P1, Qaff):
    if P1 is None:
        return (Qaff[0], Qaff[1], 1)
    if Qaff is None:
        return P1
    X1, Y1, Z1 = P1
    x2, y2 = Qaff
    p = ctx.p
    Z1Z1 = ctx.sq(Z1)
    U2 = ctx.mul(x2, Z1Z1)
    S2 = ctx.mul(y2, ctx.mul(Z1, Z1Z1))
    H = (U2 - X1) % p
    r = (S2 - Y1) % p
    if H == 0:
        if r == 0:
            return jac_dbl(ctx, P1)
        return None
    H2 = ctx.sq(H)
    H3 = ctx.mul(H, H2)
    V = ctx.mul(X1, H2)
    X3 = (ctx.sq(r) - H3 - 2 * V) % p
    Y3 = (ctx.mul(r, (V - X3) % p) - ctx.mul(Y1, H3)) % p
    Z3 = ctx.mul(Z1, H)
    return (X3, Y3, Z3)


def jac_to_aff(ctx, P1):
    if P1 is None:
        return None
    X, Y, Z = P1
    p = ctx.p
    invZ = ctx.inv(Z)
    invZ2 = ctx.sq(invZ)
    invZ3 = ctx.mul(invZ2, invZ)
    return (ctx.mul(X, invZ2), ctx.mul(Y, invZ3))


def jac_scalar_mul(ctx, k, Pt):
    k %= R
    acc = None
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = jac_dbl(ctx, acc)
        if bit == "1":
            acc = jac_add_mixed(ctx, acc, Pt)
    return jac_to_aff(ctx, acc)


def random_curve_point(rng):
    while True:
        x = rng.randrange(1, P)
        rhs = (pow(x, 3, P) + A * x + B) % P
        y = pow(rhs, (P + 1) // 4, P)
        if (y * y) % P == rhs and rhs != 0:
            return (x, y)


def to_jac(Pt, z):
    x, y = Pt
    z2 = (z * z) % P
    z3 = (z2 * z) % P
    return ((x * z2) % P, (y * z3) % P, z)


def main():
    violations = 0
    # Curve sanity.
    if (GY * GY - (pow(GX, 3, P) + A * GX + B)) % P != 0:
        violations += 1
    if (A + 3) % P != 0:
        violations += 1
    if pow(B, 1, P) == 0:
        violations += 1
    # [r]G = O via Jacobian scalar multiplication.
    ctx_check = FieldCtx(P)
    if jac_scalar_mul(ctx_check, R, G) is not None:
        violations += 1

    # Exact formula count certification.
    rng = random.Random(79562026)
    count_cert = {"dbl_ok": False, "add_ok": False, "mixed_ok": False}
    # Doubling count.
    for _ in range(20):
        Pt = random_curve_point(rng)
        z = rng.randrange(2, P)
        J = to_jac(Pt, z)
        if J[1] % P == 0:
            continue
        c = FieldCtx(P)
        jac_dbl(c, J)
        if (c.muls, c.sqs, c.invs) == (3, 5, 0):
            count_cert["dbl_ok"] = True
            break
    # General addition and mixed addition counts (avoid degenerate H=0).
    for _ in range(40):
        P1 = random_curve_point(rng)
        P2 = random_curve_point(rng)
        if P1[0] == P2[0]:
            continue
        J1 = to_jac(P1, rng.randrange(2, P))
        J2 = to_jac(P2, rng.randrange(2, P))
        c = FieldCtx(P)
        jac_add(c, J1, J2)
        if (c.muls, c.sqs, c.invs) == (12, 4, 0):
            count_cert["add_ok"] = True
        c2 = FieldCtx(P)
        jac_add_mixed(c2, J1, P2)
        if (c2.muls, c2.sqs, c2.invs) == (8, 3, 0):
            count_cert["mixed_ok"] = True
        if count_cert["add_ok"] and count_cert["mixed_ok"]:
            break
    if not all(count_cert.values()):
        violations += 1

    # 500 random doublings.
    dbl_matches = 0
    for _ in range(500):
        Pt = random_curve_point(rng)
        J = to_jac(Pt, rng.randrange(2, P))
        c_aff = FieldCtx(P)
        c_jac = FieldCtx(P)
        ref = aff_dbl(c_aff, Pt)
        got = jac_to_aff(c_jac, jac_dbl(c_jac, J))
        if ref == got:
            dbl_matches += 1
        else:
            violations += 1

    # 500 random general additions.
    add_matches = 0
    for _ in range(500):
        P1 = random_curve_point(rng)
        P2 = random_curve_point(rng)
        J1 = to_jac(P1, rng.randrange(2, P))
        J2 = to_jac(P2, rng.randrange(2, P))
        c_aff = FieldCtx(P)
        c_jac = FieldCtx(P)
        ref = aff_add(c_aff, P1, P2)
        got = jac_to_aff(c_jac, jac_add(c_jac, J1, J2))
        if ref == got:
            add_matches += 1
        else:
            violations += 1

    # 500 random mixed additions.
    mixed_matches = 0
    for _ in range(500):
        P1 = random_curve_point(rng)
        P2 = random_curve_point(rng)
        J1 = to_jac(P1, rng.randrange(2, P))
        c_aff = FieldCtx(P)
        c_jac = FieldCtx(P)
        ref = aff_add(c_aff, P1, P2)
        got = jac_to_aff(c_jac, jac_add_mixed(c_jac, J1, P2))
        if ref == got:
            mixed_matches += 1
        else:
            violations += 1

    # 30 full 256-bit scalar multiplications with both methods.
    scalars = [rng.randrange(1, R) for _ in range(30)]
    affine_matches = 0
    jac_matches = 0
    affine_total_muls = affine_total_sqs = affine_total_invs = 0
    jac_total_muls = jac_total_sqs = jac_total_invs = 0
    # Reference affine results once.
    refs = []
    for k in scalars:
        c = FieldCtx(P)
        refs.append(aff_scalar_mul(c, k, G))
    # Timed affine scalar multiplication benchmark (30 scalar mults).
    t0 = time.perf_counter()
    c_aff_bench = FieldCtx(P)
    aff_results = [aff_scalar_mul(c_aff_bench, k, G) for k in scalars]
    aff_elapsed = time.perf_counter() - t0
    # Timed Jacobian mixed-add scalar multiplication benchmark.
    t0 = time.perf_counter()
    c_jac_bench = FieldCtx(P)
    jac_results = [jac_scalar_mul(c_jac_bench, k, G) for k in scalars]
    jac_elapsed = time.perf_counter() - t0

    for i in range(30):
        if aff_results[i] == refs[i]:
            affine_matches += 1
        else:
            violations += 1
        if jac_results[i] == refs[i]:
            jac_matches += 1
        else:
            violations += 1
    affine_total_muls = c_aff_bench.muls
    affine_total_sqs = c_aff_bench.sqs
    affine_total_invs = c_aff_bench.invs
    jac_total_muls = c_jac_bench.muls
    jac_total_sqs = c_jac_bench.sqs
    jac_total_invs = c_jac_bench.invs

    wall_speedup = aff_elapsed / jac_elapsed if jac_elapsed > 0 else 0.0
    out = {
        "task": "T-7956",
        "ok": (
            violations == 0
            and all(count_cert.values())
            and dbl_matches == 500
            and add_matches == 500
            and mixed_matches == 500
            and affine_matches == 30
            and jac_matches == 30
        ),
        "violations": violations,
        "named_curve_required_by_task": True,
        "p256_parameters_inline": True,
        "p_bits": P.bit_length(),
        "r_bits": R.bit_length(),
        "scalar_mul_checks": 30,
        "affine_scalar_mul_matches": affine_matches,
        "jacobian_scalar_mul_matches": jac_matches,
        "random_doubling_target": 500,
        "random_doubling_matches": dbl_matches,
        "random_addition_target": 500,
        "random_addition_matches": add_matches,
        "random_mixed_addition_target": 500,
        "random_mixed_addition_matches": mixed_matches,
        "jac_doubling_formula_counts_certified": count_cert["dbl_ok"],
        "jac_general_add_formula_counts_certified": count_cert["add_ok"],
        "jac_mixed_add_formula_counts_certified": count_cert["mixed_ok"],
        "jac_doubling_formula_M": 3,
        "jac_doubling_formula_S": 5,
        "jac_general_add_formula_M": 12,
        "jac_general_add_formula_S": 4,
        "jac_mixed_add_formula_M": 8,
        "jac_mixed_add_formula_S": 3,
        "affine_benchmark_muls": affine_total_muls,
        "affine_benchmark_squarings": affine_total_sqs,
        "affine_benchmark_invs": affine_total_invs,
        "jacobian_benchmark_muls": jac_total_muls,
        "jacobian_benchmark_squarings": jac_total_sqs,
        "jacobian_benchmark_invs": jac_total_invs,
        "affine_over_jacobian_mul_squaring_ratio": round(
            (affine_total_muls + affine_total_sqs) /
            max(1, jac_total_muls + jac_total_sqs), 4),
        "field_inv_reduction_factor": round(
            affine_total_invs / max(1, jac_total_invs), 4),
        "wall_clock_affine_seconds": round(aff_elapsed, 6),
        "wall_clock_jacobian_seconds": round(jac_elapsed, 6),
        "wall_clock_speedup_jacobian_vs_affine": round(wall_speedup, 4),
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7956 P-256 Jacobian: dbl={dbl_matches}/500 add={add_matches}/500 "
        f"mixed={mixed_matches}/500 scalars={affine_matches}/30+{jac_matches}/30 "
        f"formulas={count_cert}; aff: M={affine_total_muls} S={affine_total_sqs} "
        f"I={affine_total_invs} {aff_elapsed:.6f}s; jac: M={jac_total_muls} "
        f"S={jac_total_sqs} I={jac_total_invs} {jac_elapsed:.6f}s; "
        f"speedup={wall_speedup:.2f}x; violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
