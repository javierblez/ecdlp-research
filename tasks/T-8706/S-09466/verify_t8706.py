#!/usr/bin/env python3
r"""Falsifiable verifier for T-8706:
Brier-Joye projective x-only short-Weierstrass ladder & Okeya-Sakurai
y-coordinate recovery on exact secp256k1 (y^2 = x^3 + 7).

Pure Python stdlib, deterministic seed = 8706:
  1. Certifies secp256k1 parameters (p, n prime; G on curve; unreduced
     Jacobian [n]G = O and [n - 1]G = -G).
  2. Runs the Brier-Joye projective x-only Montgomery ladder (never touching
     y-coordinates) to compute (x([k]G), x([k+1]G)) and recovers y([k]G) via
     Okeya-Sakurai from (G, x([k]G), x([k+1]G)).
  3. Verifies 100% bit-for-bit equality against independent Jacobian [k]G
     across boundary scalars k in {2, 3, 4, n - 2} (plus k in {1, n - 3})
     and 100 deterministic random 256-bit scalars k in [2, n - 2].
"""

import json
import random
import sys
import time

# ---------------------------------------------------------------------------
# Exact secp256k1 domain parameters
# ---------------------------------------------------------------------------
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
A = 0
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

SEED = 8706
RANDOM_TRIALS = 100


def is_probable_prime_det(m: int) -> bool:
    """Deterministic Miller-Rabin with 12 small prime bases."""
    if m < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for b in bases:
        if m == b:
            return True
        if m % b == 0:
            return False
    d = m - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in bases:
        x = pow(a, d, m)
        if x == 1 or x == m - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % m
            if x == m - 1:
                break
        else:
            return False
    return True


# ---------------------------------------------------------------------------
# Independent reference: Jacobian & affine arithmetic on secp256k1 (a = 0, b = 7)
# ---------------------------------------------------------------------------
def on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return 0 <= x < P and 0 <= y < P and (y * y - (x * x * x + A * x + B)) % P == 0


def aff_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def aff_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def jac_dbl(pt):
    x1, y1, z1 = pt
    if z1 == 0 or y1 == 0:
        return (1, 1, 0)
    y1_sq = (y1 * y1) % P
    s = (4 * x1 * y1_sq) % P
    m = (3 * x1 * x1) % P  # a = 0
    x3 = (m * m - 2 * s) % P
    y3 = (m * (s - x3) - 8 * y1_sq * y1_sq) % P
    z3 = (2 * y1 * z1) % P
    return (x3, y3, z3)


def jac_add_mixed(jpt, apt):
    """Mixed Jacobian + affine addition (apt != None)."""
    x1, y1, z1 = jpt
    x2, y2 = apt
    if z1 == 0:
        return (x2, y2, 1)
    z1_sq = (z1 * z1) % P
    u2 = (x2 * z1_sq) % P
    s2 = (y2 * z1_sq % P * z1) % P
    if u2 == x1:
        if s2 == y1:
            return jac_dbl(jpt)
        return (1, 1, 0)
    h = (u2 - x1) % P
    r = (s2 - y1) % P
    h2 = (h * h) % P
    h3 = (h2 * h) % P
    u1h2 = (x1 * h2) % P
    x3 = (r * r - h3 - 2 * u1h2) % P
    y3 = (r * (u1h2 - x3) - y1 * h3) % P
    z3 = (z1 * h) % P
    return (x3, y3, z3)


def jac_to_aff(jpt):
    x, y, z = jpt
    if z == 0:
        return None
    iz = pow(z, -1, P)
    iz2 = (iz * iz) % P
    iz3 = (iz2 * iz) % P
    return ((x * iz2) % P, (y * iz3) % P)


def jac_mul_unreduced(k: int, apt):
    """Unreduced binary double-and-add in Jacobian coordinates (NEVER reduces k mod n)."""
    assert k >= 0
    acc = (1, 1, 0)
    for bit in bin(k)[2:]:
        acc = jac_dbl(acc)
        if bit == "1":
            acc = jac_add_mixed(acc, apt)
    return jac_to_aff(acc)


# ---------------------------------------------------------------------------
# Brier-Joye projective x-only doubling & differential addition (general a, b)
# ---------------------------------------------------------------------------
def bj_xdbl(xz):
    """Brier-Joye x-only doubling on y^2 = x^3 + a*x + b:
    X_{2P} = (X^2 - a*Z^2)^2 - 8*b*X*Z^3
    Z_{2P} = 4*Z*(X^3 + a*X*Z^2 + b*Z^3)
    """
    x, z = xz
    x2 = (x * x) % P
    z2 = (z * z) % P
    z3 = (z2 * z) % P
    t = (x2 - A * z2) % P
    x_out = (t * t - 8 * B * x % P * z3) % P
    z_out = (4 * z % P * (x * x2 + A * x * z2 + B * z3)) % P
    return (x_out, z_out)


def bj_xadd(xz1, xz2, xd: int):
    """Brier-Joye x-only differential addition on y^2 = x^3 + a*x + b
    given affine difference x-coordinate xd = x(P2 - P1):
    X_{P1+P2} = 2*(X1*Z2 + X2*Z1)*(X1*X2 + a*Z1*Z2) + 4*b*Z1^2*Z2^2 - xd*(X1*Z2 - X2*Z1)^2
    Z_{P1+P2} = (X1*Z2 - X2*Z1)^2
    """
    x1, z1 = xz1
    x2, z2 = xz2
    x1z2 = (x1 * z2) % P
    x2z1 = (x2 * z1) % P
    x1x2 = (x1 * x2) % P
    z1z2 = (z1 * z2) % P
    diff = (x1z2 - x2z1) % P
    diff2 = (diff * diff) % P
    num = (
        2 * (x1z2 + x2z1) % P * (x1x2 + A * z1z2) % P
        + 4 * B * z1z2 % P * z1z2 % P
        - xd * diff2
    ) % P
    return (num, diff2)


def bj_xadd_mult(xz1, xz2, xd: int):
    """Multiplicative Brier-Joye x-only differential addition (valid when xd != 0):
    X_{P1+P2} = (X1*X2 - a*Z1*Z2)^2 - 4*b*Z1*Z2*(X1*Z2 + X2*Z1)
    Z_{P1+P2} = xd*(X1*Z2 - X2*Z1)^2
    """
    x1, z1 = xz1
    x2, z2 = xz2
    x1z2 = (x1 * z2) % P
    x2z1 = (x2 * z1) % P
    x1x2 = (x1 * x2) % P
    z1z2 = (z1 * z2) % P
    diff = (x1z2 - x2z1) % P
    t = (x1x2 - A * z1z2) % P
    num = (t * t - 4 * B * z1z2 % P * (x1z2 + x2z1)) % P
    den = (xd * diff % P * diff) % P
    return (num, den)


def bj_ladder(k: int, xp: int):
    """x-only Montgomery-style ladder returning projective ((X_k, Z_k), (X_{k+1}, Z_{k+1})).
    Never touches any y-coordinate.
    """
    r0 = (1, 0)   # O = [0]P
    r1 = (xp, 1)  # [1]P
    for bit in bin(k)[2:]:
        if bit == "0":
            r1 = bj_xadd(r0, r1, xp)
            r0 = bj_xdbl(r0)
        else:
            r0 = bj_xadd(r0, r1, xp)
            r1 = bj_xdbl(r1)
    return r0, r1


def okeya_sakurai_recover_y(p0, x1: int, x2: int) -> int:
    """Okeya-Sakurai y-coordinate recovery:
    Given P0 = (x0, y0), x1 = x([k]P0), x2 = x([k+1]P0), returns y1 = y([k]P0):
      y1 = (2*b + (a + x0*x1)*(x0 + x1) - x2*(x0 - x1)^2) / (2*y0) mod p
    """
    x0, y0 = p0
    dx = (x0 - x1) % P
    num = (2 * B + (A + x0 * x1) % P * (x0 + x1) % P - x2 * dx % P * dx) % P
    den = (2 * y0) % P
    return (num * pow(den, -1, P)) % P


def bj_ladder_with_y(k: int, base_pt):
    """Run x-only ladder (using only base_pt[0]), batch-invert Z_k and Z_{k+1},
    and recover y([k]base_pt) via Okeya-Sakurai.
    """
    (x1_p, z1_p), (x2_p, z2_p) = bj_ladder(k, base_pt[0])
    if z1_p == 0 or z2_p == 0:
        return None, None, None
    # Single simultaneous inversion for (z1_p, z2_p)
    inv_prod = pow((z1_p * z2_p) % P, -1, P)
    x1 = (x1_p * z2_p % P * inv_prod) % P
    x2 = (x2_p * z1_p % P * inv_prod) % P
    y1 = okeya_sakurai_recover_y(base_pt, x1, x2)
    return (x1, y1), x1, x2


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Certify exact secp256k1 parameters & unreduced group order
    p_prime = is_probable_prime_det(P)
    n_prime = is_probable_prime_det(N)
    g_on_curve = on_curve(G)
    ng_is_o = (jac_mul_unreduced(N, G) is None)
    nm1g_is_neg_g = (jac_mul_unreduced(N - 1, G) == aff_neg(G))
    if not all([p_prime, n_prime, g_on_curve, ng_is_o, nm1g_is_neg_g]):
        violations += 1

    # Cross-check Jacobian vs affine addition on small multiples 2G, 3G, 4G
    g2_aff = aff_add(G, G)
    g3_aff = aff_add(g2_aff, G)
    g4_aff = aff_add(g3_aff, G)
    jac_vs_aff_small_ok = (
        jac_mul_unreduced(2, G) == g2_aff
        and jac_mul_unreduced(3, G) == g3_aff
        and jac_mul_unreduced(4, G) == g4_aff
    )
    if not jac_vs_aff_small_ok:
        violations += 1

    # 2. Boundary scalars: required {2, 3, 4, n - 2} plus extra {1, n - 3}
    required_boundaries = (2, 3, 4, N - 2)
    extra_boundaries = (1, N - 3)
    boundary_req_passed = 0
    boundary_extra_passed = 0

    for k in required_boundaries:
        ref_k = jac_mul_unreduced(k, G)
        ref_k1 = jac_mul_unreduced(k + 1, G)
        rec_pt, rec_xk, rec_xk1 = bj_ladder_with_y(k, G)
        ok = (
            rec_pt is not None
            and on_curve(rec_pt)
            and rec_xk == ref_k[0]
            and rec_xk1 == ref_k1[0]
            and rec_pt == ref_k
        )
        if ok:
            boundary_req_passed += 1
        else:
            violations += 1

    for k in extra_boundaries:
        ref_k = jac_mul_unreduced(k, G)
        ref_k1 = jac_mul_unreduced(k + 1, G)
        rec_pt, rec_xk, rec_xk1 = bj_ladder_with_y(k, G)
        ok = (
            rec_pt is not None
            and on_curve(rec_pt)
            and rec_xk == ref_k[0]
            and rec_xk1 == ref_k1[0]
            and rec_pt == ref_k
        )
        if ok:
            boundary_extra_passed += 1
        else:
            violations += 1

    # 3. 100 deterministic random 256-bit scalars k in [2, n - 2]
    rand_xk_ok = 0
    rand_xk1_ok = 0
    rand_y_ok = 0
    rand_full_ok = 0
    rand_on_curve_ok = 0
    rand_zero_z = 0
    mult_form_trials = 20
    mult_form_ok = 0

    for i in range(RANDOM_TRIALS):
        k = rng.randrange(2, N - 1)  # inclusive [2, n - 2]
        ref_k = jac_mul_unreduced(k, G)
        ref_k1 = jac_mul_unreduced(k + 1, G)
        rec_pt, rec_xk, rec_xk1 = bj_ladder_with_y(k, G)
        if rec_pt is None:
            rand_zero_z += 1
            violations += 1
            continue
        if rec_xk == ref_k[0]:
            rand_xk_ok += 1
        else:
            violations += 1
        if rec_xk1 == ref_k1[0]:
            rand_xk1_ok += 1
        else:
            violations += 1
        if rec_pt[1] == ref_k[1]:
            rand_y_ok += 1
        else:
            violations += 1
        if rec_pt == ref_k:
            rand_full_ok += 1
        else:
            violations += 1
        if on_curve(rec_pt):
            rand_on_curve_ok += 1
        else:
            violations += 1

        # Cross-check additive vs multiplicative Brier-Joye xadd formula on first 20 trials
        if i < mult_form_trials:
            xa, za = bj_xadd((ref_k[0], 1), (ref_k1[0], 1), GX)
            xm, zm = bj_xadd_mult((ref_k[0], 1), (ref_k1[0], 1), GX)
            if za != 0 and zm != 0 and (xa * zm - xm * za) % P == 0:
                mult_form_ok += 1
            else:
                violations += 1

    elapsed = time.perf_counter() - t0
    print(f"T-8706 verification completed in {elapsed:.3f}s (violations={violations})", file=sys.stderr)

    result = {
        "seed": SEED,
        "p_hex": hex(P),
        "n_hex": hex(N),
        "a": A,
        "b": B,
        "p_is_prime": p_prime,
        "n_is_prime": n_prime,
        "g_on_curve": g_on_curve,
        "unreduced_n_g_is_o": ng_is_o,
        "unreduced_nm1_g_is_neg_g": nm1g_is_neg_g,
        "jac_vs_aff_small_ok": jac_vs_aff_small_ok,
        "boundary_req_count": len(required_boundaries),
        "boundary_req_passed": boundary_req_passed,
        "boundary_extra_count": len(extra_boundaries),
        "boundary_extra_passed": boundary_extra_passed,
        "random_trials": RANDOM_TRIALS,
        "random_xk_passed": rand_xk_ok,
        "random_xk1_passed": rand_xk1_ok,
        "random_y_recovered_passed": rand_y_ok,
        "random_full_point_passed": rand_full_ok,
        "random_on_curve_passed": rand_on_curve_ok,
        "random_zero_z_count": rand_zero_z,
        "mult_xadd_crosscheck_trials": mult_form_trials,
        "mult_xadd_crosscheck_passed": mult_form_ok,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
