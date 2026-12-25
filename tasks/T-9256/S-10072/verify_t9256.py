#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9256 (ECDLP.R401.H1):
Verifies Phi_3(X, Y) symmetry, j=0 factorization, CM diagonal over Z and F_10007,
and confirms Phi_3(j(E), j(E')) == 0 (mod 10007) for explicit Velu 3-isogenies
from j=0 (both horizontal sqrt(-3) and descending to j=-12288000) and 20
deterministic curves with rational 3-torsion over F_10007.
"""

import json
import random
import sys
import time

SEED = 9256
P = 10007
NUM_RANDOM_CURVES = 20
HOM_CHECKS_PER_CURVE = 10


def phi3_int(X: int, Y: int) -> int:
    return (
        X**4
        + Y**4
        - X**3 * Y**3
        + 2232 * (X**3 * Y**2 + X**2 * Y**3)
        - 1069956 * (X**3 * Y + X * Y**3)
        + 36864000 * (X**3 + Y**3)
        + 2587918086 * X**2 * Y**2
        + 8900222976000 * (X**2 * Y + X * Y**2)
        + 452984832000000 * (X**2 + Y**2)
        - 770845966336000000 * X * Y
        + 1855425871872000000000 * (X + Y)
    )


def phi3_mod(X: int, Y: int, p: int = P) -> int:
    X %= p
    Y %= p
    X2 = (X * X) % p
    X3 = (X2 * X) % p
    X4 = (X2 * X2) % p
    Y2 = (Y * Y) % p
    Y3 = (Y2 * Y) % p
    Y4 = (Y2 * Y2) % p
    return (
        X4
        + Y4
        - X3 * Y3
        + 2232 * (X3 * Y2 + X2 * Y3)
        - 1069956 * (X3 * Y + X * Y3)
        + 36864000 * (X3 + Y3)
        + 2587918086 * X2 * Y2
        + 8900222976000 * (X2 * Y + X * Y2)
        + 452984832000000 * (X2 + Y2)
        - 770845966336000000 * X * Y
        + 1855425871872000000000 * (X + Y)
    ) % p


def j_inv(a: int, b: int, p: int = P) -> int:
    num = (1728 * 4 * pow(a, 3, p)) % p
    den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    assert den != 0, "Singular curve"
    return (num * pow(den, -1, p)) % p


def ec_add(P1, P2, a: int, p: int = P):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, Pt, a: int, p: int = P):
    """Unreduced binary double-and-add scalar multiplication."""
    R = None
    Q = Pt
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def on_curve(Pt, a: int, b: int, p: int = P) -> bool:
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (x * x * x + a * x + b)) % p == 0


def velu_3_isogeny(a: int, b: int, Kpt, p: int = P):
    """Given an order-3 point Kpt = (x0, y0) on E: y^2 = x^3 + a*x + b,
    return codomain (a', b') and evaluation function phi(Q) for the Velu 3-isogeny
    with kernel {O, Kpt, -Kpt}."""
    x0, y0 = Kpt
    assert y0 % p != 0
    assert on_curve(Kpt, a, b, p)
    assert ec_mul(3, Kpt, a, p) is None  # exact order-3 kernel check

    gx = (3 * x0 * x0 + a) % p
    gy = (2 * y0) % p
    v = (2 * gx) % p
    u = (gy * gy) % p
    w = (u + x0 * v) % p
    a_prime = (a - 5 * v) % p
    b_prime = (b - 7 * w) % p

    def eval_phi(Q):
        if Q is None:
            return None
        x, y = Q
        dx = (x - x0) % p
        if dx == 0:
            return None
        inv1 = pow(dx, -1, p)
        inv2 = (inv1 * inv1) % p
        inv3 = (inv2 * inv1) % p
        X = (x + v * inv1 + u * inv2) % p
        Y = (y * (1 - v * inv2 - 2 * u * inv3)) % p
        return (X, Y)

    return a_prime, b_prime, eval_phi


def sqrt_mod_p(val: int, p: int = P):
    assert p % 4 == 3
    val %= p
    if val == 0:
        return 0
    if pow(val, (p - 1) // 2, p) != 1:
        return None
    y = pow(val, (p + 1) // 4, p)
    return y if (y * y) % p == val else None


def sample_curve_points(a: int, b: int, count: int, rng: random.Random, p: int = P):
    pts = []
    while len(pts) < count:
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        y = sqrt_mod_p(rhs, p)
        if y is not None:
            if rng.randrange(2) == 1 and y != 0:
                y = p - y
            pts.append((x, y))
    return pts


def check_homomorphism(a: int, b: int, a2: int, b2: int, phi, Kpt, n_checks: int, rng: random.Random):
    pts = sample_curve_points(a, b, n_checks + 1, rng)
    passed = 0
    # Verify kernel maps to O
    assert phi(Kpt) is None
    assert phi((Kpt[0], (-Kpt[1]) % P)) is None
    for i in range(n_checks):
        Q1 = pts[i]
        Q2 = pts[i + 1]
        p1 = phi(Q1)
        p2 = phi(Q2)
        p12 = phi(ec_add(Q1, Q2, a))
        rhs = ec_add(p1, p2, a2)
        if on_curve(p1, a2, b2) and on_curve(p2, a2, b2) and on_curve(p12, a2, b2) and p12 == rhs:
            passed += 1
    return passed


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Exact integer algebraic checks of Phi_3 identities
    int_identity_checks = 0
    for x in (-32768, -10, -1, 0, 1, 7, 8000, 54000):
        int_identity_checks += 1
        if phi3_int(0, x) != x * (x + 12288000) ** 3:
            violations += 1
        if phi3_int(x, x) != -x * (x - 54000) * (x + 32768) ** 2 * (x - 8000) ** 2:
            violations += 1
        if phi3_int(x, 13) != phi3_int(13, x):
            violations += 1

    # Verify all 4 CM diagonal roots vanish identically over Z
    cm_roots = (0, 54000, -32768, 8000)
    cm_roots_passed = sum(1 for r0 in cm_roots if phi3_int(r0, r0) == 0)
    if cm_roots_passed != 4:
        violations += 1

    # 2. Explicit Velu 3-isogenies from j = 0: E_0 / F_10007 : y^2 = x^3 + 1
    a0, b0 = 0, 1
    j0 = j_inv(a0, b0)
    assert j0 == 0

    # 2a. Horizontal sqrt(-3) endomorphism: kernel <(0, 1)>
    K_horiz = (0, 1)
    ah, bh, phi_h = velu_3_isogeny(a0, b0, K_horiz)
    j_horiz = j_inv(ah, bh)
    horiz_hom_passed = check_homomorphism(a0, b0, ah, bh, phi_h, K_horiz, 20, rng)
    horiz_phi3_zero = phi3_mod(j0, j_horiz) == 0 and phi3_mod(j_horiz, j0) == 0
    if j_horiz != 0 or not horiz_phi3_zero or horiz_hom_passed != 20:
        violations += 1

    # 2b. Descending 3-isogeny from j = 0 to j = -12288000 (mod 10007):
    # Since p = 10007 == 2 (mod 3), (-3/p) = -1, so on the j=0 twist E_0': y^2 = x^3 - 3
    # (b_tw = -3 mod p, j = 0), x1^3 = -4*b_tw = 12 has a unique cube root in F_10007
    # and y1^2 = x1^3 - 3 = 9 = 3^2 gives the F_10007-rational order-3 kernel <(x1, 3)>.
    a_tw, b_tw = 0, (-3) % P
    assert j_inv(a_tw, b_tw) == 0
    x1 = pow(12, (2 * P - 1) // 3, P)
    assert pow(x1, 3, P) == 12
    y1 = 3
    K_desc = (x1, y1)
    ad, bd, phi_d = velu_3_isogeny(a_tw, b_tw, K_desc)
    j_desc = j_inv(ad, bd)
    expected_j_desc = (-12288000) % P
    desc_hom_passed = check_homomorphism(a_tw, b_tw, ad, bd, phi_d, K_desc, 20, rng)
    desc_phi3_zero = phi3_mod(j0, j_desc) == 0 and phi3_mod(j_desc, j0) == 0
    if j_desc != expected_j_desc or not desc_phi3_zero or desc_hom_passed != 20:
        violations += 1

    # 3. 20 deterministic random curves with rational 3-torsion over F_10007
    # Parametrize exact 3-torsion via 12*x0*y0^2 = (3*x0^2 + a)^2
    seen_j = {0}
    rand_curves_tested = 0
    rand_phi3_passed = 0
    rand_symm_passed = 0
    rand_hom_total = 0
    rand_hom_passed = 0

    while rand_curves_tested < NUM_RANDOM_CURVES:
        x0 = rng.randrange(1, P)
        s = sqrt_mod_p((12 * x0) % P, P)
        if s is None or s == 0:
            continue
        a = rng.randrange(1, P)
        t = (3 * x0 * x0 + a) % P
        if t == 0:
            continue
        y0 = (t * pow(s, -1, P)) % P
        b = (y0 * y0 - x0 * x0 * x0 - a * x0) % P
        disc = (4 * pow(a, 3, P) + 27 * pow(b, 2, P)) % P
        if disc == 0:
            continue
        jE = j_inv(a, b)
        if jE in seen_j:
            continue
        Kpt = (x0, y0)
        if ec_mul(3, Kpt, a) is not None:
            violations += 1
            continue
        seen_j.add(jE)
        a2, b2, phi = velu_3_isogeny(a, b, Kpt)
        jE2 = j_inv(a2, b2)
        rand_curves_tested += 1
        v1 = phi3_mod(jE, jE2)
        v2 = phi3_mod(jE2, jE)
        if v1 == 0:
            rand_phi3_passed += 1
        else:
            violations += 1
        if v1 == v2 and v2 == 0:
            rand_symm_passed += 1
        else:
            violations += 1
        hp = check_homomorphism(a, b, a2, b2, phi, Kpt, HOM_CHECKS_PER_CURVE, rng)
        rand_hom_total += HOM_CHECKS_PER_CURVE
        rand_hom_passed += hp
        if hp != HOM_CHECKS_PER_CURVE:
            violations += 1

    elapsed_s = time.perf_counter() - t0
    print(
        f"[verify_t9256] p={P} j_horiz={j_horiz} j_desc={j_desc} (expected {expected_j_desc}) "
        f"rand_curves={rand_curves_tested} phi3_pass={rand_phi3_passed} "
        f"hom={rand_hom_passed}/{rand_hom_total} elapsed_s={elapsed_s:.4f}",
        file=sys.stderr,
    )

    result = {
        "task": "T-9256",
        "seed": SEED,
        "p": P,
        "int_identity_checks": int_identity_checks,
        "cm_diag_roots_passed": cm_roots_passed,
        "j0_horiz_codomain_j": j_horiz,
        "j0_horiz_phi3_zero": horiz_phi3_zero,
        "j0_horiz_hom_passed": horiz_hom_passed,
        "j0_desc_codomain_j": j_desc,
        "j0_desc_expected_j": expected_j_desc,
        "j0_desc_phi3_zero": desc_phi3_zero,
        "j0_desc_hom_passed": desc_hom_passed,
        "random_curves_tested": rand_curves_tested,
        "random_phi3_zero_passed": rand_phi3_passed,
        "random_symm_passed": rand_symm_passed,
        "random_hom_total": rand_hom_total,
        "random_hom_passed": rand_hom_passed,
        "violations": violations,
        "ok": (
            violations == 0
            and cm_roots_passed == 4
            and horiz_phi3_zero
            and desc_phi3_zero
            and rand_phi3_passed == NUM_RANDOM_CURVES
            and rand_hom_passed == rand_hom_total
        ),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
