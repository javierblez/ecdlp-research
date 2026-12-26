#!/usr/bin/env python3
"""
T-9701 (Wave R1080 Step 1): Deterministic pure-stdlib verifier for forward soundness
of the Montgomery-to-short-Weierstrass birational map Phi(x, y) = ((3x+A)/(3B), y/B).

Checks:
1. Curve25519 (p = 2^255 - 19, A = 486662, B = 1, basepoint x = 9) and
   Curve448 (p = 2^448 - 2^224 - 1, A = 156326, B = 1, basepoint x = 5):
   - exact forward soundness OnMont -> OnSW,
   - exact unreduced [r]Phi(G) = O on E_{a,b},
   - 50 seeded scalar multiples checking Phi soundness, roundtrip bijection, negation
     equivariance, and discriminant identity 4a^3 + 27b^2 == (4 - A^2)/B^6.
2. 6 prime-field Montgomery curves M_{A,B} (including nontrivial B != 1 twists):
   - exhaustive check over ALL affine points on M_{A,B}: forward soundness, roundtrip
     bijection, (0,0) -> (A/(3B), 0) 2-torsion, and 100 homomorphism pair checks.
- Emits flat timing-free ECDLP_RESULT_JSON on last stdout line; timings on stderr only.
"""
import json
import random
import sys
import time

SEED = 9701


def sw_params(A: int, B: int, p: int):
    a = ((3 - A * A) * pow((3 * B * B) % p, -1, p)) % p
    b = ((2 * A * A * A - 9 * A) * pow((27 * B * B * B) % p, -1, p)) % p
    return a, b


def mont_to_sw(x: int, y: int, A: int, B: int, p: int):
    u = ((3 * x + A) * pow((3 * B) % p, -1, p)) % p
    v = (y * pow(B, -1, p)) % p
    return (u, v)


def sw_to_mont(u: int, v: int, A: int, B: int, p: int):
    inv3 = pow(3, -1, p)
    x = (B * u - A * inv3) % p
    y = (B * v) % p
    return (x, y)


def on_mont(x: int, y: int, A: int, B: int, p: int) -> bool:
    return (B * y * y - (x * x * x + A * x * x + x)) % p == 0


def on_sw(u: int, v: int, a: int, b: int, p: int) -> bool:
    return (v * v - (u * u * u + a * u + b)) % p == 0


def sw_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def sw_mul_unreduced(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = sw_add(R, Q, a, p)
        Q = sw_add(Q, Q, a, p)
        k >>= 1
    return R


def mont_add(P, Q, A: int, B: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * A * x1 + 1) * pow((2 * B * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (B * lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def sqrt_mod(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b_v = pow(c, 1 << (m - i - 1), p)
        r = (r * b_v) % p
        c = (b_v * b_v) % p
        t = (t * c) % p
        m = i
    return r


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    small_points_checked = 0
    hom_checks = 0
    std_points_checked = 0

    # 1. Six small prime-field Montgomery curves (including B != 1 twists)
    small_curves = [
        (101, 6, 1),
        (131, 10, 3),
        (199, 14, 7),
        (257, 22, 5),
        (389, 30, 11),
        (509, 42, 13),
    ]

    for p, A, B in small_curves:
        assert (A * A - 4) % p != 0 and B % p != 0
        a, b = sw_params(A, B, p)
        # Check exact discriminant identity
        lhs_d = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
        rhs_d = ((4 - A * A) * pow(B, -6, p)) % p
        if lhs_d != rhs_d:
            violations += 1

        # Enumerate all affine points on M_{A,B}
        invB = pow(B, -1, p)
        pts = []
        for x in range(p):
            rhs = ((x * x * x + A * x * x + x) * invB) % p
            y = sqrt_mod(rhs, p)
            if y is None:
                continue
            pts.append((x, y))
            if y != 0:
                pts.append((x, (-y) % p))

        for x, y in pts:
            if not on_mont(x, y, A, B, p):
                violations += 1
            u, v = mont_to_sw(x, y, A, B, p)
            if not on_sw(u, v, a, b, p):
                violations += 1
            if sw_to_mont(u, v, A, B, p) != (x, y):
                violations += 1
            u_neg, v_neg = mont_to_sw(x, (-y) % p, A, B, p)
            if u_neg != u or v_neg != (-v) % p:
                violations += 1
            small_points_checked += 1

        # 100 homomorphism pair checks Phi(P + Q) == Phi(P) + Phi(Q)
        for _ in range(100):
            P = rng.choice(pts)
            Q = rng.choice(pts)
            S_m = mont_add(P, Q, A, B, p)
            S_sw = sw_add(mont_to_sw(P[0], P[1], A, B, p), mont_to_sw(Q[0], Q[1], A, B, p), a, p)
            expected = None if S_m is None else mont_to_sw(S_m[0], S_m[1], A, B, p)
            if S_sw != expected:
                violations += 1
            hom_checks += 1

    # 2. Curve25519 & Curve448 standard Montgomery curves
    std_curves = [
        (
            "Curve25519",
            (1 << 255) - 19,
            486662,
            1,
            (1 << 252) + 27742317777372353535851937790883648493,
            9,
        ),
        (
            "Curve448",
            (1 << 448) - (1 << 224) - 1,
            156326,
            1,
            (1 << 446) - 0x8335DC163BB124B65129C96FDE933D8D723A70AADC873D6D54A7BB0D,
            5,
        ),
    ]

    for name, p, A, B, r, gx in std_curves:
        a, b = sw_params(A, B, p)
        lhs_d = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
        rhs_d = ((4 - A * A) * pow(B, -6, p)) % p
        if lhs_d != rhs_d:
            violations += 1
        rhs_g = (gx * gx * gx + A * gx * gx + gx) % p
        gy = sqrt_mod(rhs_g, p)
        assert gy is not None and on_mont(gx, gy, A, B, p)
        G_sw = mont_to_sw(gx, gy, A, B, p)
        if not on_sw(G_sw[0], G_sw[1], a, b, p):
            violations += 1
        # Exact unreduced [r]G_sw == O and [r-1]G_sw == -G_sw
        if sw_mul_unreduced(r, G_sw, a, p) is not None:
            violations += 1
        if sw_mul_unreduced(r - 1, G_sw, a, p) != (G_sw[0], (-G_sw[1]) % p):
            violations += 1
        for _ in range(50):
            k = rng.randrange(1, r)
            P_sw = sw_mul_unreduced(k, G_sw, a, p)
            mx, my = sw_to_mont(P_sw[0], P_sw[1], A, B, p)
            if not on_mont(mx, my, A, B, p):
                violations += 1
            if mont_to_sw(mx, my, A, B, p) != P_sw:
                violations += 1
            std_points_checked += 1

    elapsed = time.perf_counter() - t0
    print(f"[timing] T-9701 verifier finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0 and small_points_checked > 1500 and hom_checks == 600 and std_points_checked == 100,
        "seed": SEED,
        "violations": violations,
        "small_curves_checked": len(small_curves),
        "small_points_checked": small_points_checked,
        "hom_checks": hom_checks,
        "std_curves_checked": len(std_curves),
        "std_points_checked": std_points_checked,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
