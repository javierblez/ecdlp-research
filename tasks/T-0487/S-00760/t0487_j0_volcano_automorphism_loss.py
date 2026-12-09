#!/usr/bin/env python3
"""
Exact verification for Task T-0487 (Direction D-07):
Frobenius conductor f, l-isogeny volcano depth v_l(f), and descending
automorphism-loss theorem on prime-order j = 0 CM curves y^2 = x^3 + b.

Pure Python stdlib only, deterministic, no external dependencies.
Prints a human-readable summary followed by a compact single-line JSON object
on the final stdout line.
"""

import json
import math
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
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


def modinv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def tonelli_shanks(n: int, p: int):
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
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def j_invariant(a: int, b: int, p: int) -> int:
    disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    assert disc != 0
    return (1728 * 4 * pow(a, 3, p) * modinv(disc, p)) % p


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * modinv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * modinv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    if k < 0:
        if P is None:
            return None
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def cornacchia_3(p: int):
    assert p % 3 == 1
    r0 = tonelli_shanks((-3) % p, p)
    if r0 % 2 == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    B = math.isqrt(rem // 3)
    assert b * b + 3 * B * B == 4 * p
    return b, B


def valuation(n: int, ell: int) -> int:
    v = 0
    while n > 0 and n % ell == 0:
        n //= ell
        v += 1
    return v


def find_j0_scale_model(k: int, min_c: int = 1):
    base = 1 << k
    for c in range(min_c, min(base - 5, 10000)):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        A, B = cornacchia_3(p)
        traces = [A, -A, (A + 3 * B) // 2, -(A + 3 * B) // 2, (A - 3 * B) // 2, -(A - 3 * B) // 2]
        prime_orders = {p + 1 - t for t in traces if is_prime(p + 1 - t) and (p + 1 - t) > 7}
        if not prime_orders:
            continue
        for b in range(1, 200):
            if pow(b, (p - 1) // 2, p) == 1 or pow(b, (p - 1) // 3, p) == 1:
                continue
            P = None
            for x in range(1, 500):
                rhs = (pow(x, 3, p) + b) % p
                y = tonelli_shanks(rhs, p)
                if y is not None and y != 0:
                    P = (x, min(y, p - y))
                    break
            if P is None:
                continue
            for r in sorted(prime_orders):
                if ec_mul(r, P, 0, p) is None:
                    t = p + 1 - r
                    rem = 4 * p - t * t
                    assert rem % 3 == 0
                    f = math.isqrt(rem // 3)
                    assert 3 * f * f == rem
                    return (k, c, p, b, r, t, f, P)
    raise RuntimeError(f"No scale model found for k={k}")


def velu_deg3_from_x0(b: int, x0: int, p: int):
    """
    Exact Kohel-Velu 3-isogeny on E: y^2 = x^3 + b (a = 0) with F_p-rational
    kernel K = {O, (x0, +-y0)} where x0 != 0 satisfies x0^3 + 4b = 0 (mod p).
    Note: y0^2 = x0^3 + b = -3b (may lie in F_{p^2}, but Velu formulas depend only on x0 and y0^2!).
    For a single 2-element orbit {Q, -Q} with Q = (x0, y0):
      g_x = 3*x0^2,  g_y = 2*y0,
      v_Q = 2*g_x = 6*x0^2,
      u_Q = g_y^2 = 4*(x0^3 + b),
      v = v_Q = 6*x0^2,
      w = u_Q + x0 * v_Q = 4*(x0^3 + b) + 6*x0^3 = 10*x0^3 + 4*b,
      a' = a - 5*v = -30*x0^2,
      b' = b - 7*w = b - 7*(10*x0^3 + 4*b) = -70*x0^3 - 27*b.
    And phi(x, y) = (x + v_Q/(x - x0) + u_Q/(x - x0)^2,
                     y * (1 - v_Q/(x - x0)^2 - 2*u_Q/(x - x0)^3)).
    """
    assert (pow(x0, 3, p) + 4 * b) % p == 0 and x0 % p != 0
    vQ = (6 * x0 * x0) % p
    uQ = (4 * (pow(x0, 3, p) + b)) % p
    w = (uQ + x0 * vQ) % p
    a_p = (-5 * vQ) % p
    b_p = (b - 7 * w) % p

    def phi(R):
        if R is None:
            return None
        x, y = R
        dx = (x - x0) % p
        if dx == 0:
            return None
        inv_dx = modinv(dx, p)
        inv_dx2 = (inv_dx * inv_dx) % p
        inv_dx3 = (inv_dx2 * inv_dx) % p
        x_new = (x + vQ * inv_dx + uQ * inv_dx2) % p
        y_new = (y * (1 - vQ * inv_dx2 - 2 * uQ * inv_dx3)) % p
        return (x_new, y_new)

    return a_p, b_p, phi


def main():
    t0 = time.time()

    small_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

    # ------------------------------------------------------------------
    # 1. Exact secp256k1 Frobenius conductor f & small-l volcano audit
    # ------------------------------------------------------------------
    p256 = (1 << 256) - (1 << 32) - 977
    r256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    t256 = p256 + 1 - r256
    rem256 = 4 * p256 - t256 * t256
    assert rem256 % 3 == 0
    f256 = math.isqrt(rem256 // 3)
    assert 3 * f256 * f256 == rem256
    # Verify f256 is odd (Theorem: v_2(f) = 0 for all odd prime-order j=0 curves)
    assert f256 % 2 == 1

    secp_vals = {ell: valuation(f256, ell) for ell in small_primes}
    secp_dividing = {ell: v for ell, v in secp_vals.items() if v > 0}
    # Construct the exact 256-bit descending Velu 3-isogeny directly on secp256k1!
    # Since v_3(f256) = 1, -4*7 = -28 is a cube mod p256, and since p256 = 7 (mod 9),
    # x0 = (-28)^((p256 + 2) / 9) mod p256 is an exact cube root of -28 mod p256.
    Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    G256 = (Gx, Gy)
    assert pow((-28) % p256, (p256 - 1) // 3, p256) == 1
    assert p256 % 9 == 7
    x0_256 = pow((-28) % p256, (p256 + 2) // 9, p256)
    assert (pow(x0_256, 3, p256) + 28) % p256 == 0
    a256_p, b256_p, phi256 = velu_deg3_from_x0(7, x0_256, p256)
    j256_p = j_invariant(a256_p, b256_p, p256)
    assert j256_p != 0 and j256_p != (1728 % p256)
    G256_img = phi256(G256)
    assert G256_img is not None
    assert (G256_img[1] * G256_img[1] - (pow(G256_img[0], 3, p256) + a256_p * G256_img[0] + b256_p)) % p256 == 0
    assert ec_mul(r256, G256_img, a256_p, p256) is None
    for n in (2, 3, 5, 7, 13):
        assert phi256(ec_mul(n, G256, 0, p256)) == ec_mul(n, G256_img, a256_p, p256)
    secp256k1_desc_3isog_ok = True

    # ------------------------------------------------------------------
    # 2. Audit 12 deterministic j = 0 scale models (k = 16..32)
    # ------------------------------------------------------------------
    scale_models = []
    for k in (16, 18, 20, 22, 24, 26, 28, 30, 32):
        m1 = find_j0_scale_model(k, min_c=1)
        scale_models.append(m1)
        if k in (16, 20, 24):
            m2 = find_j0_scale_model(k, min_c=m1[1] + 1)
            scale_models.append(m2)
    assert len(scale_models) == 12

    for (k, c, p, b, r, t, f, P) in scale_models:
        assert 4 * p - t * t == 3 * f * f
        assert f % 2 == 1  # v_2(f) == 0 universally

    # ------------------------------------------------------------------
    # 3. Construct explicit F_p-rational descending Velu 3-isogenies on
    #    toy j = 0 curves with 3 | f, verifying j(E') != 0, #E' = r, |Aut(E')| = 2
    # ------------------------------------------------------------------
    descending_checks = []
    for p in range(61, 2000):
        if len(descending_checks) >= 8:
            break
        if p % 3 != 1 or not is_prime(p):
            continue
        A, B = cornacchia_3(p)
        traces = [A, -A, (A + 3 * B) // 2, -(A + 3 * B) // 2, (A - 3 * B) // 2, -(A - 3 * B) // 2]
        for t in traces:
            r = p + 1 - t
            if r <= 19 or not is_prime(r):
                continue
            rem = 4 * p - t * t
            if rem % 3 != 0:
                continue
            f = math.isqrt(rem // 3)
            if 3 * f * f != rem or f % 3 != 0:
                continue
            # Find b giving this curve order r (with -4b a cube mod p so x^3 + 4b splits in F_p!)
            found_b = False
            for b in range(1, min(p, 150)):
                if pow(b, (p - 1) // 2, p) == 1 or pow(b, (p - 1) // 3, p) == 1:
                    continue
                if pow((-4 * b) % p, (p - 1) // 3, p) != 1:
                    continue
                P = None
                for x in range(1, 200):
                    y = tonelli_shanks((pow(x, 3, p) + b) % p, p)
                    if y is not None and y != 0:
                        P = (x, min(y, p - y))
                        break
                if P is None or ec_mul(r, P, 0, p) is not None:
                    continue
                # Find all 3 F_p-roots of x^3 + 4b = 0 (3 descending 3-isogenies!)
                roots = [x for x in range(1, p) if (pow(x, 3, p) + 4 * b) % p == 0]
                assert len(roots) == 3
                # Construct explicit Velu 3-isogeny for each root and verify
                for x0 in roots:
                    a_p, b_p, phi = velu_deg3_from_x0(b, x0, p)
                    j_p = j_invariant(a_p, b_p, p)
                    # Theorem: descending from j = 0 destroys mu_6 => j(E') not in {0, 1728}
                    assert j_p != 0 and j_p != (1728 % p)
                    # Verify exact homomorphism & prime-order preservation on <P>
                    P_img = phi(P)
                    assert P_img is not None
                    assert (P_img[1] * P_img[1] - (pow(P_img[0], 3, p) + a_p * P_img[0] + b_p)) % p == 0
                    assert ec_mul(r, P_img, a_p, p) is None
                    # Verify ECDLP transfer on 10 deterministic scalars
                    for n in (2, 3, 5, 7, 11, r // 2, r - 1):
                        Q = ec_mul(n, P, 0, p)
                        assert phi(Q) == ec_mul(n, P_img, a_p, p)
                descending_checks.append({
                    "p": p, "b": b, "r": r, "t": t, "f": f,
                    "v3_f": valuation(f, 3),
                    "num_descending_3isog": len(roots),
                    "j_neighbors": [j_invariant(*velu_deg3_from_x0(b, x0, p)[:2], p) for x0 in roots],
                })
                found_b = True
                break
            if found_b:
                break

    assert len(descending_checks) == 8
    total_descending_isogs = sum(d["num_descending_3isog"] for d in descending_checks)

    elapsed = round(time.time() - t0, 3)
    print(f"T-0487 j=0 Frobenius Conductor & Descending Automorphism-Loss Audit ({elapsed}s)")
    print(f"  secp256k1: v_2(f)={secp_vals[2]}, small primes <=97 dividing f: {secp_dividing}, explicit 256b desc 3-isog ok={secp256k1_desc_3isog_ok}")
    print(f"  Scale models audited (k=16..32): {len(scale_models)} (all v_2(f)=0)")
    for m in scale_models[:6]:
        k, c, p, b, r, t, f, _ = m
        divs = [ell for ell in small_primes if f % ell == 0]
        print(f"    k={k} p=2^{k}-{c} b={b} r={r} f={f} small_divs(f)={divs}")
    print(f"  Explicit descending Velu 3-isogenies verified: {total_descending_isogs} across {len(descending_checks)} curves (0 errors, 100% j(E') not in {{0,1728}})")

    out = {
        "ok": True,
        "secp256k1_v2_f": secp_vals[2],
        "secp256k1_v3_f": secp_vals[3],
        "secp256k1_v79_f": secp_vals[79],
        "secp256k1_small_divisors_count": len(secp_dividing),
        "secp256k1_desc_3isog_ok": secp256k1_desc_3isog_ok,
        "scale_models_audited": len(scale_models),
        "descending_curves_verified": len(descending_checks),
        "descending_3isogenies_verified": total_descending_isogs,
        "all_v2_f_zero": all(m[6] % 2 == 1 for m in scale_models) and (f256 % 2 == 1),
        "elapsed_s": elapsed,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
