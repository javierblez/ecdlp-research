#!/usr/bin/env python3
"""Deterministic finite-field companion verifier for T-9727 (Wave R983 Step 3).

Certifies exact affine chord-addition equivariance, tangent-doubling equivariance,
slope scaling lambda(psi_u P, psi_u Q) = u * lambda(P, Q), OnE0(u^6 b) soundness,
inverse homomorphism roundtrip, and unreduced scalar homomorphism psi_u([k]P) = [k]psi_u(P)
across secp256k1 and 5 certified prime-order j = 0 CM curves. Pure stdlib, SEED = 9727.
"""
import json
import random
import sys
import time

SEED = 9727

CURVES = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7,
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141),
    ("E_12043", 12043, 5, 11827),
    ("E_4003", 4003, 2, 4111),
    ("E_8011", 8011, 14, 8191),
    ("E_65521", 65521, 17, 65353),
    ("E_1048573", 1048573, 2, 1049791),
]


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


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def on_e0(b: int, P, p: int) -> bool:
    x, y = P
    return (y * y - (pow(x, 3, p) + b)) % p == 0


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    """Exact double-and-add without any k %= r reduction."""
    assert k >= 0
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def sample_point(rng: random.Random, p: int, b: int):
    while True:
        x = rng.randrange(1, p)
        y = sqrt_mod((pow(x, 3, p) + b) % p, p)
        if y is not None and y != 0:
            return (x, y)


def scale_pt(u: int, P, p: int):
    if P is None:
        return None
    u2 = (u * u) % p
    u3 = (u2 * u) % p
    return ((u2 * P[0]) % p, (u3 * P[1]) % p)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    order_checks = 0
    chord_checks = 0
    dbl_checks = 0
    scalar_hom_checks = 0

    for name, p, b, r in CURVES:
        if not (is_prime(p) and is_prime(r)):
            violations += 1
            continue
        G = sample_point(rng, p, b)
        if ec_mul(r, G, p) is not None:
            violations += 1
        order_checks += 1

        for _ in range(8):
            u = rng.randrange(1, p)
            u_inv = pow(u, -1, p)
            b_u = (pow(u, 6, p) * b) % p

            # Distinct-point chord addition checks (H3 + slope + OnE0 + inv roundtrip)
            for _ in range(15):
                P = sample_point(rng, p, b)
                Q = sample_point(rng, p, b)
                while Q[0] == P[0]:
                    Q = sample_point(rng, p, b)
                Pu = scale_pt(u, P, p)
                Qu = scale_pt(u, Q, p)

                lam = ((Q[1] - P[1]) * pow((Q[0] - P[0]) % p, -1, p)) % p
                lam_u = ((Qu[1] - Pu[1]) * pow((Qu[0] - Pu[0]) % p, -1, p)) % p
                if lam_u != (u * lam) % p:
                    violations += 1

                S = ec_add(P, Q, p)
                Su = ec_add(Pu, Qu, p)
                if Su != scale_pt(u, S, p):
                    violations += 1
                if not on_e0(b, S, p) or not on_e0(b_u, Su, p):
                    violations += 1
                if scale_pt(u_inv, Su, p) != S:
                    violations += 1
                chord_checks += 5

            # Tangent doubling checks
            for _ in range(10):
                P = sample_point(rng, p, b)
                Pu = scale_pt(u, P, p)
                lam_d = (3 * P[0] * P[0] * pow((2 * P[1]) % p, -1, p)) % p
                lam_du = (3 * Pu[0] * Pu[0] * pow((2 * Pu[1]) % p, -1, p)) % p
                if lam_du != (u * lam_d) % p:
                    violations += 1
                D = ec_add(P, P, p)
                Du = ec_add(Pu, Pu, p)
                if Du != scale_pt(u, D, p) or not on_e0(b_u, Du, p):
                    violations += 1
                dbl_checks += 3

            # Full scalar homomorphism check: psi_u([k]P) == [k]psi_u(P)
            P = sample_point(rng, p, b)
            Pu = scale_pt(u, P, p)
            k = rng.randrange(2, min(r, 1 << 40))
            if ec_mul(k, Pu, p) != scale_pt(u, ec_mul(k, P, p), p):
                violations += 1
            if ec_mul(r, Pu, p) is not None:
                violations += 1
            scalar_hom_checks += 2

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9727_sextic_chord] elapsed={elapsed:.3f}s\n")

    res = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_tested": len(CURVES),
        "curve_order_checks": order_checks,
        "chord_equiv_checks": chord_checks,
        "dbl_equiv_checks": dbl_checks,
        "scalar_hom_checks": scalar_hom_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))
    sys.exit(0 if violations == 0 else 1)


if __name__ == "__main__":
    main()
