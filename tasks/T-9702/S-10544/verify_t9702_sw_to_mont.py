#!/usr/bin/env python3
"""Deterministic finite-field companion verifier for T-9702 (Wave R1080 Step 2).

Certifies all four two-sided inverse roundtrips, backward soundness OnSW -> OnMont,
negation equivariance, 2-torsion roundtrip (A/(3B), 0) -> (0, 0), and affine
chord-addition homomorphism Psi(P + Q) == Psi(P) + Psi(Q) across Curve25519,
Curve448, and 5 Montgomery curves over prime fields (p > 3). Pure stdlib, SEED = 9702.
"""
import json
import random
import sys
import time

SEED = 9702

# (name, p, A, B) with p prime > 3, B != 0, A^2 != 4 (mod p)
CURVES = [
    ("Curve25519", (1 << 255) - 19, 486662, 1),
    ("Curve448", (1 << 448) - (1 << 224) - 1, 156326, 1),
    ("M_1009_B3", 1009, 14, 3),
    ("M_4093_B7", 4093, 22, 7),
    ("M_16381_B5", 16381, 46, 5),
    ("M_65521_B11", 65521, 102, 11),
    ("M_1048573_B19", 1048573, 502, 19),
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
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
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def sw_params(A: int, B: int, p: int):
    inv3 = pow(3, -1, p)
    invB = pow(B, -1, p)
    swA = ((3 - A * A) * inv3 * invB * invB) % p
    swB = ((2 * pow(A, 3, p) - 9 * A) * pow(27, -1, p) * pow(invB, 3, p)) % p
    return swA, swB


def mont_to_sw(A: int, B: int, x: int, y: int, p: int):
    inv3B = pow((3 * B) % p, -1, p)
    invB = pow(B, -1, p)
    return (((3 * x + A) * inv3B) % p, (y * invB) % p)


def sw_to_mont(A: int, B: int, u: int, v: int, p: int):
    inv3 = pow(3, -1, p)
    return ((B * u - A * inv3) % p, (B * v) % p)


def on_mont(A: int, B: int, x: int, y: int, p: int) -> bool:
    return (B * y * y - (pow(x, 3, p) + A * x * x + x)) % p == 0


def on_sw(a: int, b: int, u: int, v: int, p: int) -> bool:
    return (v * v - (pow(u, 3, p) + a * u + b)) % p == 0


def sw_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    u1, v1 = P
    u2, v2 = Q
    if u1 == u2:
        if (v1 + v2) % p == 0:
            return None
        lam = ((3 * u1 * u1 + a) * pow((2 * v1) % p, -1, p)) % p
    else:
        lam = ((v2 - v1) * pow((u2 - u1) % p, -1, p)) % p
    u3 = (lam * lam - u1 - u2) % p
    v3 = (lam * (u1 - u3) - v1) % p
    return (u3, v3)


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


def sample_sw_point(rng: random.Random, a: int, b: int, p: int):
    while True:
        u = rng.randrange(1, p)
        v = sqrt_mod((pow(u, 3, p) + a * u + b) % p, p)
        if v is not None and v != 0:
            return (u, v)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    roundtrip_checks = 0
    backward_sound_checks = 0
    twotorsion_checks = 0
    hom_checks = 0

    for name, p, A, B in CURVES:
        if not (is_prime(p) and p > 3 and B % p != 0 and (A * A - 4) % p != 0):
            violations += 1
            continue
        a, b = sw_params(A, B, p)

        # 2-torsion point check: (A/(3B), 0) -> (0, 0)
        u0 = (A * pow((3 * B) % p, -1, p)) % p
        if not on_sw(a, b, u0, 0, p):
            violations += 1
        x0, y0 = sw_to_mont(A, B, u0, 0, p)
        if (x0, y0) != (0, 0) or not on_mont(A, B, x0, y0, p):
            violations += 1
        twotorsion_checks += 2

        # Random field roundtrip checks (4 identities per sample)
        for _ in range(40):
            x = rng.randrange(0, p)
            y = rng.randrange(0, p)
            u = rng.randrange(0, p)
            v = rng.randrange(0, p)
            ux, vy = mont_to_sw(A, B, x, y, p)
            if sw_to_mont(A, B, ux, vy, p) != (x, y):
                violations += 1
            xu, yv = sw_to_mont(A, B, u, v, p)
            if mont_to_sw(A, B, xu, yv, p) != (u, v):
                violations += 1
            roundtrip_checks += 4

        # Curve points: backward soundness, negation equivariance, and chord addition homomorphism
        for _ in range(30):
            P = sample_sw_point(rng, a, b, p)
            Q = sample_sw_point(rng, a, b, p)
            while Q[0] == P[0]:
                Q = sample_sw_point(rng, a, b, p)
            MP = sw_to_mont(A, B, P[0], P[1], p)
            MQ = sw_to_mont(A, B, Q[0], Q[1], p)
            if not on_mont(A, B, MP[0], MP[1], p) or not on_mont(A, B, MQ[0], MQ[1], p):
                violations += 1
            if sw_to_mont(A, B, P[0], (-P[1]) % p, p) != (MP[0], (-MP[1]) % p):
                violations += 1
            backward_sound_checks += 3

            S = sw_add(P, Q, a, p)
            MS = mont_add(MP, MQ, A, B, p)
            if S is not None:
                if sw_to_mont(A, B, S[0], S[1], p) != MS:
                    violations += 1
                hom_checks += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9702_sw_to_mont] elapsed={elapsed:.3f}s\n")

    res = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_tested": len(CURVES),
        "roundtrip_checks": roundtrip_checks,
        "backward_sound_checks": backward_sound_checks,
        "twotorsion_checks": twotorsion_checks,
        "hom_checks": hom_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))
    sys.exit(0 if violations == 0 else 1)


if __name__ == "__main__":
    main()
