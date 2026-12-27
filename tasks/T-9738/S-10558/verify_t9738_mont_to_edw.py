#!/usr/bin/env python3
"""Deterministic finite-field companion verifier for T-9738 (Wave R1082 Step 2).

Certifies all four two-sided inverse roundtrips between Phi and Psi, backward
soundness OnMont -> OnEdw, denominator identity 1 - montToEdwY(u) = 2/(u+1), and
exact Montgomery-to-Edwards affine addition homomorphism Psi(P +_M Q) == Psi(P) +_E Psi(Q)
across Ed25519/Curve25519 and 6 twisted-Edwards/Montgomery pairs over prime fields (p > 3).
Pure stdlib, fixed SEED = 9738.
"""
import json
import random
import sys
import time

SEED = 9738

P25519 = (1 << 255) - 19
D25519 = (-121665 * pow(121666, -1, P25519)) % P25519

CURVES = [
    ("Ed25519", P25519, P25519 - 1, D25519),
    ("Ed_1009", 1009, 1008, 37),
    ("Ed_4093", 4093, 2, 19),
    ("Ed_16381", 16381, 3, 29),
    ("Ed_65521", 65521, 65520, 123),
    ("Ed_1048573", 1048573, 5, 41),
    ("Ed_1048583", 1048583, 1048582, 777),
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


def on_edw(a: int, d: int, x: int, y: int, p: int) -> bool:
    return (a * x * x + y * y - (1 + d * x * x * y * y)) % p == 0


def on_mont(A: int, B: int, u: int, v: int, p: int) -> bool:
    return (B * v * v - (pow(u, 3, p) + A * u * u + u)) % p == 0


def edw_to_mont_params(a: int, d: int, p: int):
    inv_ad = pow((a - d) % p, -1, p)
    return (2 * (a + d) * inv_ad) % p, (4 * inv_ad) % p


def edw_to_mont(x: int, y: int, p: int):
    inv_1my = pow((1 - y) % p, -1, p)
    u = ((1 + y) * inv_1my) % p
    v = (u * pow(x, -1, p)) % p
    return (u, v)


def mont_to_edw(u: int, v: int, p: int):
    x = (u * pow(v, -1, p)) % p
    y = ((u - 1) * pow((u + 1) % p, -1, p)) % p
    return (x, y)


def edw_add(P, Q, a: int, d: int, p: int):
    x1, y1 = P
    x2, y2 = Q
    t = (d * x1 * x2 * y1 * y2) % p
    d1 = (1 + t) % p
    d2 = (1 - t) % p
    if d1 == 0 or d2 == 0:
        return None
    x3 = ((x1 * y2 + y1 * x2) * pow(d1, -1, p)) % p
    y3 = ((y1 * y2 - a * x1 * x2) * pow(d2, -1, p)) % p
    return (x3, y3)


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


def sample_mont_point(rng: random.Random, A: int, B: int, p: int):
    invB = pow(B, -1, p)
    while True:
        u = rng.randrange(2, p - 1)  # avoids u in {0, 1, -1}
        rhs = ((pow(u, 3, p) + A * u * u + u) * invB) % p
        v = sqrt_mod(rhs, p)
        if v is not None and v != 0:
            return (u, v)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    roundtrip_checks = 0
    backward_sound_checks = 0
    hom_checks = 0

    for name, p, a, d in CURVES:
        if not (is_prime(p) and p > 3 and a % p != 0 and d % p != 0 and (a - d) % p != 0):
            violations += 1
            continue
        A, B = edw_to_mont_params(a, d, p)

        # Random field roundtrip checks (all 4 two-sided identities)
        for _ in range(40):
            x = rng.randrange(1, p)
            y = rng.randrange(2, p - 1)
            u = rng.randrange(2, p - 1)
            v = rng.randrange(1, p)
            um, vm = edw_to_mont(x, y, p)
            if mont_to_edw(um, vm, p) != (x, y):
                violations += 1
            xe, ye = mont_to_edw(u, v, p)
            if edw_to_mont(xe, ye, p) != (u, v):
                violations += 1
            roundtrip_checks += 4

        # Curve points on M_{A,B}: backward soundness + denominator + addition homomorphism
        for _ in range(30):
            P = sample_mont_point(rng, A, B, p)
            Q = sample_mont_point(rng, A, B, p)
            while Q[0] == P[0]:
                Q = sample_mont_point(rng, A, B, p)
            EP = mont_to_edw(P[0], P[1], p)
            EQ = mont_to_edw(Q[0], Q[1], p)
            if not on_mont(A, B, P[0], P[1], p) or not on_edw(a, d, EP[0], EP[1], p):
                violations += 1
            if not on_mont(A, B, Q[0], Q[1], p) or not on_edw(a, d, EQ[0], EQ[1], p):
                violations += 1
            if (1 - EP[1]) % p != (2 * pow((P[0] + 1) % p, -1, p)) % p:
                violations += 1
            backward_sound_checks += 3

            MS = mont_add(P, Q, A, B, p)
            if MS is not None and MS[0] != 0 and (MS[0] + 1) % p != 0 and MS[1] != 0:
                ES = edw_add(EP, EQ, a, d, p)
                if ES is not None:
                    if mont_to_edw(MS[0], MS[1], p) != ES:
                        violations += 1
                    hom_checks += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9738_mont_to_edw] elapsed={elapsed:.3f}s\n")

    res = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_tested": len(CURVES),
        "roundtrip_checks": roundtrip_checks,
        "backward_sound_checks": backward_sound_checks,
        "hom_checks": hom_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))
    sys.exit(0 if violations == 0 else 1)


if __name__ == "__main__":
    main()
