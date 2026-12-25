#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8713 (ECDLP.R380.H3):
Tangent-line multiplicity-2 factorization and doubling preservation over
p in {1009, 2029} and secp256k1.

For y^2 = x^3 + a x + b, s=3x^2+a, d=2y, X2=s^2-2x d^2,
Y2=y d^3+s(X2-x d^2).  Checks on >=250 points per curve plus random t:
  - d^2(t^3+a t+b)-(y d+s(t-x))^2 = (t-x)^2(d^2 t-X2);
  - Y2^2 = X2^3 + a X2 d^4 + b d^6;
  - normalized tangent coordinates match actual affine doubling:
    X2/d^2 = x([2]P), -Y2/d^3 = y([2]P).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
SMALL = ((1009, 1, 6), (2029, 1, 6))
TRIALS = 250
SEED = 8713


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c0 = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c0, 1 << (m - i - 1), p)
        m = i
        c0 = b * b % p
        t = t * c0 % p
        r = r * b % p
    return r


def on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def enumerate_points(p, a, b):
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            pts.append((x, y))
            if y != 0:
                pts.append((x, p - y))
    return pts


def jac_dbl(X, Y, Z, p):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    A = X * X % p
    B = Y * Y % p
    C = B * B % p
    D = 2 * ((X + B) * (X + B) - A - C) % p
    E = 3 * A % p
    F = E * E % p
    X3 = (F - 2 * D) % p
    Y3 = (E * (D - X3) - 8 * C) % p
    Z3 = 2 * Y * Z % p
    return (X3, Y3, Z3)


def jac_madd(X, Y, Z, x2, y2, p):
    if Z == 0:
        return (x2, y2, 1)
    Z2 = Z * Z % p
    U2 = x2 * Z2 % p
    S2 = y2 * Z % p * Z2 % p
    H = (U2 - X) % p
    r = 2 * (S2 - Y) % p
    if H == 0:
        if r == 0:
            return jac_dbl(X, Y, Z, p)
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


def secp_scalar_mul(k, P):
    X, Y, Z = P[0], P[1], 1
    for bit in bin(k)[3:]:
        X, Y, Z = jac_dbl(X, Y, Z, SECP_P)
        if bit == "1":
            X, Y, Z = jac_madd(X, Y, Z, P[0], P[1], SECP_P)
    return jac_to_aff((X, Y, Z), SECP_P)


def aff_dbl(P, p, a):
    x, y = P
    lam = (3 * x * x + a) * pow((2 * y) % p, -1, p) % p
    x2 = (lam * lam - 2 * x) % p
    y2 = (lam * (x - x2) - y) % p
    return (x2, y2)


def check_curve(name, p, a, b, pool, cid, out):
    violations = 0
    rng = random.Random(SEED * 100 + cid)
    factor_ok = 0
    preserve_ok = 0
    normalized_ok = 0
    attempts = 0
    while factor_ok < TRIALS and attempts < 100000:
        attempts += 1
        P = pool[rng.randrange(len(pool))]
        x, y = P
        if y % p == 0:
            continue
        s = (3 * x * x + a) % p
        d = (2 * y) % p
        d2 = d * d % p
        d4 = d2 * d2 % p
        d6 = d4 * d2 % p
        X2 = (s * s - 2 * x * d2) % p
        Y2 = (y * d2 % p * d + s * (X2 - x * d2)) % p
        t = rng.randrange(p)
        lhs = (d2 * (pow(t, 3, p) + a * t + b) % p
               - (y * d + s * (t - x)) ** 2) % p
        rhs = ((t - x) ** 2 * (d2 * t - X2)) % p
        if lhs == rhs:
            factor_ok += 1
        else:
            violations += 1
        lhs2 = (Y2 * Y2) % p
        rhs2 = (pow(X2, 3, p) + a * X2 * d4 + b * d6) % p
        if lhs2 == rhs2:
            preserve_ok += 1
        else:
            violations += 1
        invd = pow(d, -1, p)
        xa = X2 * invd % p * invd % p
        ya = (-Y2) * (invd ** 3 % p) % p
        D2 = aff_dbl(P, p, a)
        if (xa, ya) == D2 and on_curve(D2, p, a, b):
            normalized_ok += 1
        else:
            violations += 1
    out.update({
        f"{name}_p_hex": hex(p),
        f"{name}_a": a,
        f"{name}_b": b,
        f"{name}_factorization_ok": factor_ok,
        f"{name}_preservation_ok": preserve_ok,
        f"{name}_normalized_doubling_ok": normalized_ok,
    })
    if not (factor_ok == TRIALS and preserve_ok == TRIALS
            and normalized_ok == TRIALS):
        violations += 1
    return violations


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8713",
        "theorem": "ECDLP.R380.H3",
        "trials_per_curve": TRIALS,
        "seed": SEED,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    for cid, (p, a, b) in enumerate(SMALL):
        pts = enumerate_points(p, a, b)
        out[f"c{cid}_affine_points"] = len(pts)
        violations += check_curve(f"c{cid}", p, a, b, pts, cid, out)
    rng = random.Random(SEED * 1000 + 99)
    pool = []
    while len(pool) < 50:
        k = rng.randrange(1, SECP_N)
        P = secp_scalar_mul(k, SECP_G)
        if P is not None and on_curve(P, SECP_P, 0, 7):
            pool.append(P)
    violations += check_curve("secp256k1", SECP_P, 0, 7, pool, 2, out)
    out["secp256k1_pool_points"] = len(pool)
    names = ("c0", "c1", "secp256k1")
    out.update({
        "total_factorizations_ok": sum(out[f"{nm}_factorization_ok"] for nm in names),
        "total_preservations_ok": sum(out[f"{nm}_preservation_ok"] for nm in names),
        "total_normalized_doublings_ok": sum(
            out[f"{nm}_normalized_doubling_ok"] for nm in names),
        "violations": violations,
        "ok": violations == 0,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8713 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
