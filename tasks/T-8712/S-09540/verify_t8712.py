#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8712 (ECDLP.R380.H2):
Cleared-denominator chord addition preservation and commutativity/
associativity over p in {1009, 2029} and secp256k1.

For curves y^2 = x^3 + a x + b, define dx=x2-x1, dy=y2-y1,
X3=dy^2-(x1+x2)dx^2, Y3=y1 dx^3 + dy(X3-x1 dx^2).  Checks:
  - Y3^2 = X3^3 + a X3 dx^4 + b dx^6 and normalized point
    (X3/dx^2, -Y3/dx^3) equals affine group addition P1+P2;
  - swapping P1,P2 preserves X3 and negates Y3;
  - commutativity on 250 pairs/curve and associativity on 250
    triples/curve, including 3 points from each curve pool.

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
SEED = 8712


def is_prime_small(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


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


def aff_add(A, Bp, p, a, b):
    if A is None:
        return Bp
    if Bp is None:
        return A
    x1, y1 = A
    x2, y2 = Bp
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def jac_dbl(X, Y, Z, p):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    # Jacobian doubling for a=0 only (secp256k1)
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


def cleared_chord(P1, P2, p, a, b):
    x1, y1 = P1
    x2, y2 = P2
    dx = (x2 - x1) % p
    dy = (y2 - y1) % p
    X3 = (dy * dy - (x1 + x2) * dx * dx) % p
    Y3 = (y1 * dx * dx % p * dx + dy * (X3 - x1 * dx * dx)) % p
    lhs = (Y3 * Y3) % p
    rhs = (pow(X3, 3, p) + a * X3 * pow(dx, 4, p)
           + b * pow(dx, 6, p)) % p
    curve_ok = (lhs == rhs)
    if dx == 0:
        return None, X3, Y3, curve_ok, False
    invdx = pow(dx, -1, p)
    xa = X3 * invdx % p * invdx % p
    ya = (-Y3) * (invdx ** 3 % p) % p
    return (xa, ya), X3, Y3, curve_ok, True


def check_curve(name, p, a, b, pool, cid, out):
    violations = 0
    rng = random.Random(SEED * 100 + cid)
    comm_ok = 0
    curve_ok = 0
    swap_ok = 0
    affine_match_ok = 0
    att = 0
    while comm_ok < TRIALS and att < 50000:
        att += 1
        P1 = pool[rng.randrange(len(pool))]
        P2 = pool[rng.randrange(len(pool))]
        if P1[0] == P2[0]:
            continue
        Q1, X3a, Y3a, c1, ok1 = cleared_chord(P1, P2, p, a, b)
        Q2, X3b, Y3b, c2, ok2 = cleared_chord(P2, P1, p, a, b)
        if not (ok1 and ok2):
            continue
        if c1 and c2:
            curve_ok += 1
        else:
            violations += 1
        if X3a == X3b and (Y3a + Y3b) % p == 0 and Q1 == Q2:
            swap_ok += 1
        else:
            violations += 1
        if Q1 == Q2:
            comm_ok += 1
        else:
            violations += 1
        if Q1 == aff_add(P1, P2, p, a, b) and on_curve(Q1, p, a, b):
            affine_match_ok += 1
        else:
            violations += 1

    assoc_ok = 0
    att = 0
    while assoc_ok < TRIALS and att < 100000:
        att += 1
        P1 = pool[rng.randrange(len(pool))]
        P2 = pool[rng.randrange(len(pool))]
        P3 = pool[rng.randrange(len(pool))]
        if P1[0] == P2[0] or P2[0] == P3[0] or P1[0] == P3[0]:
            continue
        P12, _, _, c12, ok12 = cleared_chord(P1, P2, p, a, b)
        P23, _, _, c23, ok23 = cleared_chord(P2, P3, p, a, b)
        if not (ok12 and ok23 and P12 is not None and P23 is not None):
            continue
        if P12[0] == P3[0] or P23[0] == P1[0]:
            continue
        L, _, _, cL, okL = cleared_chord(P12, P3, p, a, b)
        R, _, _, cR, okR = cleared_chord(P1, P23, p, a, b)
        if not (okL and okR and L is not None and R is not None):
            continue
        if L == R:
            assoc_ok += 1
        else:
            violations += 1
        if c12 and c23 and cL and cR:
            curve_ok += 1
        else:
            violations += 1

    out.update({
        f"{name}_p_hex": hex(p),
        f"{name}_a": a,
        f"{name}_b": b,
        f"{name}_comm_ok": comm_ok,
        f"{name}_swap_ok": swap_ok,
        f"{name}_affine_match_ok": affine_match_ok,
        f"{name}_assoc_ok": assoc_ok,
        f"{name}_curve_preservation_ok": curve_ok,
    })
    if not (comm_ok == TRIALS and swap_ok == TRIALS
            and affine_match_ok == TRIALS and assoc_ok == TRIALS):
        violations += 1
    return violations


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8712",
        "theorem": "ECDLP.R380.H2",
        "trials_per_curve": TRIALS,
        "seed": SEED,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    for cid, (p, a, b) in enumerate(SMALL):
        pts = enumerate_points(p, a, b)
        out[f"c{cid}_affine_points"] = len(pts)
        if not is_prime_small(p) or len(pts) == 0:
            violations += 1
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
    out.update({
        "total_commutative_pairs_ok": sum(
            out[f"{nm}_comm_ok"] for nm in ("c0", "c1", "secp256k1")),
        "total_swaps_ok": sum(
            out[f"{nm}_swap_ok"] for nm in ("c0", "c1", "secp256k1")),
        "total_associative_triples_ok": sum(
            out[f"{nm}_assoc_ok"] for nm in ("c0", "c1", "secp256k1")),
        "violations": violations,
        "ok": violations == 0,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8712 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
