#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8721:
Discrete-log chameleon hash CH_Y(m,r) = H(m)*G + r*Y on exact
secp256k1 (y^2=x^3+7), with SHA-256 hash-to-scalar H(m) = SHA256(...) mod n.

Across 100 random keypairs Y=x*G and message pairs (m1,m2):
  (a) Adapt computes r2 = r1 + (H(m1)-H(m2))/x mod n and verifies
      CH(m2,r2) = CH(m1,r1) exactly;
  (b) ExtractTrapdoor recovers x_ext = (H(m1)-H(m2))/(r2-r1) mod n,
      verifies x_ext = x and [x_ext]G = Y;
  (c) 10,000 random (m2,r2) blind guesses without x across 10 fixed
      target commitments produce 0 collisions.

Uses Jacobian-affine secp256k1 arithmetic for adapt/extract and fixed-base
4-bit window tables (G,Y) for the 10,000 blind point evaluations, with a
direct scalar-multiplication self-check of the tables.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import hashlib
import json
import random
import sys
import time

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
TRIALS = 100
BLIND_TARGETS = 10
BLIND_PER_TARGET = 1000
BLIND_TOTAL = BLIND_TARGETS * BLIND_PER_TARGET


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + 7)) % P == 0


def aff_add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    x1, y1 = A
    x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_neg(A):
    if A is None:
        return None
    return (A[0], (-A[1]) % P)


def jac_dbl(X, Y, Z):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    A = X * X % P
    B = Y * Y % P
    C = B * B % P
    D = 2 * ((X + B) * (X + B) - A - C) % P
    E = 3 * A % P
    F = E * E % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = 2 * Y * Z % P
    return (X3, Y3, Z3)


def jac_madd(X, Y, Z, x2, y2):
    if Z == 0:
        return (x2, y2, 1)
    Z2 = Z * Z % P
    U2 = x2 * Z2 % P
    S2 = y2 * Z % P * Z2 % P
    H = (U2 - X) % P
    r = 2 * (S2 - Y) % P
    if H == 0:
        if r == 0:
            return jac_dbl(X, Y, Z)
        return (0, 1, 0)
    HH = H * H % P
    I = 4 * HH % P
    J = H * I % P
    V = X * I % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * Y * J) % P
    Z3 = ((Z + H) * (Z + H) - Z2 - HH) % P
    return (X3, Y3, Z3)


def jac_to_aff(Q):
    X, Y, Z = Q
    if Z == 0:
        return None
    inv = pow(Z, -1, P)
    inv2 = inv * inv % P
    inv3 = inv2 * inv % P
    return (X * inv2 % P, Y * inv3 % P)


def jac_scalar_mul(k, pt):
    if k < 0:
        return jac_to_aff(jac_scalar_mul(-k, aff_neg(pt)))
    if k == 0 or pt is None:
        return None
    X, Y, Z = pt[0], pt[1], 1
    bits = bin(k)[3:]
    for bit in bits:
        X, Y, Z = jac_dbl(X, Y, Z)
        if bit == "1":
            X, Y, Z = jac_madd(X, Y, Z, pt[0], pt[1])
    return jac_to_aff((X, Y, Z))


def hash_scalar(msg):
    return int.from_bytes(
        hashlib.sha256(b"T8721-CH-v1|" + msg).digest(), "big"
    ) % N


def chameleon_hash(msg, r_coin, Y):
    h = hash_scalar(msg)
    hG = jac_scalar_mul(h, G)
    rY = jac_scalar_mul(r_coin, Y)
    return aff_add(hG, rY)


def build_window_tables(Y):
    """64 tables; table[i][d1*16+d2] = (d1*16^i)G + (d2*16^i)Y affine."""
    tables = []
    Gi = G
    Yi = Y
    for _ in range(64):
        gm = [None] * 16
        ym = [None] * 16
        gm[1] = Gi
        ym[1] = Yi
        for j in range(2, 16):
            gm[j] = aff_add(gm[j - 1], Gi)
            ym[j] = aff_add(ym[j - 1], Yi)
        tbl = [None] * 256
        for d1 in range(16):
            for d2 in range(16):
                if d1 == 0 and d2 == 0:
                    continue
                if d1 == 0:
                    tbl[d2] = ym[d2]
                elif d2 == 0:
                    tbl[d1 * 16] = gm[d1]
                else:
                    tbl[d1 * 16 + d2] = aff_add(gm[d1], ym[d2])
        tables.append(tbl)
        for _ in range(4):
            Gi = aff_add(Gi, Gi)
            Yi = aff_add(Yi, Yi)
    return tables


def table_eval(tables, h, r):
    X, Y, Z = 0, 1, 0
    for i in range(64):
        d1 = (h >> (4 * i)) & 15
        d2 = (r >> (4 * i)) & 15
        if d1 or d2:
            pt = tables[i][d1 * 16 + d2]
            X, Y, Z = jac_madd(X, Y, Z, pt[0], pt[1])
    return jac_to_aff((X, Y, Z))


def main():
    t0 = time.perf_counter()
    violations = 0
    g_on = on_curve(G)
    g_order = (
        jac_scalar_mul(N, G) is None
        and jac_scalar_mul(N - 1, G) == aff_neg(G)
    )
    if not (g_on and g_order):
        violations += 1

    rng = random.Random(8721)
    adapt_ok = 0
    extract_ok = 0
    xG_ok = 0
    h_distinct_ok = 0
    blind_collisions = 0
    blind_guesses = 0
    blind_targets_done = 0
    table_selfcheck_ok = 0
    table_selfcheck_total = 0
    stored_targets = []

    for i in range(TRIALS):
        x = rng.randrange(1, N)
        Y = jac_scalar_mul(x, G)
        if Y is None or not on_curve(Y):
            violations += 1
            continue
        if i < BLIND_TARGETS:
            stored_targets.append(Y)

        m1 = f"T8721-adopt-m1-{i:03d}-{rng.getrandbits(32):08x}".encode("ascii")
        m2 = f"T8721-adopt-m2-{i:03d}-{rng.getrandbits(32):08x}".encode("ascii")
        h1 = hash_scalar(m1)
        h2 = hash_scalar(m2)
        if h1 != h2:
            h_distinct_ok += 1
        r1 = rng.randrange(1, N)
        C = chameleon_hash(m1, r1, Y)
        # Adapt using trapdoor x.
        r2 = (r1 + (h1 - h2) * pow(x, -1, N)) % N
        C2 = chameleon_hash(m2, r2, Y)
        if C2 == C and C is not None and on_curve(C2):
            adapt_ok += 1
        else:
            violations += 1
        # Extract trapdoor from the collision (m1,r1),(m2,r2).
        den = (r2 - r1) % N
        if den != 0:
            x_ext = (h1 - h2) * pow(den, -1, N) % N
            if x_ext == x:
                extract_ok += 1
            else:
                violations += 1
            if jac_scalar_mul(x_ext, G) == Y:
                xG_ok += 1
            else:
                violations += 1
        else:
            violations += 1

    # Blind guesses without trapdoor against the first 10 target commitments.
    for t_idx, Y in enumerate(stored_targets):
        # Recompute this trial's commitment deterministically? Instead create
        # a fresh deterministic commitment for this target from stored Y:
        r_t = 1000003 + t_idx
        m_t = f"T8721-blind-target-{t_idx:02d}".encode("ascii")
        C_t = chameleon_hash(m_t, r_t, Y)
        tables = build_window_tables(Y)
        # Self-check tables against direct scalar multiplication on 2 pairs.
        for sc in range(2):
            h_chk = rng.randrange(1, N)
            r_chk = rng.randrange(1, N)
            direct = aff_add(jac_scalar_mul(h_chk, G),
                             jac_scalar_mul(r_chk, Y))
            via_tbl = table_eval(tables, h_chk, r_chk)
            table_selfcheck_total += 1
            if direct == via_tbl:
                table_selfcheck_ok += 1
            else:
                violations += 1
        for j in range(BLIND_PER_TARGET):
            m_b = f"T8721-blind-msg-{t_idx:02d}-{j:04d}".encode("ascii")
            r_b = rng.randrange(1, N)
            h_b = hash_scalar(m_b)
            C_b = table_eval(tables, h_b, r_b)
            blind_guesses += 1
            if C_b == C_t:
                blind_collisions += 1
        blind_targets_done += 1

    ok = (
        violations == 0
        and adapt_ok == TRIALS
        and extract_ok == TRIALS
        and xG_ok == TRIALS
        and h_distinct_ok == TRIALS
        and blind_guesses == BLIND_TOTAL
        and blind_collisions == 0
        and blind_targets_done == BLIND_TARGETS
        and table_selfcheck_ok == table_selfcheck_total
        and table_selfcheck_total > 0
    )
    out = {
        "task": "T-8721",
        "curve": "secp256k1",
        "trials": TRIALS,
        "g_on_curve_ok": g_on,
        "g_order_unreduced_ok": g_order,
        "adapt_collision_ok": adapt_ok,
        "extract_trapdoor_ok": extract_ok,
        "extract_xG_eq_Y_ok": xG_ok,
        "hash_distinct_ok": h_distinct_ok,
        "blind_targets": blind_targets_done,
        "blind_guesses_total": blind_guesses,
        "blind_collisions": blind_collisions,
        "table_selfchecks_ok": table_selfcheck_ok,
        "table_selfchecks_total": table_selfcheck_total,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8721 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
