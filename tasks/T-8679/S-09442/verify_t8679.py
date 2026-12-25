#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8679:
Exponential ElGamal additive homomorphic encryption on exact secp256k1.

Enc(m; r) = (C1 = r*G, C2 = m*G + r*Y) with Y = x*G and r in [1, n-1].
Decryption computes M = C2 - x*C1 = m*G and solves m in [0, 2^20-1]
using a precomputed B = 2^10-entry baby-step giant-step table.

Across 50 deterministic keypairs and 200 plaintext pairs (m1,m2) with
m1+m2 < 2^20 verify:
  (a) 100% exact homomorphic sum decryption;
  (b) 100% exact scalar-multiple decryption (50 cases, c*m < 2^20);
  (c) ciphertext rerandomization changes both ciphertext components and
      decrypts to the same m.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
NEG_G = (GX, (-GY) % P)
B = 1 << 10
MAX_M = (1 << 20) - 1
KEYPAIRS = 50
SUM_PAIRS = 200
SCALAR_MULT_CASES = 50


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + 7)) % P == 0


def aff_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_neg(P1):
    if P1 is None:
        return None
    return (P1[0], (-P1[1]) % P)


def jac_dbl(X1, Y1, Z1):
    if Z1 == 0 or Y1 == 0:
        return (0, 1, 0)
    A = (X1 * X1) % P
    Bv = (Y1 * Y1) % P
    C = (Bv * Bv) % P
    D = (2 * (((X1 + Bv) % P) * ((X1 + Bv) % P) - A - C)) % P
    E = (3 * A) % P
    F = (E * E) % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_add(P1, P2):
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    if Z1 == 0:
        return P2
    if Z2 == 0:
        return P1
    Z1Z1 = (Z1 * Z1) % P
    Z2Z2 = (Z2 * Z2) % P
    U1 = (X1 * Z2Z2) % P
    U2 = (X2 * Z1Z1) % P
    S1 = (Y1 * Z2 % P) * Z2Z2 % P
    S2 = (Y2 * Z1 % P) * Z1Z1 % P
    if U1 == U2:
        if S1 != S2:
            return (0, 1, 0)
        return jac_dbl(X1, Y1, Z1)
    H = (U2 - U1) % P
    I = (2 * H) % P
    I = (I * I) % P
    J = (H * I) % P
    r = (2 * (S2 - S1)) % P
    V = (U1 * I) % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * S1 * J) % P
    Z3 = (((Z1 + Z2) % P) * ((Z1 + Z2) % P) - Z1Z1 - Z2Z2) % P
    Z3 = (Z3 * H) % P
    return (X3, Y3, Z3)


def jac_to_aff(Q):
    X, Y, Z = Q
    if Z == 0:
        return None
    zi = pow(Z, -1, P)
    zi2 = (zi * zi) % P
    zi3 = (zi2 * zi) % P
    return ((X * zi2) % P, (Y * zi3) % P)


def scalar_mul_unreduced(k, pt):
    if k < 0:
        pt = aff_neg(pt)
        k = -k
    if pt is None or k == 0:
        return None
    X, Y, Z = pt[0], pt[1], 1
    R = (0, 1, 0)
    n = k
    while n > 0:
        if n & 1:
            R = jac_add(R, (X, Y, Z))
        X, Y, Z = jac_dbl(X, Y, Z)
        n >>= 1
    return jac_to_aff(R)


def encrypt(m, r, Y):
    C1 = scalar_mul_unreduced(r, G)
    C2 = aff_add(scalar_mul_unreduced(m, G), scalar_mul_unreduced(r, Y))
    return (C1, C2)


def decrypt(C, x, table, step, neg_step):
    C1, C2 = C
    M = aff_add(C2, aff_neg(scalar_mul_unreduced(x, C1)))
    # BSGS: M = m*G, m = i*B + j, table[j] = j*G, step = B*G
    gamma = M
    for i in range(B + 1):
        if gamma in table:
            m = i * B + table[gamma]
            if m <= MAX_M and scalar_mul_unreduced(m, G) == M:
                return m
        gamma = aff_add(gamma, neg_step)
    return None


def main():
    t0 = time.perf_counter()
    violations = 0
    g_ok = on_curve(G)
    order_ok = (
        scalar_mul_unreduced(N, G) is None
        and scalar_mul_unreduced(N - 1, G) == NEG_G
    )
    if not (g_ok and order_ok):
        violations += 1

    # Build 2^10-entry BSGS table j*G (j = 0..B-1) and step B*G.
    table = {}
    cur = None
    for j in range(B):
        if cur not in table:
            table[cur] = j
        cur = aff_add(cur, G)
    step = cur  # B*G
    neg_step = aff_neg(step)

    rng = random.Random(86790026)

    # 50 deterministic keypairs
    keypairs = []
    keypair_y_ok = 0
    for _ in range(KEYPAIRS):
        x = rng.randrange(1, N)
        Y = scalar_mul_unreduced(x, G)
        if Y is not None and on_curve(Y) and scalar_mul_unreduced(N, Y) is None:
            keypair_y_ok += 1
        keypairs.append((x, Y))

    # 200 plaintext pairs with m1 + m2 < 2^20
    sum_ok = 0
    sum_total = SUM_PAIRS
    rerand_ok = 0
    rerand_both_changed = 0
    rerand_total = 0
    for idx in range(SUM_PAIRS):
        x, Y = keypairs[idx % KEYPAIRS]
        m1 = rng.randrange(0, 1 << 19)
        m2 = rng.randrange(0, (1 << 20) - m1)
        r1 = rng.randrange(1, N)
        r2 = rng.randrange(1, N)
        C1 = encrypt(m1, r1, Y)
        C2 = encrypt(m2, r2, Y)
        # Ciphertext addition: (C1_1+C1_2, C2_1+C2_2)
        Csum = (aff_add(C1[0], C2[0]), aff_add(C1[1], C2[1]))
        msum = decrypt(Csum, x, table, step, neg_step)
        if msum == m1 + m2:
            sum_ok += 1
        else:
            violations += 1

        # Rerandomization on a fresh ciphertext of m1
        rr = rng.randrange(1, N)
        Ca = encrypt(m1, r1, Y)
        Cr = (
            aff_add(Ca[0], scalar_mul_unreduced(rr, G)),
            aff_add(Ca[1], scalar_mul_unreduced(rr, Y)),
        )
        m_rr = decrypt(Cr, x, table, step, neg_step)
        rerand_total += 1
        if Cr[0] != Ca[0] and Cr[1] != Ca[1]:
            rerand_both_changed += 1
        if m_rr == m1 and Cr != Ca:
            rerand_ok += 1
        else:
            violations += 1

    # 50 scalar-multiple cases: choose m, c with c*m <= 2^20 - 1
    scalar_ok = 0
    for idx in range(SCALAR_MULT_CASES):
        x, Y = keypairs[idx % KEYPAIRS]
        max_m = (MAX_M) // 1023
        m = rng.randrange(0, max_m + 1)
        c = rng.randrange(1, 1024)
        prod = c * m
        if prod > MAX_M:
            violations += 1
            continue
        r = rng.randrange(1, N)
        C = encrypt(m, r, Y)
        Cs = (scalar_mul_unreduced(c, C[0]), scalar_mul_unreduced(c, C[1]))
        ms = decrypt(Cs, x, table, step, neg_step)
        if ms == prod:
            scalar_ok += 1
        else:
            violations += 1

    out = {
        "task": "T-8679",
        "curve": "secp256k1",
        "bsgs_B": B,
        "bsgs_table_entries": len(table),
        "message_bound": MAX_M,
        "keypairs": KEYPAIRS,
        "keypair_y_ok": keypair_y_ok,
        "g_on_curve_ok": 1 if g_ok else 0,
        "g_order_unreduced_ok": 1 if order_ok else 0,
        "homomorphic_sum_total": sum_total,
        "homomorphic_sum_exact_ok": sum_ok,
        "scalar_mult_total": SCALAR_MULT_CASES,
        "scalar_mult_exact_ok": scalar_ok,
        "rerandomization_total": rerand_total,
        "rerandomization_same_m_ok": rerand_ok,
        "rerandomization_both_components_changed_ok": rerand_both_changed,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and g_ok and order_ok
            and keypair_y_ok == KEYPAIRS
            and sum_ok == sum_total
            and scalar_ok == SCALAR_MULT_CASES
            and rerand_ok == rerand_total
            and rerand_both_changed == rerand_total
        ),
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8679 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
