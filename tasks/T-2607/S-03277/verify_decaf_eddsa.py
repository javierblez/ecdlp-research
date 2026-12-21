#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for DecafRistrettoAndEdDSA (Library #62)."""
import json
import random
import time

# Ed25519 prime field p = 2^255 - 19 and subgroup order l
P = (1 << 255) - 19
L = (1 << 252) + 27742317777372353535851937790883648493
D = (-121665 * pow(121666, -1, P)) % P
# sqrt(-1) mod p (p = 5 mod 8 => 2^((p-1)/4) mod p)
I = pow(2, (P - 1) // 4, P)
assert (I * I) % P == P - 1

# Standard Ed25519 base point B
BY = (4 * pow(5, -1, P)) % P
BX_SQ = ((BY * BY - 1) * pow(D * BY * BY + 1, -1, P)) % P
BX = pow(BX_SQ, (P + 3) // 8, P)
if (BX * BX - BX_SQ) % P != 0:
    BX = (BX * I) % P
if BX % 2 != 0:
    BX = P - BX
B = (BX, BY)


def ed_add(p1, p2):
    x1, y1 = p1
    x2, y2 = p2
    dxxyy = (D * x1 * x2 * y1 * y2) % P
    x3 = ((x1 * y2 + y1 * x2) * pow((1 + dxxyy) % P, -1, P)) % P
    y3 = ((y1 * y2 + x1 * x2) * pow((1 - dxxyy) % P, -1, P)) % P
    return (x3, y3)


def ed_mul(k, pt):
    res = (0, 1)
    cur = pt
    while k:
        if k & 1:
            res = ed_add(res, cur)
        cur = ed_add(cur, cur)
        k >>= 1
    return res


def on_ed25519(pt):
    x, y = pt
    return ((-x * x + y * y) - (1 + D * x * x * y * y)) % P == 0


def ristretto_eq(p1, p2):
    return (p1[0] * p2[1] - p1[1] * p2[0]) % P == 0 or (p1[0] * p2[0] - p1[1] * p2[1]) % P == 0


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026122162)
    assert on_ed25519(B) and ed_mul(L, B) == (0, 1)

    # 1. Verify E[4] torsion points and Ristretto255 EQUALS invariance on B + E[4]
    e4 = [(0, 1), (0, P - 1), (I, 0), (P - I, 0)]
    for t in e4:
        assert on_ed25519(t)
        assert ristretto_eq((0, 1), t)
        assert ed_mul(4, t) == (0, 1)

    P0 = ed_mul(1234567, B)
    orbit = [
        P0,
        ((-P0[0]) % P, (-P0[1]) % P),
        ((I * P0[1]) % P, (I * P0[0]) % P),
        (((-I) * P0[1]) % P, ((-I) * P0[0]) % P),
    ]
    for q in orbit:
        assert on_ed25519(q)
        assert ristretto_eq(P0, q)
    # Transitivity across all pairs in the coset
    for q1 in orbit:
        for q2 in orbit:
            assert ristretto_eq(q1, q2)

    # 2. RFC 8032 EdDSA completeness + exact torsion-malleability gap (cofactor h = 8)
    T_tors = (I, 0)  # nonzero 4-torsion (hence 8-torsion: 8*T_tors = (0,1))
    assert ed_mul(8, T_tors) == (0, 1) and T_tors != (0, 1)

    a = rng.randrange(1, L)
    A = ed_mul(a, B)
    k = rng.randrange(1, L)
    R = ed_mul(k, B)
    c = rng.randrange(1, L)
    S = (k + c * a) % L
    assert ed_mul(S, B) == ed_add(R, ed_mul(c, A))
    assert ed_mul(8, ed_mul(S, B)) == ed_add(ed_mul(8, R), ed_mul(8, ed_mul(c, A)))

    # Malleated signature R' = R + T_tors passes cofactored check but FAILS cofactorless check!
    R_mal = ed_add(R, T_tors)
    assert ed_mul(8, ed_mul(S, B)) == ed_add(ed_mul(8, R_mal), ed_mul(8, ed_mul(c, A)))
    assert ed_mul(S, B) != ed_add(R_mal, ed_mul(c, A))

    # 3. Randomized EdDSA batch verification (4 valid signatures)
    batch_lhs, batch_rhs = (0, 1), (0, 1)
    for _ in range(4):
        ai = rng.randrange(1, L)
        Ai = ed_mul(ai, B)
        ki = rng.randrange(1, L)
        Ri = ed_mul(ki, B)
        ci = rng.randrange(1, L)
        Si = (ki + ci * ai) % L
        zi = rng.randrange(1, L)
        batch_lhs = ed_add(batch_lhs, ed_mul((zi * Si) % L, B))
        batch_rhs = ed_add(batch_rhs, ed_mul(zi, ed_add(Ri, ed_mul(ci, Ai))))
    assert batch_lhs == batch_rhs

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "curve": "Ed25519 / Ristretto255",
        "e4_orbit_size": len(set(orbit)),
        "ristretto_eq_trans_ok": True,
        "eddsa_completeness_ok": True,
        "cofactor_malleability_gap_verified": True,
        "batch_verify_4sigs_ok": batch_lhs == batch_rhs,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
