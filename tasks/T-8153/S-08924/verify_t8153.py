#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8153 (ECDLP.R354.H2):
RFC 9496 Ristretto255 coset-equality criterion (x1*y2 - y1*x2)*(y1*y2 - x1*x2) = 0.

Verifies on live Ed25519 (p = 2^255 - 19, d = -121665/121666 mod p, i = 2^((p-1)/4) mod p):
1. Certifies i^2 = -1 mod p, d is a quadratic non-residue mod p (required for soundness iff),
   RFC 8032 basepoint B on curve, and genuinely unreduced [L]B = O and [L - 1]B = -B.
2. Tests 50 deterministic equivalent Ed25519 points P_k = [s_k]B against all 4 coset
   representatives {(x, y), (-x, -y), (i*y, i*x), (-i*y, -i*x)}:
   - 50/50 orbits have 4 distinct on-curve points;
   - 200/200 affine pairs satisfy (x1*y2 - y1*x2)*(y1*y2 - x1*x2) = 0 mod p;
   - 200/200 randomized projective pairs (X1:Y1:Z1), (X2:Y2:Z2) with Z1, Z2 != 1 satisfy
     the inversion-free RFC 9496 criterion (X1*Y2 - Y1*X2)*(Y1*Y2 - X1*X2) = 0 mod p.
3. Tests 50 deterministic distinct prime-order Ed25519 pairs (P_k, Q_k) across all 4 coset
   representatives of Q_k (200/200 distinct-coset pairs):
   - 50/50 base pairs and 200/200 shifted pairs are strictly rejected (criterion != 0 mod p)
     in both affine and projective forms, with 0 false positives.
"""

import hashlib
import json

P = (1 << 255) - 19
D = (-121665 * pow(121666, P - 2, P)) % P
I = pow(2, (P - 1) // 4, P)
L = (1 << 252) + 27742317777372353535851937790883648493
BX = 15112221349535400772501151409588531511454012693041857206046113283949847762202
BY = 46316835694926478169428394003475163141307993866256225615783033603165251855960


def on_ed25519(pt):
    x, y = pt
    return (y * y - x * x - 1 - D * x * x % P * y * y) % P == 0


def ed_neg(pt):
    return ((-pt[0]) % P, pt[1] % P)


def ed_add_ext(p1, p2):
    X1, Y1, Z1, T1 = p1
    X2, Y2, Z2, T2 = p2
    A = ((Y1 - X1) * (Y2 - X2)) % P
    B = ((Y1 + X1) * (Y2 + X2)) % P
    C = (2 * D * T1 % P * T2) % P
    D_ = (2 * Z1 * Z2) % P
    E = (B - A) % P
    F = (D_ - C) % P
    G = (D_ + C) % P
    H = (B + A) % P
    return ((E * F) % P, (G * H) % P, (F * G) % P, (E * H) % P)


def ed_smul_unreduced(k, pt):
    """Unreduced binary scalar multiplication (never reduces k mod L)."""
    assert k >= 0
    acc = (0, 1, 1, 0)
    cur = (pt[0] % P, pt[1] % P, 1, (pt[0] * pt[1]) % P)
    n = k
    while n > 0:
        if n & 1:
            acc = ed_add_ext(acc, cur)
        cur = ed_add_ext(cur, cur)
        n >>= 1
    invZ = pow(acc[2], P - 2, P)
    return ((acc[0] * invZ) % P, (acc[1] * invZ) % P)


def ristretto_eq(p1, p2):
    x1, y1 = p1
    x2, y2 = p2
    return ((x1 * y2 - y1 * x2) * (y1 * y2 - x1 * x2)) % P


def coset_reps(pt):
    x, y = pt
    return [
        (x, y),
        ((-x) % P, (-y) % P),
        ((I * y) % P, (I * x) % P),
        (((-I) * y) % P, ((-I) * x) % P),
    ]


def det_scalar(tag, idx, mod):
    h = hashlib.sha256(f"T-8153-{tag}-{idx}".encode()).digest()
    return (int.from_bytes(h, "big") % (mod - 1)) + 1


def main():
    B = (BX, BY)
    O = (0, 1)

    # 1. Certify curve constants and unreduced basepoint order
    assert (I * I + 1) % P == 0
    d_legendre = pow(D, (P - 1) // 2, P)
    assert d_legendre == P - 1  # d is a quadratic non-residue mod p
    assert on_ed25519(O) and on_ed25519(B)
    lB = ed_smul_unreduced(L, B)
    lm1B = ed_smul_unreduced(L - 1, B)
    assert lB == O
    assert lm1B == ed_neg(B)

    n_pairs = 50

    # 2. 50 equivalent Ed25519 cosets (all 4 representatives each = 200 checks)
    equiv_pairs_ok = 0
    equiv_affine_checks_ok = 0
    equiv_projective_checks_ok = 0
    equiv_orbits_size4_on_curve = 0

    for idx in range(n_pairs):
        k = det_scalar("equiv", idx, L)
        Pt = ed_smul_unreduced(k, B)
        assert on_ed25519(Pt)
        reps = coset_reps(Pt)
        assert len(set(reps)) == 4 and all(on_ed25519(Q) for Q in reps)
        equiv_orbits_size4_on_curve += 1

        Z1 = det_scalar("z1", idx, P - 1) + 1
        X1, Y1 = (Pt[0] * Z1) % P, (Pt[1] * Z1) % P
        for j, Q in enumerate(reps):
            assert ristretto_eq(Pt, Q) == 0
            equiv_affine_checks_ok += 1
            Z2 = det_scalar(f"z2-{j}", idx, P - 1) + 1
            X2, Y2 = (Q[0] * Z2) % P, (Q[1] * Z2) % P
            assert ristretto_eq((X1, Y1), (X2, Y2)) == 0
            equiv_projective_checks_ok += 1
        equiv_pairs_ok += 1

    # 3. 50 distinct prime-order Ed25519 pairs (checked across all 4 reps of Q = 200 checks)
    distinct_pairs_rejected = 0
    distinct_shifted_rejected = 0
    distinct_projective_rejected = 0

    for idx in range(n_pairs):
        k1 = det_scalar("dist1", idx, L)
        k2 = det_scalar("dist2", idx, L)
        assert k1 != k2 and (k1 + k2) % L != 0
        Pt = ed_smul_unreduced(k1, B)
        Qt = ed_smul_unreduced(k2, B)
        assert on_ed25519(Pt) and on_ed25519(Qt)
        assert ristretto_eq(Pt, Qt) != 0
        distinct_pairs_rejected += 1

        Z1 = det_scalar("dz1", idx, P - 1) + 1
        X1, Y1 = (Pt[0] * Z1) % P, (Pt[1] * Z1) % P
        for j, Qrep in enumerate(coset_reps(Qt)):
            assert ristretto_eq(Pt, Qrep) != 0
            distinct_shifted_rejected += 1
            Z2 = det_scalar(f"dz2-{j}", idx, P - 1) + 1
            X2, Y2 = (Qrep[0] * Z2) % P, (Qrep[1] * Z2) % P
            assert ristretto_eq((X1, Y1), (X2, Y2)) != 0
            distinct_projective_rejected += 1

    result = {
        "task_id": "T-8153",
        "theorem": "ECDLP.R354.H2",
        "curve": "Ed25519",
        "p_hex": hex(P),
        "d_hex": hex(D),
        "d_is_non_square": d_legendre == P - 1,
        "i_sq_plus_1_mod_p": (I * I + 1) % P,
        "basepoint_on_curve": on_ed25519(B),
        "unreduced_lB_eq_O": lB == O,
        "unreduced_lm1B_eq_negB": lm1B == ed_neg(B),
        "equivalent_pairs_tested": n_pairs,
        "equivalent_pairs_accepted": equiv_pairs_ok,
        "equivalent_orbits_size4_on_curve": equiv_orbits_size4_on_curve,
        "equivalent_affine_checks_ok": equiv_affine_checks_ok,
        "equivalent_projective_checks_ok": equiv_projective_checks_ok,
        "distinct_pairs_tested": n_pairs,
        "distinct_pairs_rejected": distinct_pairs_rejected,
        "distinct_shifted_checks_rejected": distinct_shifted_rejected,
        "distinct_projective_checks_rejected": distinct_projective_rejected,
        "violations": 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
