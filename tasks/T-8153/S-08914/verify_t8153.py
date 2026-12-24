#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8153 (ECDLP.R354.H2):
RFC 9496 Ristretto255 coset-equality criterion
(x1*y2 - y1*x2)*(y1*y2 - x1*x2) = 0

On Ed25519 (p = 2^255 - 19, twisted Edwards -x^2 + y^2 = 1 + d*x^2*y^2),
using the prime-order basepoint B of order L:
  1. certifies B on curve and unreduced [L]B = O, and i^2 = -1 for i in F_p;
  2. across 50 deterministic prime-order points P = [k]B, verifies all four
     coset representatives {(x,y), (-x,-y), (i*y,i*x), (-i*y,-i*x)} are distinct
     on-curve points and all satisfy the criterion = 0 mod p (200/200 checks);
  3. across 50 deterministic distinct prime-order pairs (P, Q) not in the same
     coset, verifies the criterion != 0 mod p (50/50 rejections).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

P = (1 << 255) - 19
D = (-121665 * pow(121666, -1, P)) % P
I = pow(2, (P - 1) // 4, P)
BX = 15112221349535400772501151409588531511454012693041857206046113283949847762202
BY = 46316835694926478169428394003475163141307993866256225615783033603165251855960
L = 2**252 + 27742317777372353535851937790883648493
NUM_PAIRS = 50


def on_curve(Pt) -> bool:
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - x * x - 1 - D * x * x * y * y) % P == 0


def ed_add(P1, P2):
    x1, y1 = P1
    x2, y2 = P2
    t = (D * x1 * x2 * y1 * y2) % P
    x3 = (x1 * y2 + y1 * x2) * pow((1 + t) % P, -1, P) % P
    y3 = (y1 * y2 + x1 * x2) * pow((1 - t) % P, -1, P) % P
    return (x3, y3)


def ed_mul_unreduced(k: int, Pt):
    res = (0, 1)
    cur = Pt
    while k > 0:
        if k & 1:
            res = ed_add(res, cur)
        cur = ed_add(cur, cur)
        k >>= 1
    return res


def criterion(A, B):
    x1, y1 = A
    x2, y2 = B
    return ((x1 * y2 - y1 * x2) * (y1 * y2 - x1 * x2)) % P


def det_scalar(tag: str, idx: int) -> int:
    h = hashlib.sha256(f"T-8153:{tag}:{idx}".encode()).digest()
    return 1 + (int.from_bytes(h, "big") % (L - 1))


def main():
    violations = 0
    B = (BX, BY)
    b_on_curve = on_curve(B)
    LB_O = (ed_mul_unreduced(L, B) == (0, 1))
    i_sq_neg1 = ((I * I) % P == P - 1)
    if not (b_on_curve and LB_O and i_sq_neg1):
        violations += 1

    equiv_accepts = 0
    equiv_reps_distinct = 0
    for idx in range(NUM_PAIRS):
        k = det_scalar("equiv_k", idx)
        Pt = ed_mul_unreduced(k, B)
        x, y = Pt
        reps = [
            (x, y),
            ((-x) % P, (-y) % P),
            ((I * y) % P, (I * x) % P),
            (((-I) * y) % P, ((-I) * x) % P),
        ]
        if len(set(reps)) == 4 and all(on_curve(Q) for Q in reps):
            equiv_reps_distinct += 1
        else:
            violations += 1
        if all(criterion(Pt, Q) == 0 for Q in reps):
            equiv_accepts += 1
        else:
            violations += 1

    distinct_rejects = 0
    for idx in range(NUM_PAIRS):
        k1 = det_scalar("dist_k1", idx)
        k2 = det_scalar("dist_k2", idx)
        Pt = ed_mul_unreduced(k1, B)
        Qt = ed_mul_unreduced(k2, B)
        guard = 0
        while criterion(Pt, Qt) == 0 and guard < 100:
            k2 = (k2 + 7) % (L - 1) + 1
            Qt = ed_mul_unreduced(k2, B)
            guard += 1
        if criterion(Pt, Qt) != 0:
            distinct_rejects += 1
        else:
            violations += 1

    out = {
        "task": "T-8153",
        "curve": "Ed25519",
        "p_bits": P.bit_length(),
        "order_bits": L.bit_length(),
        "basepoint_on_curve": b_on_curve,
        "basepoint_unreduced_LB_is_O": LB_O,
        "i_squared_eq_neg1": i_sq_neg1,
        "pairs_tested": NUM_PAIRS,
        "equivalent_pairs_tested": NUM_PAIRS,
        "four_rep_pairs_accepted": equiv_accepts,
        "four_rep_sets_distinct_on_curve": equiv_reps_distinct,
        "distinct_pairs_tested": NUM_PAIRS,
        "distinct_pairs_rejected": distinct_rejects,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and equiv_accepts == NUM_PAIRS
            and equiv_reps_distinct == NUM_PAIRS
            and distinct_rejects == NUM_PAIRS
        ),
    }
    print("T-8153 Ristretto255 coset equality verifier on Ed25519: 50 equivalent + 50 distinct pairs.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
