#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8271 (ECDLP.R395J0.H3):
Balanced ternary {-1, 0, 1} inductive symmetric range bound and triple-and-add
scalar multiplication on live secp256k1.

Verifies:
  1. secp256k1 basepoint G on curve with genuinely unreduced [r]G = O and [r-1]G = -G;
  2. exact balanced ternary recoding into {-1, 0, 1}^L across 30 deterministic 256-bit
     scalars plus 4 boundary scalars (k = 1, 2, r-2, r-1):
     - every digit in {-1, 0, 1} and exact sum(d_i * 3^i) == k;
     - exact H3 symmetric range bound -(3^L - 1) <= 2*k <= 3^L - 1;
     - length L <= 163 trits for every 256-bit scalar (sharp: 3^162 - 1 < 2*2^256 <= 3^163 - 1);
     - top-down triple-and-add scalar multiplication matches unreduced binary
       double-and-add on 30/30 random 256-bit scalars and 4/4 boundaries.

Emits flat, timing-free ECDLP_RESULT_JSON. No general o(sqrt(r)) claim.
"""

import hashlib
import json

# SEC 2 secp256k1 parameters
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
NUM_SCALARS = 30


def on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


def ec_neg(pt):
    return None if pt is None else (pt[0], (-pt[1]) % P)


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_triple(pt):
    """Exact point tripling [3]P = [2]P + P."""
    if pt is None:
        return None
    return ec_add(ec_add(pt, pt), pt)


def ec_mul_binary_unreduced(k: int, pt):
    """Genuinely unreduced binary double-and-add (never reduces k mod R)."""
    assert k >= 0
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return acc


def to_balanced_ternary(n: int):
    """Recode integer n into least-significant-first balanced ternary digits in {-1, 0, 1}."""
    if n == 0:
        return []
    digits = []
    cur = n
    while cur != 0:
        rem = cur % 3
        if rem == 2:
            digits.append(-1)
            cur = (cur + 1) // 3
        elif rem == 1:
            digits.append(1)
            cur = (cur - 1) // 3
        else:
            digits.append(0)
            cur //= 3
    return digits


def ec_mul_balanced_ternary(k: int, pt):
    """Top-down Horner balanced ternary triple-and-add scalar multiplication."""
    digits = to_balanced_ternary(k)
    neg_pt = ec_neg(pt)
    acc = None
    for d in reversed(digits):
        acc = ec_triple(acc)
        if d == 1:
            acc = ec_add(acc, pt)
        elif d == -1:
            acc = ec_add(acc, neg_pt)
    return acc, digits


def det_scalar(label: str) -> int:
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 3 + (int.from_bytes(h, "big") % (R - 5))


def main():
    violations = 0

    g_on = on_curve(G)
    negG = ec_neg(G)
    rG_O = ec_mul_binary_unreduced(R, G) is None
    rm1G_negG = ec_mul_binary_unreduced(R - 1, G) == negG
    if not (g_on and rG_O and rm1G_negG):
        violations += 1

    # Sharp 163-trit coverage check
    bound_163_sharp_ok = (3 ** 162 - 1) < 2 * (1 << 256) <= (3 ** 163 - 1)
    if not bound_163_sharp_ok:
        violations += 1

    random_scalars = [det_scalar(f"T-8271:scalar:{i}") for i in range(NUM_SCALARS)]
    boundary_scalars = [1, 2, R - 2, R - 1]

    random_ok = 0
    boundary_ok = 0
    h3_bound_ok = 0
    reconstruct_ok = 0
    max_trit_len = 0
    total_trits = 0
    total_nonzero = 0

    for is_boundary, scalars in ((False, random_scalars), (True, boundary_scalars)):
        for k in scalars:
            pt_tern, digits = ec_mul_balanced_ternary(k, G)
            pt_bin = ec_mul_binary_unreduced(k, G)
            L = len(digits)
            if L > max_trit_len:
                max_trit_len = L
            if not is_boundary:
                total_trits += L
                total_nonzero += sum(1 for d in digits if d != 0)

            digits_valid = all(d in (-1, 0, 1) for d in digits)
            val = sum(d * (3 ** i) for i, d in enumerate(digits))
            if digits_valid and val == k:
                reconstruct_ok += 1
            else:
                violations += 1

            pow3 = 3 ** L
            if -(pow3 - 1) <= 2 * val <= (pow3 - 1) and L <= 163:
                h3_bound_ok += 1
            else:
                violations += 1

            if pt_tern == pt_bin and on_curve(pt_tern):
                if is_boundary:
                    boundary_ok += 1
                else:
                    random_ok += 1
            else:
                violations += 1

    total_tested = len(random_scalars) + len(boundary_scalars)
    out = {
        "task_id": "T-8271",
        "theorem": "ECDLP.R395J0.H3",
        "curve": "secp256k1",
        "p_hex": hex(P),
        "basepoint_on_curve": g_on,
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "bound_163_sharp_ok": bound_163_sharp_ok,
        "random_scalars_tested": NUM_SCALARS,
        "random_scalars_ok": random_ok,
        "boundary_scalars_tested": len(boundary_scalars),
        "boundary_scalars_ok": boundary_ok,
        "reconstruct_ok": reconstruct_ok,
        "h3_bound_ok": h3_bound_ok,
        "max_trit_len": max_trit_len,
        "mean_trit_len_random": round(total_trits / NUM_SCALARS, 2),
        "nonzero_trit_density": round(total_nonzero / total_trits, 4),
        "violations": violations,
        "ok": (
            violations == 0
            and random_ok == NUM_SCALARS
            and boundary_ok == len(boundary_scalars)
            and reconstruct_ok == total_tested
            and h3_bound_ok == total_tested
        ),
    }

    print(
        f"T-8271 balanced ternary verifier on secp256k1: random={random_ok}/{NUM_SCALARS}, "
        f"boundaries={boundary_ok}/{len(boundary_scalars)}, max_trits={max_trit_len}, "
        f"nonzero_density={out['nonzero_trit_density']}, violations={violations}"
    )
    assert out["ok"], "Verification failed"
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
