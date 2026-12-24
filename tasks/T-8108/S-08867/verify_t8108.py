#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8108 (ECDLP.R351.H1):
Signed-window digit recoding and half-bucket folding for Pippenger MSM.

Verifies:
  1. For each window width c in {4, 8, 12, 16} (radix W = 2^c, half-radix H = 2^(c-1)):
     - Recodes 200 deterministic random 256-bit scalars (+ 7 boundary scalars),
     - Verifies step-by-step carry preservation d'_j + cout * W == d_j + cin,
     - Verifies 2-digit and 3-digit H1 identities on every carry-triggering digit,
     - Verifies exact integer reconstruction sum(d'_j * W^j) == k,
     - Verifies |d'_j| <= 2^(c-1) for every recoded digit (halving bucket count
       from 2^c - 1 to 2^(c-1)).
  2. Live secp256k1 16-point Pippenger MSM verification (c = 4):
     - Compares naive unreduced sum([k_i]P_i), unsigned Pippenger (15 buckets),
       and signed half-bucket Pippenger (8 buckets using EC point negation),
     - Confirms exact point agreement across all 3 methods and exact bucket halving
       (8 vs 15 buckets per window).
"""
import hashlib
import json

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

WINDOW_WIDTHS = [4, 8, 12, 16]
NUM_SCALARS = 200


def det_256bit(tag: str, idx: int) -> int:
    h = hashlib.sha256(f"T-8108:{tag}:{idx}".encode()).digest()
    return int.from_bytes(h, "big")


def signed_window_recode_checked(k: int, c: int):
    """Recode non-negative integer k into signed base-2^c digits in [-H, H-1]
    (plus optional final carry 1). Verifies every carry step and H1 identity."""
    W = 1 << c
    H = 1 << (c - 1)
    mask = W - 1
    num_windows = (256 + c - 1) // c

    # Extract unsigned digits
    unsigned_digits = [(k >> (j * c)) & mask for j in range(num_windows)]
    if sum(d * (W ** j) for j, d in enumerate(unsigned_digits)) != k:
        return None, False, 0

    signed_digits = []
    carry = 0
    step_ok = True
    neg_folds = 0

    for j in range(num_windows):
        d0 = unsigned_digits[j]
        d1 = unsigned_digits[j + 1] if j + 1 < num_windows else 0
        d2 = unsigned_digits[j + 2] if j + 2 < num_windows else 0
        v = d0 + carry
        if v >= H:
            # Verify H1 identities when H <= d0 < 2*H
            if d0 >= H:
                if (d0 - W) + (d1 + 1) * W != d0 + d1 * W:
                    step_ok = False
                if (d0 - W) + (d1 + 1) * W + d2 * W * W != d0 + d1 * W + d2 * W * W:
                    step_ok = False
                if not (-H <= d0 - W < 0):
                    step_ok = False
            d_prime = v - W
            cout = 1
            if d_prime < 0:
                neg_folds += 1
        else:
            d_prime = v
            cout = 0

        if d_prime + cout * W != d0 + carry:
            step_ok = False
        if not (-H <= d_prime < H) or abs(d_prime) > H:
            step_ok = False
        signed_digits.append(d_prime)
        carry = cout

    if carry != 0:
        if carry != 1 or carry > H:
            step_ok = False
        signed_digits.append(carry)

    reconstructed = sum(d * (W ** j) for j, d in enumerate(signed_digits))
    bounds_ok = all(abs(d) <= H for d in signed_digits)
    return signed_digits, (step_ok and reconstructed == k and bounds_ok), neg_folds


def ec_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % SECP_P == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % SECP_P, -1, SECP_P)) % SECP_P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % SECP_P, -1, SECP_P)) % SECP_P
    x3 = (lam * lam - x1 - x2) % SECP_P
    y3 = (lam * (x1 - x3) - y1) % SECP_P
    return (x3, y3)


def ec_neg(P):
    return None if P is None else (P[0], (-P[1]) % SECP_P)


def ec_mul_unreduced(k: int, P):
    if k < 0:
        k = -k
        P = ec_neg(P)
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def pippenger_unsigned(scalars, points, c: int):
    """Unsigned Pippenger MSM using 2^c - 1 buckets per window."""
    W = 1 << c
    mask = W - 1
    num_windows = (256 + c - 1) // c
    total = None
    for w in range(num_windows - 1, -1, -1):
        for _ in range(c):
            total = ec_add(total, total)
        buckets = [None] * W  # indices 1..W-1
        for s, P in zip(scalars, points):
            d = (s >> (w * c)) & mask
            if d > 0:
                buckets[d] = ec_add(buckets[d], P)
        running = None
        win_sum = None
        for b in range(W - 1, 0, -1):
            running = ec_add(running, buckets[b])
            win_sum = ec_add(win_sum, running)
        total = ec_add(total, win_sum)
    return total, W - 1


def pippenger_signed_half_bucket(scalars, points, c: int):
    """Signed-window half-bucket Pippenger MSM using only 2^(c-1) buckets per window."""
    H = 1 << (c - 1)
    recoded = []
    max_len = 0
    for s in scalars:
        digs, ok, _ = signed_window_recode_checked(s, c)
        assert ok
        recoded.append(digs)
        if len(digs) > max_len:
            max_len = len(digs)

    total = None
    for w in range(max_len - 1, -1, -1):
        for _ in range(c):
            total = ec_add(total, total)
        buckets = [None] * (H + 1)  # indices 1..H ONLY (half the buckets!)
        for digs, P in zip(recoded, points):
            d = digs[w] if w < len(digs) else 0
            if d > 0:
                buckets[d] = ec_add(buckets[d], P)
            elif d < 0:
                buckets[-d] = ec_add(buckets[-d], ec_neg(P))
        running = None
        win_sum = None
        for b in range(H, 0, -1):
            running = ec_add(running, buckets[b])
            win_sum = ec_add(win_sum, running)
        total = ec_add(total, win_sum)
    return total, H


def main():
    violations = 0
    out = {
        "task": "T-8108",
        "scalars_per_width": NUM_SCALARS,
    }

    for c in WINDOW_WIDTHS:
        W = 1 << c
        H = 1 << (c - 1)
        rand_ok = 0
        max_abs_digit = 0
        total_neg_folds = 0
        for idx in range(NUM_SCALARS):
            k = det_256bit(f"c{c}", idx)
            digs, ok, nf = signed_window_recode_checked(k, c)
            if ok:
                rand_ok += 1
                total_neg_folds += nf
                m = max((abs(d) for d in digs), default=0)
                if m > max_abs_digit:
                    max_abs_digit = m
            else:
                violations += 1

        # Boundary scalars
        boundaries = [
            0,
            1,
            H - 1,
            H,
            W - 1,
            W,
            (1 << 256) - 1,
        ]
        bnd_ok = 0
        for k in boundaries:
            digs, ok, _ = signed_window_recode_checked(k, c)
            if ok:
                bnd_ok += 1
            else:
                violations += 1

        out[f"c{c}_random_ok"] = rand_ok
        out[f"c{c}_boundary_ok"] = bnd_ok
        out[f"c{c}_max_abs_digit"] = max_abs_digit
        out[f"c{c}_half_buckets"] = H
        out[f"c{c}_unsigned_buckets"] = W - 1
        out[f"c{c}_neg_folds"] = total_neg_folds

    # Live secp256k1 16-point Pippenger MSM check (c = 4)
    G = (SECP_GX, SECP_GY)
    msm_n = 16
    pts = [ec_mul_unreduced(i + 1, G) for i in range(msm_n)]
    scalars = [det_256bit("msm", i) % SECP_R for i in range(msm_n)]

    naive_res = None
    for s, P in zip(scalars, pts):
        naive_res = ec_add(naive_res, ec_mul_unreduced(s, P))
    unsign_res, unsign_buckets = pippenger_unsigned(scalars, pts, 4)
    sign_res, sign_buckets = pippenger_signed_half_bucket(scalars, pts, 4)

    msm_unsigned_match = (unsign_res == naive_res and unsign_res is not None)
    msm_signed_match = (sign_res == naive_res and sign_res is not None)
    unreduced_rG_O = (ec_mul_unreduced(SECP_R, G) is None)
    if not (msm_unsigned_match and msm_signed_match and unreduced_rG_O and sign_buckets == 8 and unsign_buckets == 15):
        violations += 1

    out["msm_points"] = msm_n
    out["msm_c"] = 4
    out["msm_unsigned_buckets"] = unsign_buckets
    out["msm_signed_buckets"] = sign_buckets
    out["msm_unsigned_match"] = msm_unsigned_match
    out["msm_signed_match"] = msm_signed_match
    out["secp256k1_unreduced_rG_is_O"] = unreduced_rG_O
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and all(out[f"c{c}_random_ok"] == NUM_SCALARS for c in WINDOW_WIDTHS)
    )

    print("T-8108 signed-window Pippenger MSM verifier: c in {4,8,12,16} + live secp256k1 MSM.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
