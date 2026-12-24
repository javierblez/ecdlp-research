#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8099 (ECDLP.R350.H3):
Pseudo-Mersenne p = B - c multi-limb folding congruence and overflow bounds.

Verifies 2-stage division-free bit-shift folding on:
  - Curve25519: p = 2^255 - 19 (B = 2^255, c = 19)
  - secp256k1:  p = 2^256 - 4294968273 (B = 2^256, c = 2^32 + 977)
across 1000 deterministic random 512-bit inputs per prime plus explicit boundary
cases (0, p-1, p, 2p-1, B-1, B, B^2-1, 2^512-1, max-carry cases).

Checks:
  1. Exact 2-limb quotient identity: (x0 + x1*B) - (x0 + c*x1) == p * x1.
  2. Exact 3-limb quotient identity:
     (x0 + x1*B + x2*B^2) - (x0 + c*x1 + c^2*x2) == p * (x1 + x2*(B + c)).
  3. Sharp stage-1 overflow bound: 0 <= x0 + c*x1 < (c + 1)*B whenever 0 <= x0, x1 < B.
  4. Division-free 2-stage folding (bit-shifts, masks, multiply by c, at most 1
     conditional subtraction of p) agrees 1000/1000 (+ boundary) with x % p.
"""
import hashlib
import json

CURVES = [
    ("curve25519", 255, 19),
    ("secp256k1", 256, (1 << 32) + 977),
]


def det_512bit(tag: str, idx: int) -> int:
    h0 = hashlib.sha256(f"T-8099:{tag}:{idx}:0".encode()).digest()
    h1 = hashlib.sha256(f"T-8099:{tag}:{idx}:1".encode()).digest()
    return int.from_bytes(h0 + h1, "big")


def fold_2stage_division_free(x: int, k: int, c: int):
    """Pure shift/mask/mul/add 2-stage pseudo-Mersenne fold for p = 2^k - c.
    Handles any 512-bit integer x >= 0 via 3-limb stage-1 + base-B stage-2.
    Returns (r, stats_dict) without using `/` or `%`."""
    B = 1 << k
    mask = B - 1
    p = B - c

    # Decompose x = x0 + x1*B + x2*B^2 (pure shifts and masks)
    x0 = x & mask
    x1 = (x >> k) & mask
    x2 = x >> (2 * k)

    # Exact 2-limb and 3-limb identities
    two_limb_ok = ((x0 + x1 * B) - (x0 + c * x1) == p * x1)
    y_3limb = x0 + c * x1 + (c * c) * x2
    three_limb_ok = (x - y_3limb == p * (x1 + x2 * (B + c)))
    stage1_2limb_bound_ok = (0 <= x0 + c * x1 < (c + 1) * B)

    # Stage 2: fold y_3limb = y0 + y1 * B -> z = y0 + c * y1
    y0 = y_3limb & mask
    y1 = y_3limb >> k
    z = y0 + c * y1
    stage2_quot_ok = (x - z == p * (x1 + x2 * (B + c) + y1))
    stage2_under_2p_ok = (0 <= z < 2 * p)

    # Single conditional subtraction
    cond_sub = 0
    r = z
    if r >= p:
        r -= p
        cond_sub = 1

    # Also verify pure 2-limb 2-stage fold (x = x0 + x1_full * B)
    x1_full = x >> k
    y_2full = x0 + c * x1_full
    z_2full = (y_2full & mask) + c * (y_2full >> k)
    r_2full = z_2full - p if z_2full >= p else z_2full

    return r, {
        "two_limb_ok": two_limb_ok,
        "three_limb_ok": three_limb_ok,
        "stage1_2limb_bound_ok": stage1_2limb_bound_ok,
        "stage2_quot_ok": stage2_quot_ok,
        "stage2_under_2p_ok": stage2_under_2p_ok,
        "cond_sub": cond_sub,
        "r_2full_match": (r_2full == r and 0 <= z_2full < 2 * p),
        "max_y1": y1,
    }


def main():
    violations = 0
    results = {
        "task": "T-8099",
        "num_random_per_curve": 1000,
    }

    for name, k, c in CURVES:
        B = 1 << k
        p = B - c
        if name == "curve25519" and c != 19:
            violations += 1
        if name == "secp256k1" and c != 4294968273:
            violations += 1
        if not (c * c + 2 * c < B):
            violations += 1

        rand_ok = 0
        two_limb_ok_cnt = 0
        three_limb_ok_cnt = 0
        bound_ok_cnt = 0
        stage2_under_2p_cnt = 0
        cond_sub_triggered = 0
        max_y1_seen = 0

        for idx in range(1000):
            x = det_512bit(name, idx)
            r, st = fold_2stage_division_free(x, k, c)
            expected = x % p
            ok = (
                r == expected
                and 0 <= r < p
                and st["two_limb_ok"]
                and st["three_limb_ok"]
                and st["stage1_2limb_bound_ok"]
                and st["stage2_quot_ok"]
                and st["stage2_under_2p_ok"]
                and st["r_2full_match"]
            )
            if ok:
                rand_ok += 1
            else:
                violations += 1
            if st["two_limb_ok"]:
                two_limb_ok_cnt += 1
            if st["three_limb_ok"]:
                three_limb_ok_cnt += 1
            if st["stage1_2limb_bound_ok"]:
                bound_ok_cnt += 1
            if st["stage2_under_2p_ok"]:
                stage2_under_2p_cnt += 1
            cond_sub_triggered += st["cond_sub"]
            if st["max_y1"] > max_y1_seen:
                max_y1_seen = st["max_y1"]

        # Boundary and adversarial max-carry cases (all 512-bit or exact edge values)
        boundaries = [
            0,
            1,
            p - 1,
            p,
            p + 1,
            2 * p - 1,
            2 * p,
            B - 1,
            B,
            B + c,
            (B - 1) + (B - 1) * B,
            (1 << 512) - 1,
            (p - 1) * (p - 1),
            ((B - 1) << k) | (B - 1),
        ]
        bnd_ok = 0
        bnd_cond_sub = 0
        for x in boundaries:
            r, st = fold_2stage_division_free(x, k, c)
            if (
                r == x % p
                and 0 <= r < p
                and st["two_limb_ok"]
                and st["three_limb_ok"]
                and st["stage1_2limb_bound_ok"]
                and st["stage2_quot_ok"]
                and st["stage2_under_2p_ok"]
                and st["r_2full_match"]
            ):
                bnd_ok += 1
            else:
                violations += 1
            bnd_cond_sub += st["cond_sub"]

        results[f"{name}_k"] = k
        results[f"{name}_c"] = c
        results[f"{name}_random_ok"] = rand_ok
        results[f"{name}_two_limb_id_ok"] = two_limb_ok_cnt
        results[f"{name}_three_limb_id_ok"] = three_limb_ok_cnt
        results[f"{name}_stage1_bound_ok"] = bound_ok_cnt
        results[f"{name}_stage2_under_2p_ok"] = stage2_under_2p_cnt
        results[f"{name}_cond_sub_triggered"] = cond_sub_triggered
        results[f"{name}_boundary_ok"] = bnd_ok
        results[f"{name}_boundary_total"] = len(boundaries)
        results[f"{name}_boundary_cond_sub"] = bnd_cond_sub
        results[f"{name}_max_stage1_y1"] = max_y1_seen

    results["violations"] = violations
    results["ok"] = (
        violations == 0
        and results["curve25519_random_ok"] == 1000
        and results["secp256k1_random_ok"] == 1000
    )

    print("T-8099 pseudo-Mersenne folding verifier: Curve25519 & secp256k1.")
    print("ECDLP_RESULT_JSON:", json.dumps(results, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
