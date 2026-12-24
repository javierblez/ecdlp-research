#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8285 (ECDLP.R363.H1):
w-NAF signed odd-digit reduction modulo 2^w and (w - 1) zero-gap guarantee.

Deterministically generates 200 256-bit scalars (via SHA-256) and recodes each
into w-NAF for every w in {2, 3, 4, 5} (800 total recodings), plus boundary
scalars (1, 2^255-1, 2^255, 2^256-1). For every recoding and every odd step,
verifies:
  1. H1 step invariants: odd r in [0, 2H), d = r if r < H else r - 2H is odd,
     -(H - 1) <= d <= H - 1, (2H) | (k_cur - d), H | ((k_cur - d) // 2),
     and next (w - 1) halvings are even;
  2. Exact radix-2 reconstruction sum(d_i * 2^i) == k;
  3. Every nonzero digit is odd with |d_i| <= 2^(w - 1) - 1;
  4. Minimum index gap >= w between any two consecutive nonzero digits
     (at least w - 1 zeros between nonzero digits);
  5. Standard length bound len(digits) <= bit_length(k) + 1.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json

NUM_SCALARS = 200
WINDOWS = (2, 3, 4, 5)
BOUNDARY_SCALARS = (
    1,
    2,
    (1 << 255) - 1,
    1 << 255,
    (1 << 256) - 1,
)


def det_scalar_256(idx: int) -> int:
    """Deterministic 256-bit positive integer in [2^255, 2^256 - 1]."""
    h = hashlib.sha256(f"T-8285:wnaf:scalar:{idx}".encode("ascii")).digest()
    val = int.from_bytes(h, "big")
    # Ensure full 256-bit width by setting top bit
    return val | (1 << 255)


def wnaf_recode_and_check_steps(k: int, w: int):
    """Recode k > 0 into w-NAF (LSB-first) while checking H1 at every odd step."""
    H = 1 << (w - 1)
    mod = 2 * H
    cur = k
    digits = []
    odd_steps = 0
    step_violations = 0

    while cur > 0:
        if cur & 1:
            odd_steps += 1
            r = cur % mod
            d = r if r < H else r - mod
            # Check H1 properties directly
            if not (0 <= r < mod and (r & 1) == 1 and (cur - r) % mod == 0):
                step_violations += 1
            if not ((d & 1) == 1 and -(H - 1) <= d <= (H - 1) and (cur - d) % mod == 0):
                step_violations += 1
            nxt = (cur - d) // 2
            if not (cur == d + 2 * nxt and nxt % H == 0):
                step_violations += 1
            # Check (w - 1) zero-gap halvings
            for j in range(w - 1):
                if ((nxt >> j) & 1) != 0:
                    step_violations += 1
            digits.append(d)
            cur = nxt
        else:
            digits.append(0)
            cur >>= 1

    return digits, odd_steps, step_violations


def check_wnaf_representation(k: int, w: int, digits: list):
    """Verify exact reconstruction, odd bounds, >= w nonzero gap, and length."""
    H = 1 << (w - 1)
    recon = 0
    for i, d in enumerate(digits):
        if d != 0:
            recon += d << i
    recon_ok = recon == k

    nz_positions = []
    digits_ok = True
    for i, d in enumerate(digits):
        if d != 0:
            nz_positions.append(i)
            if (d & 1) == 0 or abs(d) > H - 1:
                digits_ok = False

    min_gap = None
    gap_ok = True
    for a, b in zip(nz_positions, nz_positions[1:]):
        g = b - a
        if min_gap is None or g < min_gap:
            min_gap = g
        if g < w:
            gap_ok = False

    len_ok = len(digits) <= k.bit_length() + 1
    top_nz_ok = (len(digits) > 0 and digits[-1] != 0)
    return recon_ok, digits_ok, gap_ok, len_ok, top_nz_ok, min_gap, len(nz_positions)


def main():
    scalars = [det_scalar_256(i) for i in range(NUM_SCALARS)]
    violations = 0
    total_odd_steps = 0
    per_w_ok = {}
    per_w_min_gap = {}
    per_w_max_len = {}
    per_w_total_nz = {}

    for w in WINDOWS:
        ok_count = 0
        min_gap_w = None
        max_len_w = 0
        total_nz_w = 0
        for k in scalars:
            digits, odd_steps, step_v = wnaf_recode_and_check_steps(k, w)
            total_odd_steps += odd_steps
            violations += step_v
            recon_ok, digits_ok, gap_ok, len_ok, top_nz_ok, min_gap, nz_cnt = (
                check_wnaf_representation(k, w, digits)
            )
            if len(digits) > max_len_w:
                max_len_w = len(digits)
            total_nz_w += nz_cnt
            if min_gap is not None and (min_gap_w is None or min_gap < min_gap_w):
                min_gap_w = min_gap
            if step_v == 0 and recon_ok and digits_ok and gap_ok and len_ok and top_nz_ok:
                ok_count += 1
            else:
                violations += 1
        per_w_ok[w] = ok_count
        per_w_min_gap[w] = min_gap_w
        per_w_max_len[w] = max_len_w
        per_w_total_nz[w] = total_nz_w

    boundary_ok = 0
    for w in WINDOWS:
        for k in BOUNDARY_SCALARS:
            digits, odd_steps, step_v = wnaf_recode_and_check_steps(k, w)
            total_odd_steps += odd_steps
            violations += step_v
            recon_ok, digits_ok, gap_ok, len_ok, top_nz_ok, _, _ = (
                check_wnaf_representation(k, w, digits)
            )
            if step_v == 0 and recon_ok and digits_ok and gap_ok and len_ok and top_nz_ok:
                boundary_ok += 1
            else:
                violations += 1

    total_recodings_ok = sum(per_w_ok.values())
    expected_boundary = len(WINDOWS) * len(BOUNDARY_SCALARS)
    out = {
        "task_id": "T-8285",
        "theorem": "ECDLP.R363.H1",
        "scalars_per_w": NUM_SCALARS,
        "windows_tested": len(WINDOWS),
        "w2_ok": per_w_ok[2],
        "w3_ok": per_w_ok[3],
        "w4_ok": per_w_ok[4],
        "w5_ok": per_w_ok[5],
        "total_recodings_ok": total_recodings_ok,
        "boundary_recodings_ok": boundary_ok,
        "h1_odd_steps_verified": total_odd_steps,
        "w2_min_gap": per_w_min_gap[2],
        "w3_min_gap": per_w_min_gap[3],
        "w4_min_gap": per_w_min_gap[4],
        "w5_min_gap": per_w_min_gap[5],
        "w2_max_len": per_w_max_len[2],
        "w3_max_len": per_w_max_len[3],
        "w4_max_len": per_w_max_len[4],
        "w5_max_len": per_w_max_len[5],
        "w2_total_nonzero": per_w_total_nz[2],
        "w3_total_nonzero": per_w_total_nz[3],
        "w4_total_nonzero": per_w_total_nz[4],
        "w5_total_nonzero": per_w_total_nz[5],
        "violations": violations,
        "ok": (
            violations == 0
            and total_recodings_ok == NUM_SCALARS * len(WINDOWS)
            and boundary_ok == expected_boundary
            and per_w_min_gap[2] >= 2
            and per_w_min_gap[3] >= 3
            and per_w_min_gap[4] >= 4
            and per_w_min_gap[5] >= 5
        ),
    }
    print(
        f"T-8285 w-NAF verifier: {total_recodings_ok}/{NUM_SCALARS * len(WINDOWS)} "
        f"256-bit recodings + {boundary_ok}/{expected_boundary} boundary checks, "
        f"{total_odd_steps} H1 steps verified."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
