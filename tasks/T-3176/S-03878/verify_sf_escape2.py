#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for the 4-arm confluent vs non-confluent G_6 escape showdown."""
import base64
import collections
import hashlib
import json
import math
import statistics
import struct
import time
import zlib

JS = (8, 16, 32, 64)
ARMS = (0, 1, 3, 5)


def wilson_ci(k, n, z=1.959963984540054):
    p = k / n
    den = 1.0 + z * z / n
    ctr = (p + z * z / (2 * n)) / den
    rad = z * math.sqrt((p * (1 - p) + z * z / (4 * n)) / n) / den
    return [round(max(0.0, ctr - rad), 4), round(min(1.0, ctr + rad), 4)]


def main():
    t0 = time.perf_counter()
    b64 = open("sf_escape2_pack.b64", "r").read().strip()
    raw = zlib.decompress(base64.b64decode(b64))
    assert len(raw) == 4800 * 19, len(raw)
    rows = []
    seen = set()
    for i in range(4800):
        arm, ci, ji, toff, sidx, l16, e16, detp, dets = struct.unpack_from("<BBBBBLLHL", raw, i * 19)
        assert arm in ARMS and 0 <= ci < 20 and 0 <= ji < 4 and 0 <= toff < 100 and 0 <= sidx < 3
        assert toff == 5 * ci + (toff % 5) and l16 <= e16 <= 16_000_000
        key = (arm, ci, ji, toff, sidx)
        assert key not in seen
        seen.add(key)
        rows.append((arm, ci, JS[ji], l16, e16, detp, dets))

    by_arm = {}
    by_aj = {}
    for arm in ARMS:
        sub = [r for r in rows if r[0] == arm]
        dp0 = sum(1 for r in sub if r[5] == 0)
        dp2 = sum(1 for r in sub if r[5] == 2)
        dp4 = sum(1 for r in sub if r[5] == 4)
        p_le12 = sum(1 for r in sub if 1 <= r[5] <= 12)
        t100 = sum(1 for r in sub if r[3] >= 100_000)
        by_arm[str(arm)] = {
            "dp0": dp0,
            "dp0_rate": round(dp0 / 1200, 4),
            "dp0_ci": wilson_ci(dp0, 1200),
            "dp2": dp2,
            "dp4": dp4,
            "p_le12": p_le12,
            "t100": t100,
            "med_esc": int(statistics.median(r[4] for r in sub)),
        }
        for J in JS:
            sj = [r for r in sub if r[2] == J]
            s_dp0 = sum(1 for r in sj if r[5] == 0)
            s_dp2 = sum(1 for r in sj if r[5] == 2)
            s_dp4 = sum(1 for r in sj if r[5] == 4)
            s_le12 = sum(1 for r in sj if 1 <= r[5] <= 12)
            by_aj[f"a{arm}_j{J}"] = {
                "dp0": s_dp0,
                "dp2": s_dp2,
                "dp4": s_dp4,
                "p_le12": s_le12,
                "med_esc": int(statistics.median(r[4] for r in sj)),
            }

    a5_j8_min_detp = min((r[5] for r in rows if r[0] == 5 and r[2] == 8 and r[5] > 0), default=0)
    c_no_le12 = by_aj["a5_j8"]["p_le12"] == 0 and all(by_aj[f"a5_j{J}"]["p_le12"] == 0 for J in (16, 32, 64))
    c_a5_high = all(
        by_aj[f"a5_j{J}"]["dp0"] >= 285 and by_aj[f"a5_j{J}"]["dp2"] == 0 and by_aj[f"a5_j{J}"]["dp4"] == 0
        for J in (16, 32, 64)
    )
    c_a5_esc_law = all(
        0.90 <= by_aj[f"a5_j{J}"]["med_esc"] / (16_000_000.0 / (6.0 * J)) <= 1.15
        for J in (16, 32, 64)
    )
    c_a3_dp2 = by_aj["a3_j16"]["dp2"] >= 90 and by_aj["a3_j32"]["dp2"] >= 30 and by_aj["a3_j16"]["med_esc"] >= 10_000_000
    c_a5_beats_a0 = (
        sum(by_aj[f"a5_j{J}"]["dp0"] for J in (16, 32, 64)) - sum(by_aj[f"a0_j{J}"]["dp0"] for J in (16, 32, 64))
    ) / 900.0 >= 0.50
    if c_no_le12 and c_a5_high and c_a5_esc_law and c_a3_dp2 and c_a5_beats_a0:
        verdict = "supports"
    elif (not c_no_le12) or (not c_a5_high):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "ok": True,
        "runs": 4800,
        "pack_sha256": hashlib.sha256(b64.encode()).hexdigest()[:16],
        "verdict": verdict,
        "a5_j8_min_detp": a5_j8_min_detp,
        "criteria": {
            "no_p_le12_a5": c_no_le12,
            "a5_high_j16_64": c_a5_high,
            "a5_esc_law": c_a5_esc_law,
            "a3_dp2_lock": c_a3_dp2,
            "a5_beats_a0": c_a5_beats_a0,
        },
        "by_arm": by_arm,
        "by_arm_J": by_aj,
        "verify_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
