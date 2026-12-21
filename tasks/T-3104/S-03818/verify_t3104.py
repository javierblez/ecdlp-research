#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for T-3104 (non-periodic counter-hashed G_6 escape)."""
import base64
import hashlib
import json
import math
import random
import statistics
import struct
import time
import zlib

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
JS = (8, 16, 32, 64)
ARMS = (0, 1, 2, 3)


def is_prime(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def wilson95(k, n):
    if n == 0:
        return [0.0, 1.0]
    z = 1.959963984540054
    p = k / n
    den = 1.0 + z * z / n
    mid = (p + z * z / (2.0 * n)) / den
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n) / den
    return [round(max(0.0, mid - half), 4), round(min(1.0, mid + half), 4)]


def main():
    t0 = time.perf_counter()
    b64 = open("t3104_pack.b64", "r").read().strip()
    raw = zlib.decompress(base64.b64decode(b64))
    pos = 0
    for _ in range(20):
        p, b, r, lam = struct.unpack_from("<QQQQ", raw, pos)
        pos += 32
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (p + 1 - r) ** 2 <= 4 * p and r * r > 16 * p
        assert lam != 1 and pow(lam, 3, r) == 1
    rows = []
    seen = set()
    for _ in range(4800):
        arm, ci, J, table, sidx, l8, l16, e16, dp = struct.unpack_from("<BBBHBIIIB", raw, pos)
        pos += 19
        assert arm in ARMS and 0 <= ci < 20 and J in JS and sidx in (0, 1, 2)
        ji = JS.index(J)
        assert 14000 + 100 * ji <= table < 14000 + 100 * (ji + 1)
        assert (table - (14000 + 100 * ji)) // 5 == ci
        assert 0 <= dp <= 128
        key = (arm, ci, J, table, sidx)
        assert key not in seen
        seen.add(key)
        rows.append((arm, ci, J, table, sidx, l8, l16, e16, dp))
    assert pos == len(raw) and len(rows) == 4800

    by_arm = {}
    arm_surv_c = {a: [0] * 20 for a in ARMS}
    arm_med_esc = {}
    arm_surv_rate = {}
    arm_j816_t100 = {}

    for arm in ARMS:
        ar = [x for x in rows if x[0] == arm]
        surv = sum(1 for x in ar if x[8] == 0)
        p4 = sum(1 for x in ar if x[8] == 4)
        t100 = sum(1 for x in ar if x[6] - x[5] >= 100_000)
        escs = [x[7] for x in ar]
        med_e = int(statistics.median(escs))
        arm_med_esc[arm] = med_e
        arm_surv_rate[arm] = surv / len(ar)
        for x in ar:
            if x[8] == 0:
                arm_surv_c[arm][x[1]] += 1
        j816 = [x for x in ar if x[2] in (8, 16)]
        arm_j816_t100[arm] = max(
            sum(1 for x in ar if x[2] == j and x[6] - x[5] >= 100_000) / sum(1 for x in ar if x[2] == j)
            for j in (8, 16)
        )
        per_j = {}
        for J in JS:
            jr = [x for x in ar if x[2] == J]
            per_j[str(J)] = {
                "dp0": sum(1 for x in jr if x[8] == 0),
                "dp4": sum(1 for x in jr if x[8] == 4),
                "t100": sum(1 for x in jr if x[6] - x[5] >= 100_000),
                "med_esc": int(statistics.median(x[7] for x in jr)),
            }
        by_arm[str(arm)] = {
            "dp0": surv,
            "dp0_rate": round(surv / len(ar), 4),
            "dp0_ci": wilson95(surv, len(ar)),
            "dp4": p4,
            "t100": t100,
            "t100_rate": round(t100 / len(ar), 4),
            "med_esc": med_e,
            "j8_16_max_t100": round(arm_j816_t100[arm], 4),
            "by_j": per_j,
        }

    rng = random.Random(3104)
    diffs = {}
    for a, b in ((2, 0), (3, 0), (2, 1)):
        pt = (sum(arm_surv_c[a]) - sum(arm_surv_c[b])) / 1200.0
        bs = []
        for _ in range(2000):
            sa = sb = 0
            for _ in range(20):
                c = rng.randrange(20)
                sa += arm_surv_c[a][c]
                sb += arm_surv_c[b][c]
            bs.append((sa - sb) / 1200.0)
        bs.sort()
        diffs[f"{a}_minus_{b}"] = {
            "rd": round(pt, 4),
            "ci95": [round(bs[int(0.025 * len(bs))], 4), round(bs[int(0.975 * len(bs))], 4)],
        }

    esc_ratio_2 = arm_med_esc[0] / max(1, arm_med_esc[2])
    esc_ratio_3 = arm_med_esc[0] / max(1, arm_med_esc[3])
    supports = (
        arm_surv_rate[2] >= 0.98
        and arm_surv_rate[3] >= 0.98
        and arm_j816_t100[2] <= 0.01
        and arm_j816_t100[3] <= 0.01
        and esc_ratio_2 >= 50.0
        and esc_ratio_3 >= 50.0
    )
    refutes = (arm_surv_rate[2] < 0.80 and arm_surv_rate[3] < 0.80)
    verdict = "supports" if supports else ("refutes" if refutes else "inconclusive")

    out = {
        "ok": True,
        "task": "T-3104",
        "runs": len(rows),
        "pack_sha256": hashlib.sha256(b64.encode()).hexdigest()[:16],
        "verdict": verdict,
        "esc_reduction_vs_arm0": {"arm2": round(esc_ratio_2, 2), "arm3": round(esc_ratio_3, 2)},
        "surv_risk_diffs": diffs,
        "by_arm": by_arm,
        "verify_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
