#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for T-3037 (4-arm G_6 escape-rule intervention)."""
import base64
import collections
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
    b64 = open("t3037_pack.b64", "r").read().strip()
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
        assert 12000 + 100 * ji <= table < 12000 + 100 * (ji + 1)
        assert (table - (12000 + 100 * ji)) // 5 == ci
        assert 0 <= dp <= 128
        key = (arm, ci, J, table, sidx)
        assert key not in seen
        seen.add(key)
        rows.append((arm, ci, J, table, sidx, l8, l16, e16, dp))
    assert pos == len(raw) and len(rows) == 4800

    by_arm = {}
    arm_trap100 = {a: 0 for a in ARMS}
    arm_curve = {a: [0] * 20 for a in ARMS}
    arm_j16_rate = {}

    for arm in ARMS:
        ar = [x for x in rows if x[0] == arm]
        t100 = sum(1 for x in ar if x[6] - x[5] >= 100_000)
        t500 = sum(1 for x in ar if x[6] - x[5] >= 500_000)
        p12 = sum(1 for x in ar if x[8] == 6 and 1_200_000 <= x[6] - x[5] <= 1_450_000)
        p22 = sum(1 for x in ar if x[8] == 6 and 2_500_000 <= x[6] - x[5] <= 2_800_000)
        nontrap_esc = [x[7] for x in ar if x[6] - x[5] < 100_000]
        arm_trap100[arm] = t100
        for x in ar:
            if x[6] - x[5] >= 100_000:
                arm_curve[arm][x[1]] += 1
        j16r = [x for x in ar if x[2] >= 16]
        arm_j16_rate[arm] = sum(1 for x in j16r if x[6] - x[5] >= 100_000) / len(j16r)
        per_j = {}
        for J in JS:
            jr = [x for x in ar if x[2] == J]
            jt = sum(1 for x in jr if x[6] - x[5] >= 100_000)
            per_j[str(J)] = {"t100": jt, "rate": round(jt / len(jr), 4)}
        by_arm[str(arm)] = {
            "t100": t100,
            "rate100": round(t100 / len(ar), 4),
            "ci95": wilson95(t100, len(ar)),
            "t500": t500,
            "j16_rate": round(arm_j16_rate[arm], 5),
            "p12": p12,
            "p22": p22,
            "med_esc_clean": int(statistics.median(nontrap_esc)) if nontrap_esc else 0,
            "by_j": per_j,
        }

    # Curve-cluster bootstrap paired risk ratios vs Arm 0
    rng = random.Random(3037)
    rr = {}
    rr_vals = {}
    for arm in (1, 2, 3):
        pt = arm_trap100[arm] / arm_trap100[0] if arm_trap100[0] > 0 else 0.0
        boots = []
        for _ in range(2000):
            s0 = sa = 0
            for _ in range(20):
                c = rng.randrange(20)
                s0 += arm_curve[0][c]
                sa += arm_curve[arm][c]
            if s0 > 0:
                boots.append(sa / s0)
        boots.sort()
        rr_vals[arm] = pt
        rr[f"{arm}_vs_0"] = {
            "rr": round(pt, 5),
            "ci95": [round(boots[int(0.025 * len(boots))], 5), round(boots[int(0.975 * len(boots))], 5)],
        }

    supports = (
        rr_vals[1] >= 0.50
        and rr_vals[2] <= 0.10
        and rr_vals[3] <= 0.10
        and arm_j16_rate[2] <= 0.005
        and arm_j16_rate[3] <= 0.005
    )
    refutes = rr_vals[2] > 0.50 and rr_vals[3] > 0.50
    verdict = "supports" if supports else ("refutes" if refutes else "inconclusive")

    out = {
        "ok": True,
        "task": "T-3037",
        "runs": len(rows),
        "pack_sha256": hashlib.sha256(b64.encode()).hexdigest()[:16],
        "verdict": verdict,
        "by_arm": by_arm,
        "risk_ratios": rr,
        "verify_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
