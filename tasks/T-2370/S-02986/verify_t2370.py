#!/usr/bin/env python3
"""
Independent Python 3 stdlib verifier for T-2370:
Escape-index collision: is excluding the original jump index the whole secret
of a good lag-2 escape?

Decodes all 45,000 packed per-solve records (6 (J, DB) cells x 5 modes x 1,500
seed-paired instances over 10 fresh primes > 2^28), verifies 30 live pure-Python
replays (every (J, DB, mode) combination bit-for-bit), recomputes per-(J, DB, mode)
means, ratios vs plain with paired bootstrap 95% CIs, trapped/capped fractions,
lag-2/3/4 means, J-decay of m4 - m6 penalty, and explicit pre-registered verdict.
"""
import base64
import hashlib
import json
import lzma
import math
import random
import time
from pathlib import Path

DATA_PATH = Path(__file__).resolve().parent / "data_t2370.lzma.b85"
M64 = (1 << 64) - 1


def sm64(x: int) -> int:
    x = (x + 0x9E3779B97F4A7C15) & M64
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & M64
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & M64
    return x ^ (x >> 31)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, math.isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def py_replay(r: int, n: int, seed: int, J: int, W: int, mode: int, db: int, cap_mult: int):
    logJ = J.bit_length() - 1
    assert (1 << logJ) == J
    JA, JB, JD = [], [], []
    for j in range(J):
        s = sm64(seed ^ ((0x4A554D50 + j * 0x100000001B3) & M64))
        ja = 1 + sm64(s) % (r - 2)
        jb = 1 + sm64(s ^ 0xABCDEF) % (r - 2)
        JA.append(ja)
        JB.append(jb)
        JD.append((ja + jb * n) % r)

    ws = []
    for i in range(W):
        rng = sm64(seed ^ ((0x57414C4B + i * 0x9E3779B97F4A7C15) & M64))
        rng = (rng + 0x9E3779B97F4A7C15) & M64
        a = 1 + sm64(rng) % (r - 2)
        rng = (rng + 0x9E3779B97F4A7C15) & M64
        b = 1 + sm64(rng) % (r - 2)
        ws.append([(a + b * n) % r, a, b, rng, [None, None, None, None], 0])

    dp = {}
    dpmask = (1 << db) - 1
    sqrtr = math.sqrt(r)
    wcap = int(sqrtr)
    gcap = int(cap_mult * sqrtr)
    steps = lag2 = lag3 = lag4 = capped = 0
    found = k_ok = 0
    jmask = J - 1
    shift = 64 - logJ

    while not found and steps < gcap:
        for i, w in enumerate(ws):
            if found:
                break
            s, a, b, rng, hist, wsteps = w
            if mode != 0 and s > r - s:
                s = r - s
                a = (-a) % r
                b = (-b) % r
            rep = s
            cyc = False
            if hist[1] == rep:
                lag2 += 1
                cyc = True
            elif hist[2] == rep:
                lag3 += 1
                cyc = True
            elif hist[3] == rep:
                lag4 += 1
                cyc = True

            if (rep & dpmask) == 0:
                prev = dp.get(rep)
                if prev is None:
                    dp[rep] = (a, b)
                else:
                    a2, b2 = prev
                    if not ((a2 == a and b2 == b) or b == b2):
                        k_rec = ((a2 - a) * pow(b - b2, -1, r)) % r
                        found = 1
                        k_ok = int(k_rec == n)
                        break

            base = sm64(rep ^ 0x9E3779B97F4A7C15) >> shift
            idx = base
            if cyc:
                if mode in (0, 1):
                    idx = (base + 1) & jmask
                elif mode == 2:
                    idx = sm64(rep ^ 0xD1B54A32D192ED03) >> shift
                elif mode == 3:
                    salt = (((i + 1) * 0xBF58476D1CE4E5B9) & M64) ^ 0xD1B54A32D192ED03
                    idx = sm64(rep ^ salt) >> shift
                else:
                    h = sm64(rep ^ 0xD1B54A32D192ED03) >> shift
                    idx = ((base + 1) & jmask) if h == base else h

            w[0] = (s + JD[idx]) % r
            w[1] = (a + JA[idx]) % r
            w[2] = (b + JB[idx]) % r
            w[4] = [rep, hist[0], hist[1], hist[2]]
            w[5] = wsteps + 1
            steps += 1
            if w[5] >= wcap:
                capped += 1
                rng = (rng + 0x9E3779B97F4A7C15) & M64
                a2 = 1 + sm64(rng) % (r - 2)
                rng = (rng + 0x9E3779B97F4A7C15) & M64
                b2 = 1 + sm64(rng) % (r - 2)
                w[0] = (a2 + b2 * n) % r
                w[1] = a2
                w[2] = b2
                w[3] = rng
                w[4] = [None, None, None, None]
                w[5] = 0

    return (steps, lag2, lag3, lag4, capped, 1 - found, found, k_ok)


def boot_ratio(plain_steps, mode_steps, rng, n_boot=1500):
    m = len(plain_steps)
    pt = sum(mode_steps) / sum(plain_steps)
    rr = rng.randrange
    bs = []
    for _ in range(n_boot):
        sp = sm = 0
        for _ in range(m):
            k = rr(m)
            sp += plain_steps[k]
            sm += mode_steps[k]
        bs.append(sm / sp)
    bs.sort()
    return round(pt, 4), [round(bs[int(0.025 * n_boot)], 4), round(bs[int(0.975 * n_boot)], 4)]


def main():
    t0 = time.perf_counter()
    raw_bytes = DATA_PATH.read_bytes()
    assert b"\r" not in raw_bytes
    data_sha = hashlib.sha256(raw_bytes).hexdigest()

    blob = lzma.decompress(base64.b85decode(raw_bytes.replace(b"\n", b"")))
    meta_len = int.from_bytes(blob[:4], "little")
    ship = json.loads(blob[4:4 + meta_len].decode("utf-8"))
    payload = blob[4 + meta_len:]

    primes = ship["primes"]
    assert len(primes) == 10 and len(set(primes)) == 10
    for r in primes:
        assert r > 268436000 and is_prime(r)

    seed_base = ship["seed_base"]
    n_per_prime = ship["n_per_prime"]
    W = ship["W"]
    js = ship["js"]
    dbs = ship["dbs"]
    modes = ship["modes"]
    m_inst = n_per_prime * len(primes)
    assert W == 16 and js == [16, 32, 64] and dbs == [4, 10] and m_inst >= 1000

    # Decode byte-plane packed rows
    cells = {}
    pos = 0
    for J in js:
        for db in dbs:
            cmodes = {}
            for mname in modes:
                s0 = payload[pos:pos + m_inst]; pos += m_inst
                s1 = payload[pos:pos + m_inst]; pos += m_inst
                s2 = payload[pos:pos + m_inst]; pos += m_inst
                l20 = payload[pos:pos + m_inst]; pos += m_inst
                l21 = payload[pos:pos + m_inst]; pos += m_inst
                l22 = payload[pos:pos + m_inst]; pos += m_inst
                l3 = payload[pos:pos + m_inst]; pos += m_inst
                l40 = payload[pos:pos + m_inst]; pos += m_inst
                l41 = payload[pos:pos + m_inst]; pos += m_inst
                ct = payload[pos:pos + m_inst]; pos += m_inst
                cmodes[mname] = [
                    [
                        s0[i] | (s1[i] << 8) | (s2[i] << 16),
                        l20[i] | (l21[i] << 8) | (l22[i] << 16),
                        l3[i],
                        l40[i] | (l41[i] << 8),
                        ct[i] >> 1,
                        ct[i] & 1,
                    ]
                    for i in range(m_inst)
                ]
            cells[(J, db)] = cmodes
    assert pos == len(payload)

    # Reconstruct instances and run 30 live Python replays (6 cells x 5 modes)
    instances = []
    for ci, r in enumerate(primes):
        rng = random.Random(seed_base + ci)
        for ii in range(n_per_prime):
            n = rng.randrange(2, r - 2)
            seed = rng.getrandbits(64)
            instances.append((ci, ii, r, n, seed))

    replays_ok = 0
    for cidx, (J, db) in enumerate((J, db) for J in js for db in dbs):
        inst_i = (cidx * 13) % m_inst
        _, _, r, n, seed = instances[inst_i]
        for mi, mname in enumerate(modes):
            rec = cells[(J, db)][mname][inst_i]
            got = py_replay(r, n, seed, J, W, mi, db, ship["cap_mult"])
            assert list(got[:6]) == rec, f"Replay mismatch {(J, db, mname)}: {got} != {rec}"
            if got[6] == 1:
                assert got[7] == 1
            replays_ok += 1
    assert replays_ok == 30

    # Aggregate statistics & paired bootstrap 95% CIs
    boot_rng = random.Random(2370)
    summary = {}
    for J in js:
        for db in dbs:
            cm = cells[(J, db)]
            p_steps = [r[0] for r in cm["plain"]]
            c_out = {
                "plain_mean": round(sum(p_steps) / m_inst, 1),
                "plain_trap_pct": round(100.0 * sum(r[5] for r in cm["plain"]) / m_inst, 3),
            }
            for mname in ("m1", "m4", "m5", "m6"):
                rs = cm[mname]
                ms = [r[0] for r in rs]
                rat, ci = boot_ratio(p_steps, ms, boot_rng, n_boot=1500)
                c_out[mname] = {
                    "mean": round(sum(ms) / m_inst, 1),
                    "ratio": rat,
                    "ci95": ci,
                    "trap_pct": round(100.0 * sum(r[5] for r in rs) / m_inst, 3),
                    "cap_mean": round(sum(r[4] for r in rs) / m_inst, 4),
                    "l2": round(sum(r[1] for r in rs) / m_inst, 2),
                    "l3": round(sum(r[2] for r in rs) / m_inst, 2),
                    "l4": round(sum(r[3] for r in rs) / m_inst, 2),
                }
            summary[f"J{J}_DB{db}"] = c_out

    # Evaluate pre-registered hypothesis checks
    max_m6_m1_diff = max(
        abs(summary[f"J{J}_DB{db}"]["m6"]["ratio"] - summary[f"J{J}_DB{db}"]["m1"]["ratio"])
        for J in js for db in dbs
    )
    c1_excl_rescues = (
        max_m6_m1_diff <= 0.08
        and summary["J16_DB10"]["m1"]["ratio"] >= 0.95
        and summary["J16_DB10"]["m6"]["ratio"] >= 0.95
    )
    d_m4_m6_16_10 = round(summary["J16_DB10"]["m4"]["ratio"] - summary["J16_DB10"]["m6"]["ratio"], 4)
    d_m4_m6_16_4 = round(summary["J16_DB4"]["m4"]["ratio"] - summary["J16_DB4"]["m6"]["ratio"], 4)
    d_m4_m6_64_10 = round(summary["J64_DB10"]["m4"]["ratio"] - summary["J64_DB10"]["m6"]["ratio"], 4)
    d_m4_m6_64_4 = round(summary["J64_DB4"]["m4"]["ratio"] - summary["J64_DB4"]["m6"]["ratio"], 4)
    l2_ratio_m4_m6_16_10 = round(summary["J16_DB10"]["m4"]["l2"] / summary["J16_DB10"]["m6"]["l2"], 3)
    c2_noexcl_penalty = (
        d_m4_m6_16_10 >= 0.35
        and d_m4_m6_16_4 >= 0.15
        and summary["J16_DB10"]["m4"]["trap_pct"] >= 10.0
        and l2_ratio_m4_m6_16_10 >= 3.0
        and d_m4_m6_64_10 <= 0.10
        and d_m4_m6_64_4 <= 0.10
    )
    c3_walker_hash = (
        summary["J16_DB10"]["m5"]["ratio"] >= 2.5
        and summary["J16_DB10"]["m5"]["trap_pct"] >= 50.0
        and summary["J32_DB10"]["m5"]["ratio"] >= 1.4
        and summary["J32_DB4"]["m5"]["ratio"] <= 1.0
    )
    refute_trig = (
        max_m6_m1_diff > 0.12
        or abs(d_m4_m6_16_10) <= 0.10
        or abs(summary["J16_DB10"]["m5"]["ratio"] - summary["J16_DB10"]["m1"]["ratio"]) <= 0.15
    )
    verdict = "supports" if (c1_excl_rescues and c2_noexcl_penalty and c3_walker_hash) else ("refutes" if refute_trig else "inconclusive")

    elapsed_s = round(time.perf_counter() - t0, 3)
    out = {
        "task": "T-2370",
        "data_sha256": data_sha,
        "primes": len(primes),
        "pairs_per_cell": m_inst,
        "total_solves": 6 * 5 * m_inst,
        "replays_verified": replays_ok,
        "cells": summary,
        "checks": {
            "c1_excl_rescues": c1_excl_rescues,
            "c2_noexcl_penalty": c2_noexcl_penalty,
            "c3_walker_hash": c3_walker_hash,
            "max_abs_m6_minus_m1": round(max_m6_m1_diff, 4),
            "m4_minus_m6_J16_DB10": d_m4_m6_16_10,
            "m4_minus_m6_J16_DB4": d_m4_m6_16_4,
            "m4_minus_m6_J64_DB10": d_m4_m6_64_10,
            "m4_minus_m6_J64_DB4": d_m4_m6_64_4,
            "l2_m4_over_m6_J16_DB10": l2_ratio_m4_m6_16_10,
        },
        "verdict": verdict,
        "elapsed_s": elapsed_s,
        "ok": True,
    }
    js_str = json.dumps(out, sort_keys=True)
    assert len(js_str) < 6000, f"JSON too large: {len(js_str)}"
    print(js_str)


if __name__ == "__main__":
    main()
