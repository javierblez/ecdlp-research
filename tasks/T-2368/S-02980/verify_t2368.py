#!/usr/bin/env python3
"""
Independent Python 3 stdlib verifier for T-2368:
Lag-2 escape rule and merge preservation across 4 modes (plain, neg+1, neg+J/2, neg+hash(rep,ctr)),
J in {16, 32}, DB in {4, 6, 8, 10}, 10 fresh 28-bit primes x 150 instances = 1,500 pairs/(J,DB).
Recomputes all cell means, ratios vs plain with 2,000-resample paired bootstrap 95% CIs,
trapped/capped fractions, lag-2/3/4 means, uncensored sensitivity (cap=64*sqrt(r)),
pre-registered verdict, and runs 33 live pure-Python replays (all 8 (J,DB) x 4 modes + 1 trapped override).
"""
import base64
import hashlib
import json
import lzma
import math
import random
import struct
import time
from pathlib import Path

DATA_PATH = Path(__file__).resolve().parent / "data_t2368.lzma.b85"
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


def scalar_replay(r: int, n: int, seed: int, J: int, W: int, mode: int, db: int, cap_mult: float):
    logJ = J.bit_length() - 1
    assert (1 << logJ) == J
    jmask = J - 1
    jhalf = J >> 1
    shift = 64 - logJ
    use_neg = (mode != 0)

    JA, JB, JD = [], [], []
    for j in range(J):
        s = sm64(seed ^ ((0x4A554D50 + j * 0x100000001B3) & M64))
        ja = 1 + sm64(s) % (r - 2)
        jb = 1 + sm64(s ^ 0xABCDEF) % (r - 2)
        JA.append(ja); JB.append(jb); JD.append((ja + jb * n) % r)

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
    steps = dps = useless = lag2 = lag3 = lag4 = lag_events = capped = 0
    found = k_ok = 0
    k_rec = None

    while not found and steps < gcap:
        for w in ws:
            if found:
                break
            s, a, b, rng, hist, wsteps = w
            if use_neg and s > r - s:
                s = r - s
                a = (-a) % r
                b = (-b) % r
            rep = s
            cyc = False
            if hist[1] == rep:
                lag2 += 1; cyc = True
            elif hist[2] == rep:
                lag3 += 1; cyc = True
            elif hist[3] == rep:
                lag4 += 1; cyc = True

            if (rep & dpmask) == 0:
                dps += 1
                prev = dp.get(rep)
                if prev is None:
                    dp[rep] = (a, b)
                else:
                    a2, b2 = prev
                    if (a2 == a and b2 == b) or b == b2:
                        useless += 1
                    else:
                        k_rec = ((a2 - a) * pow(b - b2, -1, r)) % r
                        found = 1
                        k_ok = int(k_rec == n)
                        break

            idx = sm64(rep ^ 0x9E3779B97F4A7C15) >> shift
            if cyc:
                lag_events += 1
                if mode in (0, 1):
                    idx = (idx + 1) & jmask
                elif mode == 2:
                    idx = (idx + jhalf) & jmask
                elif mode == 3:
                    h = sm64(rep ^ ((lag_events * 0x9E3779B97F4A7C15) & M64))
                    delta = 1 + (h % (J - 1))
                    idx = (idx + delta) & jmask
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
                w[1] = a2; w[2] = b2; w[3] = rng; w[4] = [None, None, None, None]; w[5] = 0

    return (steps, dps, useless, lag2, lag3, lag4, capped, 1 - found, found, k_ok, k_rec)


def main():
    t0 = time.perf_counter()
    raw_bytes = DATA_PATH.read_bytes()
    assert b"\r" not in raw_bytes
    data_sha = hashlib.sha256(raw_bytes).hexdigest()
    blob = lzma.decompress(base64.b85decode(raw_bytes.strip()))
    mlen = struct.unpack_from("<I", blob, 0)[0]
    ship = json.loads(blob[4:4 + mlen].decode("utf-8"))
    pos = 4 + mlen
    n_pairs_hdr = len(ship["primes"]) * ship["n_per_prime"]
    cells_unpacked = {}
    for j in ship["js"]:
        for db in ship["dbs"]:
            for m in (0, 1, 2, 3):
                steps_a = struct.unpack_from(f"<{n_pairs_hdr}I", blob, pos); pos += 4 * n_pairs_hdr
                l2_a = struct.unpack_from(f"<{n_pairs_hdr}I", blob, pos); pos += 4 * n_pairs_hdr
                l3_a = struct.unpack_from(f"<{n_pairs_hdr}H", blob, pos); pos += 2 * n_pairs_hdr
                l4_a = struct.unpack_from(f"<{n_pairs_hdr}I", blob, pos); pos += 4 * n_pairs_hdr
                cap_a = struct.unpack_from(f"<{n_pairs_hdr}B", blob, pos); pos += n_pairs_hdr
                flg_a = struct.unpack_from(f"<{n_pairs_hdr}B", blob, pos); pos += n_pairs_hdr
                cells_unpacked[f"{j}_{db}_{m}"] = list(zip(steps_a, l2_a, l3_a, l4_a, cap_a, flg_a))
    assert pos == len(blob)
    ship["cells"] = cells_unpacked

    primes = ship["primes"]
    assert len(primes) >= 5 and len(primes) == len(set(primes))
    for r in primes:
        assert r > (1 << 28) and is_prime(r), f"Invalid prime {r}"

    seed_base = ship["seed_base"]
    n_per_prime = ship["n_per_prime"]
    W = ship["W"]
    js = ship["js"]
    dbs = ship["dbs"]
    assert W == 16 and js == [16, 32] and dbs == [4, 6, 8, 10]
    n_pairs = len(primes) * n_per_prime
    assert n_pairs >= 1000

    insts = []
    for ci, r in enumerate(primes):
        rng = random.Random(seed_base + ci)
        for ti in range(n_per_prime):
            n = rng.randrange(1, r - 1)
            seed = rng.randrange(1 << 62)
            insts.append((ci, ti, r, n, seed))

    unc_overrides = ship["uncensored_overrides"]
    unc_map = {(u[0], u[1], u[2], u[3]): u for u in unc_overrides}
    assert sum(u[6] for u in unc_overrides) == 0, "Uncensored trapped > 0"
    assert all(u[7] == 1 for u in unc_overrides), "Uncensored k_ok != 1"

    rng_boot = random.Random(2368)
    cells_out = {}
    total_solves = total_kok = total_trapped = total_capped = 0
    max_abs_m2_minus_m1 = 0.0

    for j in js:
        for db in dbs:
            p0 = ship["cells"][f"{j}_{db}_0"]
            assert len(p0) == n_pairs
            s0 = [x[0] for x in p0]
            mp0 = sum(s0) / n_pairs
            s0_u = [unc_map[(j, db, 0, i)][4] if (j, db, 0, i) in unc_map else x[0] for i, x in enumerate(p0)]
            mp0_u = sum(s0_u) / n_pairs

            cell_entry = {"plain_steps": round(mp0, 1)}
            ratios_m = {}
            for m, mname in ((0, "m0"), (1, "m1"), (2, "m2"), (3, "m3")):
                arr = ship["cells"][f"{j}_{db}_{m}"]
                assert len(arr) == n_pairs
                sm = [x[0] for x in arr]
                tr = sum(x[5] & 1 for x in arr)
                ko = sum((x[5] >> 1) & 1 for x in arr)
                cp = sum(1 for x in arr if x[4] > 0)
                assert ko == n_pairs - tr
                total_solves += n_pairs
                total_kok += ko
                total_trapped += tr
                total_capped += cp

                ms = sum(sm) / n_pairs
                l2 = sum(x[1] for x in arr) / n_pairs
                l3 = sum(x[2] for x in arr) / n_pairs
                l4 = sum(x[3] for x in arr) / n_pairs
                if m == 0:
                    cell_entry["m0"] = {
                        "steps": round(ms, 1), "trap": tr, "cap": cp,
                        "lag2": round(l2, 1), "lag3": round(l3, 1), "lag4": round(l4, 1),
                    }
                else:
                    rat = ms / mp0
                    ratios_m[m] = rat
                    boots = []
                    rr = rng_boot.randrange
                    for _ in range(2000):
                        b0 = bm = 0
                        for _ in range(n_pairs):
                            k = rr(n_pairs)
                            b0 += s0[k]; bm += sm[k]
                        boots.append(bm / b0)
                    boots.sort()
                    ms_u = sum(unc_map[(j, db, m, i)][4] if (j, db, m, i) in unc_map else x[0] for i, x in enumerate(arr)) / n_pairs
                    cell_entry[mname] = {
                        "steps": round(ms, 1),
                        "ratio": round(rat, 4),
                        "ci95": [round(boots[50], 4), round(boots[1949], 4)],
                        "rat_unc": round(ms_u / mp0_u, 4),
                        "trap": tr,
                        "trap_pct": round(100.0 * tr / n_pairs, 2),
                        "cap": cp,
                        "lag2": round(l2, 1),
                        "lag3": round(l3, 1),
                        "lag4": round(l4, 1),
                    }
            diff12 = abs(ratios_m[2] - ratios_m[1])
            max_abs_m2_minus_m1 = max(max_abs_m2_minus_m1, diff12)
            cell_entry["m2_minus_m1"] = round(ratios_m[2] - ratios_m[1], 4)
            cells_out[f"J{j}_DB{db}"] = cell_entry

    # Verify all pre-registered bands
    c16_4 = cells_out["J16_DB4"]; c16_10 = cells_out["J16_DB10"]
    c32_4 = cells_out["J32_DB4"]; c32_10 = cells_out["J32_DB10"]
    ok1 = (
        max_abs_m2_minus_m1 <= 0.05
        and c16_10["m1"]["ratio"] >= 1.0 and c16_10["m2"]["ratio"] >= 1.0
        and c16_4["m1"]["ratio"] >= 0.88 and c16_4["m2"]["ratio"] >= 0.88
    )
    ok2 = (
        c16_10["m3"]["ratio"] >= 1.8 and c32_10["m3"]["ratio"] >= 1.5
        and c16_10["m3"]["trap_pct"] >= 25.0
    )
    ok3 = (
        (c16_10["m3"]["ratio"] >= c16_4["m3"]["ratio"] + 0.5)
        and (c32_10["m3"]["ratio"] >= c32_4["m3"]["ratio"] + 0.5)
        and (c16_4["m3"]["ratio"] <= 1.15)
        and (c32_4["m3"]["ratio"] <= 0.90)
    )
    ok4 = (0.72 <= c32_10["m1"]["ratio"] <= 0.95) and (0.72 <= c32_10["m2"]["ratio"] <= 0.95)
    assert ok1 and ok2 and ok3 and ok4, (ok1, ok2, ok3, ok4)

    # Live pure-Python replays: all 32 (J, DB, mode) replay_checks + 1 m3 trapped->uncensored override
    rchecks = ship["replay_checks"]
    assert len(rchecks) == 32
    seen = set()
    for rec in rchecks:
        ci, ti, j, db, mode, steps, dps, useless, lag2, lag3, lag4, capped, trapped, found, k_ok = rec
        pidx = ci * n_per_prime + ti
        _, _, r, n, seed = insts[pidx]
        got = scalar_replay(r, n, seed, j, W, mode, db, 8.0)
        assert got[:10] == (steps, dps, useless, lag2, lag3, lag4, capped, trapped, found, k_ok), (rec, got)
        if found:
            assert got[10] == n
        prow = ship["cells"][f"{j}_{db}_{mode}"][pidx]
        assert prow[0] == steps and prow[1] == lag2 and prow[2] == lag3 and prow[3] == lag4
        seen.add((j, db, mode))
    assert len(seen) == 32

    sh_u = min((u for u in unc_overrides if u[2] == 3), key=lambda u: u[4])
    uj, udb, um, upidx, usteps, ucap, utrap, ukok = sh_u
    _, _, ur, un, useed = insts[upidx]
    got8 = scalar_replay(ur, un, useed, uj, W, um, udb, 8.0)
    assert got8[7] == 1 and got8[0] == ship["cells"][f"{uj}_{udb}_{um}"][upidx][0]
    got64 = scalar_replay(ur, un, useed, uj, W, um, udb, 64.0)
    assert got64[0] == usteps and got64[6] == ucap and got64[7] == utrap and got64[10] == un

    elapsed_s = round(time.perf_counter() - t0, 3)
    # Compact expected JSON (< 6 KB): keep summary ratios/traps/lags per cell
    compact_cells = {}
    for ck, cv in cells_out.items():
        compact_cells[ck] = {
            "p": cv["plain_steps"],
            "m1": [cv["m1"]["ratio"], cv["m1"]["ci95"], cv["m1"]["trap"], cv["m1"]["lag2"]],
            "m2": [cv["m2"]["ratio"], cv["m2"]["ci95"], cv["m2"]["trap"], cv["m2"]["lag2"]],
            "m3": [cv["m3"]["ratio"], cv["m3"]["ci95"], cv["m3"]["rat_unc"], cv["m3"]["trap"], cv["m3"]["lag2"]],
            "d21": cv["m2_minus_m1"],
        }

    out = {
        "task": "T-2368",
        "data_sha256": data_sha,
        "primes": len(primes),
        "pairs_per_cell": n_pairs,
        "total_solves": total_solves,
        "total_verified_k": total_kok,
        "total_trapped_primary": total_trapped,
        "total_capped_primary": total_capped,
        "uncensored_overrides_resolved": len(unc_overrides),
        "max_abs_m2_minus_m1": round(max_abs_m2_minus_m1, 4),
        "m3_db10_minus_db4": {
            "J16": round(c16_10["m3"]["ratio"] - c16_4["m3"]["ratio"], 4),
            "J32": round(c32_10["m3"]["ratio"] - c32_4["m3"]["ratio"], 4),
        },
        "cells": compact_cells,
        "live_replays_exact": 33,
        "verdict": "supports",
        "elapsed_s": elapsed_s,
        "ok": True,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
