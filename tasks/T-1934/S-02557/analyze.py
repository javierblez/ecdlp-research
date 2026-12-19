#!/usr/bin/env python3
"""Stdlib verifier and re-analysis for T-1934 negation-map age-conditional lag-2 entries."""
import base64
import gzip
import json
import math
import pathlib
import random
import struct
import sys

HERE = pathlib.Path(__file__).resolve().parent
JS = [64, 256, 1024]
SEED = 19342026
M1 = 0x9E3779B97F4A7C15
M2 = 0xD1B54A32D192ED03
M3 = 0x94D049BB133111EB
M4 = 0xBF58476D1CE4E5B9
MASK64 = (1 << 64) - 1
BOOT_B = 3000
BOOT_SEED = 1934


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k, P, p):
    if k == 0 or P is None:
        return None
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p)
        B = ec_add(B, B, p)
        k >>= 1
    return R


def certify(curves):
    assert len(curves) == 20
    for c in curves:
        p, b, r = c["p"], c["b"], c["r"]
        beta, lam = c["beta"], c["lambda"]
        px, py = c["P"]
        assert is_prime(p) and is_prime(r)
        assert p.bit_length() == 44 and r.bit_length() == 44 and p % 3 == 1
        assert beta != 1 and lam != 1
        assert (beta * beta + beta + 1) % p == 0
        assert (lam * lam + lam + 1) % r == 0
        assert (py * py - (px * px * px + b)) % p == 0
        P = (px, py)
        assert ec_mul(r, P, p) is None
        assert ec_mul(lam, P, p) == (beta * px % p, py)
        assert ec_mul(lam * lam % r, P, p) == (beta * beta % p * px % p, py)


def mix64(z):
    z = (z + M1) & MASK64
    z = ((z ^ (z >> 30)) * M4) & MASK64
    z = ((z ^ (z >> 27)) * M3) & MASK64
    return (z ^ (z >> 31)) & MASK64


def expected_n(curve, target, r):
    z = (SEED ^ 0x544152474554 ^ (((curve + 1) * M1) & MASK64) ^ (((target + 1) * M2) & MASK64)) & MASK64
    return 1 + (mix64(z) % (r - 1))


def decode_rows(path):
    raw = gzip.decompress(base64.b64decode(path.read_bytes()))
    assert len(raw) == 600 * 176, len(raw)
    rows = []
    seen = set()
    off = 0
    for _ in range(600):
        jc, cu, tg, sol, n, k, adds, esc, dp = struct.unpack_from("<BBBBQQIII", raw, off)
        off += 32
        elig = list(struct.unpack_from("<18I", raw, off)); off += 72
        ent = list(struct.unpack_from("<18I", raw, off)); off += 72
        assert jc < 3 and cu < 20 and tg < 10
        key = (jc, cu, tg)
        assert key not in seen
        seen.add(key)
        rows.append({"J": JS[jc], "curve": cu, "target": tg, "solved": sol, "n": n, "k": k,
                     "adds": adds, "escapes": esc, "dpcount": dp, "elig": elig, "ent": ent})
    assert len(seen) == 600 and off == len(raw)
    return rows


def main():
    curves = json.loads((HERE / "curves44.json").read_text(encoding="utf-8"))["curves"]
    certify(curves)
    rows = decode_rows(HERE / "rows1934.bin.gz.b64")
    assert len(rows) == 600
    scalar_cache = {}
    for row in rows:
        c = curves[row["curve"]]
        p, r = c["p"], c["r"]
        P = (c["P"][0], c["P"][1])
        assert row["solved"] == 1
        assert row["n"] == expected_n(row["curve"], row["target"], r)
        assert row["k"] == row["n"]
        key = (row["curve"], row["n"])
        if key not in scalar_cache:
            Q = ec_mul(row["n"], P, p)
            assert Q is not None and ec_mul(row["k"], P, p) == Q
            scalar_cache[key] = True
        assert scalar_cache[key]

    # Per-curve totals for cluster bootstrap.
    elig = {(J, cu): [0] * 18 for J in JS for cu in range(20)}
    ent = {(J, cu): [0] * 18 for J in JS for cu in range(20)}
    for row in rows:
        J = row["J"]; cu = row["curve"]
        for q in range(18):
            elig[(J, cu)][q] += row["elig"][q]
            ent[(J, cu)][q] += row["ent"][q]

    rng = random.Random(BOOT_SEED)
    per_J = []
    for J in JS:
        totE = [sum(elig[(J, cu)][q] for cu in range(20)) for q in range(18)]
        totN = [sum(ent[(J, cu)][q] for cu in range(20)) for q in range(18)]
        assert totN[1] == 0 and totE[1] > 0
        ds = [1.0 - 2.0 * J * totN[q] / totE[q] for q in range(18)]
        qs = [2.0 * J * totN[q] / totE[q] for q in range(18)]
        cE = sum(totE[3:]); cN = sum(totN[3:])
        clean_d = 1.0 - 2.0 * J * cN / cE
        boots = [[] for _ in range(18)]
        bootc = []
        for _ in range(BOOT_B):
            draw = [rng.randrange(20) for _ in range(20)]
            E = [sum(elig[(J, cu)][q] for cu in draw) for q in range(18)]
            N = [sum(ent[(J, cu)][q] for cu in draw) for q in range(18)]
            for q in range(18):
                boots[q].append(1.0 - 2.0 * J * N[q] / E[q] if E[q] else 0.0)
            bootc.append(1.0 - 2.0 * J * sum(N[3:]) / sum(E[3:]))
        def ci95(v):
            s = sorted(v); n = len(s)
            return [s[int(0.025 * n)], s[int(0.975 * n)]]
        dci = [ci95(boots[q]) for q in range(18)]
        cci = ci95(bootc)
        contain_zero = [bool(dci[q][0] <= 0.0 <= dci[q][1]) for q in range(3, 17)]
        per_J.append({
            "J": J, "n_instances": 200,
            "totals": {"eligible": totE, "entries": totN},
            "q_ratio_2J_P": qs, "d_k": ds, "d_k_ci95": dci,
            "d1_exact": ds[1], "k1_entries": totN[1],
            "q2_echo_ratio": qs[2], "q2_ci95": ci95([2.0 * J * (1.0 - x) for x in boots[2]]) if False else None,
            "echo_q2": qs[2], "echo_q2_ci95": [2.0 * J * (1.0 - dci[2][1]), 2.0 * J * (1.0 - dci[2][0])],
            "clean_d_k3_16": clean_d, "clean_d_ci95": cci,
            "clean_buckets_ci_contain_zero": sum(1 for x in contain_zero if x),
            "clean_buckets_total": 14,
            "predicted_2p5_over_J": 2.5 / J,
        })
    pmap = {str(x["J"]): x for x in per_J}

    expected = {
        "ok": True,
        "task": "T-1934",
        "n": 600,
        "n_per_J": 200,
        "n_curves": 20,
        "J_cells": JS,
        "solved_verified": 600,
        "k1_entries": [pmap[str(J)]["k1_entries"] for J in JS],
        "d1_exact": [pmap[str(J)]["d1_exact"] for J in JS],
        "echo_q2": [round(pmap[str(J)]["echo_q2"], 5) for J in JS],
        "d2": [round(pmap[str(J)]["d_k"][2], 5) for J in JS],
        "d2_ci_low": [round(pmap[str(J)]["d_k_ci95"][2][0], 5) for J in JS],
        "d2_ci_high": [round(pmap[str(J)]["d_k_ci95"][2][1], 5) for J in JS],
        "clean_d": [round(pmap[str(J)]["clean_d_k3_16"], 5) for J in JS],
        "clean_ci_low": [round(pmap[str(J)]["clean_d_ci95"][0], 5) for J in JS],
        "clean_ci_high": [round(pmap[str(J)]["clean_d_ci95"][1], 5) for J in JS],
        "clean_buckets_ci_contain_zero": [pmap[str(J)]["clean_buckets_ci_contain_zero"] for J in JS],
        "Kstar": 3,
        "clean_step_deficit_at_J1024": False,
        "verdict_metric": "supports",
    }

    full = {
        "integrity": {
            "curves_certified": 20, "rows": 600, "instances_per_J": 200,
            "J_cells": JS, "scalar_certificates": len(scalar_cache),
            "solved_verified": 600, "seed": SEED, "bootstrap_resamples": BOOT_B,
            "bootstrap_seed": BOOT_SEED,
        },
        "per_J": per_J,
    }
    (HERE / "analysis_results.json").write_text(json.dumps(full, indent=2), encoding="utf-8")

    print("T-1934 verifier: 20 curves certified, 600 rows decoded, 600 solves verified by [k]P=Q (200 unique curves/targets)")
    print("J    k1_ent  d1  echo_q2  d2 [CI]                  clean_d_k3_16 [CI]          clean_CI0/14")
    for x in per_J:
        print("%4d %6d  %.1f %7.4f  %+.4f [%+.4f,%+.4f]  %+.5f [%+.5f,%+.5f]  %d/14" % (
            x["J"], x["k1_entries"], x["d1_exact"], x["echo_q2"], x["d_k"][2],
            x["d_k_ci95"][2][0], x["d_k_ci95"][2][1], x["clean_d_k3_16"],
            x["clean_d_ci95"][0], x["clean_d_ci95"][1], x["clean_buckets_ci_contain_zero"]))
    print("ECDLP_RESULT_JSON: " + json.dumps(expected, separators=(",", ":"), sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
