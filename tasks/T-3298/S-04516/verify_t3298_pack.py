#!/usr/bin/env python3
"""T-3298 synthesis verifier (pure stdlib): rebuild the L=1 / L=4 / L=16 comparison from the
published per-solve rows of S-04091 (min_l_pack.b64), then add two diagnostics.

Pack layout (zlib of base64 text): 20 j=0 curve headers of 56 bytes ("<QQQQQQQ": p, b, r, px,
py, beta, lam), 20 j=1728 curve headers of 64 bytes ("<QQQQQQQQ": p, a, r, px, py, ip, lam,
cof), then 4,320 solve rows of 32 bytes ("<BBBBBBQQLLH": g, ci, ti, jt, L, sol, adds, rk,
esc, l2, caps).

  A. Every recovered scalar equals the published secret and [k]P = Q holds (480 targets).
  B. Per-cell table, escape hazards, the paired 20-curve cluster intervals, the rule.
  C. Diagnostic 1: probability of the observed cap restarts under an ideal geometric trail
     model (a conditional diagnostic, not a proof of cause).
  D. Diagnostic 2: escape hazards of L=1 and L=4 relative to the L=16 reference.
"""
import base64
import hashlib
import json
import math
import random
import struct
import time
import zlib
from fractions import Fraction

MR = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
CELLS = [(2, 16), (2, 32), (2, 64), (4, 8), (4, 16), (4, 32), (6, 8), (6, 16), (6, 32)]
LS = (1, 4, 16)
PACK_SHA = "786dba65dc50db0f"
DB = 12


def is_prime(n):
    if n < 2:
        return False
    for p in MR:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(p, a, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        s = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        s = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (s * s - x1 - x2) % p
    return (x3, (s * (x1 - x3) - y1) % p)


def ec_mul(p, a, k, P):
    R, A = None, P
    while k:
        if k & 1:
            R = ec_add(p, a, R, A)
        A = ec_add(p, a, A, A)
        k >>= 1
    return R


def secret(g, ci, ti, r):
    h = hashlib.sha256(("MINL_TARGET_%d_%d_%d" % (g, ci, ti)).encode("ascii")).digest()
    return 1 + int.from_bytes(h, "big") % (r - 1)


def cluster_ci(curve_deltas, seed):
    """Paired mean and 95 percent cluster-bootstrap interval (20 curves resampled)."""
    rng = random.Random(seed)
    means = []
    for _ in range(2000):
        vals = []
        for _ in range(20):
            vals.extend(curve_deltas[rng.randrange(20)])
        means.append(sum(vals) / len(vals))
    means.sort()
    flat = [x for lst in curve_deltas for x in lst]
    return sum(flat) / len(flat), [means[50], means[1950]]


def poisson_tail(mean, k):
    """P(X >= k) for Poisson(mean): the series from the term k upward."""
    if mean <= 0.0:
        return 0.0
    term = math.exp(-mean) * mean ** k / math.factorial(k)
    total, i = term, k
    while term > 1e-18 * total and i < k + 200:
        i += 1
        term *= mean / i
        total += term
    return total


def main():
    t0 = time.perf_counter()
    b64 = open("min_l_pack.b64").read().strip()
    assert hashlib.sha256(b64.encode()).hexdigest().startswith(PACK_SHA)
    raw = zlib.decompress(base64.b64decode(b64))
    curves = {2: [], 6: [], 4: []}
    pos = 0
    for _ in range(20):
        p, b, r, px, py, beta, lam = struct.unpack_from("<QQQQQQQ", raw, pos)
        pos += 56
        assert is_prime(p) and is_prime(r) and p % 3 == 1 and (p + 1 - r) ** 2 <= 4 * p
        assert (py * py - (px ** 3 + b)) % p == 0 and ec_mul(p, 0, r, (px, py)) is None
        assert pow(beta, 3, p) == 1 and beta != 1 and pow(lam, 3, r) == 1 and lam != 1
        curves[2].append((p, 0, b, r, (px, py)))
    for _ in range(20):
        p, a, r, px, py, ip, lam, cof = struct.unpack_from("<QQQQQQQQ", raw, pos)
        pos += 64
        assert is_prime(p) and is_prime(r) and (p + 1 - cof * r) ** 2 <= 4 * p
        assert (py * py - (px ** 3 + a * px)) % p == 0 and ec_mul(p, a, r, (px, py)) is None
        curves[4].append((p, a, 0, r, (px, py)))
    rows = {}
    ec_ok = 0
    while pos < len(raw):
        g, ci, ti, jt, L, sol, adds, rk, esc, l2, caps = struct.unpack_from("<BBBBBBQQLLH", raw, pos)
        pos += 32
        assert (g, jt) in CELLS and L in LS and sol == 1 and (g, jt, L, ci, ti) not in rows
        p, a, bb, r, P = (curves[4] if g == 4 else curves[2])[ci]
        assert rk == secret(g, ci, ti, r)
        rows[(g, jt, L, ci, ti)] = (adds, esc, caps)
    assert len(rows) == 4320
    for g, ci, ti in {(k[0], k[3], k[4]) for k in rows}:
        p, a, bb, r, P = (curves[4] if g == 4 else curves[2])[ci]
        sec = secret(g, ci, ti, r)
        Q = ec_mul(p, a, sec, P)
        assert Q is not None and (Q[1] * Q[1] - (Q[0] ** 3 + a * Q[0] + bb)) % p == 0
        assert ec_mul(p, a, sec, P) == Q
        ec_ok += 1
    assert ec_ok == 480

    table, haz, ratio, delta, caps_total = {}, {}, {}, {}, {1: 0, 4: 0, 16: 0}
    adds_total = 0
    caps_cells = {1: [], 4: [], 16: []}
    for g, jt in CELLS:
        cl = curves[4] if g == 4 else curves[2]
        pe = 1e6 / (g * jt)
        means = {}
        for L in LS:
            rs = [rows[(g, jt, L, ci, ti)] for ci in range(20) for ti in range(8)]
            adds = [x[0] for x in rs]
            adds_total += sum(adds)
            ratios = [rows[(g, jt, L, ci, ti)][0] / math.sqrt(cl[ci][3]) for ci in range(20) for ti in range(8)]
            means[L] = sum(ratios) / 160
            epm = 1e6 * sum(x[1] for x in rs) / sum(adds)
            caps = sum(x[2] for x in rs)
            caps_total[L] += caps
            if caps:
                caps_cells[L].append("g%d_j%d" % (g, jt))
            table["g%d_j%d_L%d" % (g, jt, L)] = [round(means[L], 4), round(epm, 1), caps]
            haz[(g, jt, L)] = epm / pe
        ratio["g%d_j%d" % (g, jt)] = means[1] / means[16]
        cd = [[(rows[(g, jt, 1, ci, ti)][0] - rows[(g, jt, 16, ci, ti)][0]) / math.sqrt(cl[ci][3]) for ti in range(8)]
              for ci in range(20)]
        dm, dci = cluster_ci(cd, 8000 + 100 * g + jt)
        delta["g%d_j%d" % (g, jt)] = [round(dm, 4), [round(dci[0], 4), round(dci[1], 4)]]
    h1 = {c: haz[(c[0], c[1], 1)] for c in CELLS}
    h4 = {c: haz[(c[0], c[1], 4)] for c in CELLS}
    h16 = {c: haz[(c[0], c[1], 16)] for c in CELLS}
    c_zero = caps_total[1] == 0
    c_l1_esc = all(0.95 <= v <= 1.12 for v in h1.values())
    c_l1_l16 = all(0.85 <= v <= 1.15 for v in ratio.values())
    c_l4_esc = all(0.97 <= v <= 1.05 for v in h4.values())
    n_hi = sum(v > 1.30 for v in ratio.values())
    pre = "supports" if (c_zero and c_l1_esc and c_l1_l16 and c_l4_esc) else ("refutes" if (caps_total[1] > 5 or n_hi >= 2) else "inconclusive")

    # C. Conditional diagnostic under the ideal geometric trail model.
    mean_len = 2 ** DB
    trails_est = adds_total / mean_len
    g2j16_l1_adds = sum(rows[(2, 16, 1, ci, ti)][0] for ci in range(20) for ti in range(8))
    trails_cell = g2j16_l1_adds / mean_len
    diag = {}
    for cap_mult in (20, 40):
        p_cap = (1.0 - 1.0 / mean_len) ** (cap_mult * mean_len)
        diag["cap_%d" % cap_mult] = {
            "p_capped_trail": float("%.3e" % p_cap),
            "expected_caps_all": float("%.3e" % (trails_est * p_cap)),
            "p_ge_3_all": float("%.3e" % poisson_tail(trails_est * p_cap, 3)),
            "p_ge_2_g2j16_l1": float("%.3e" % poisson_tail(trails_cell * p_cap, 2)),
        }
    out = {
        "ok": True, "task": "T-3298", "no_speedup_claim": True,
        "pack_sha256": PACK_SHA, "solves": len(rows), "scalars_ok": 4320, "ec_ok": ec_ok,
        "pre_registered_verdict": pre,
        "checks": {"l1_zero_caps": c_zero, "l1_esc_95_112": c_l1_esc, "l1_over_l16_85_115": c_l1_l16, "l4_esc_97_105": c_l4_esc},
        "caps": {"1": caps_total[1], "4": caps_total[4], "16": caps_total[16]},
        "caps_cells": {"1": caps_cells[1], "4": caps_cells[4]},
        "l1_esc_ratio_max": round(max(h1.values()), 4), "l1_esc_ratio_min": round(min(h1.values()), 4),
        "l4_esc_max": round(max(h4.values()), 4), "l16_esc_g6_j8": round(h16[(6, 8)], 4),
        "l1_over_l16_range": [round(min(ratio.values()), 4), round(max(ratio.values()), 4)],
        "l1_over_l16_max_cell": max(ratio, key=ratio.get),
        "l4_over_l16_esc_max_dev": round(max(abs(h4[c] / h16[c] - 1) for c in CELLS), 4),
        "l1_over_l16_esc_max_dev": round(max(abs(h1[c] / h16[c] - 1) for c in CELLS), 4),
        "delta_l1_minus_l16": delta,
        "adds_total": adds_total, "trails_est": int(trails_est),
        "cap_diagnostic": diag,
        "verify_s": round(time.perf_counter() - t0, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
