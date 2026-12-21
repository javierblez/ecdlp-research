"""Stdlib verifier for T-3460 packed rows and 240 visited-state oracle checks."""

import base64
import hashlib
import json
import math
import struct
import sys
import time
import zlib

MASK = (1 << 64) - 1
GAMMA = 0x9E3779B97F4A7C15
MUL1 = 0xBF58476D1CE4E5B9
MUL2 = 0x94D049BB133111EB
MASTER_SEED = 0x3460B2A5C3D4E5F6
PRIMES = (4194301, 16777213)
MS = (4, 64)
TABLES = 30
PAIRS = 50
BOOTSTRAPS = 2000
BOOTSTRAP_SEED = 0x3460B007
RANDOM_MAP_LIMIT = math.sqrt(math.pi / 2.0)
SUPPORT_THRESHOLD = 1.15 * RANDOM_MAP_LIMIT
CONTRAST_BAND = 0.15
ARM_SPLITMIX = 0
ARM_BLAKE2S = 1
EXPECTED_ROWS_SHA256 = "163ef8f8d65b2fb5ea66b2b632694e8db23e60e077ee9d4d0b174187ce397e20"


def mix64(value):
    z = (value + GAMMA) & MASK
    z = ((z ^ (z >> 30)) * MUL1) & MASK
    z = ((z ^ (z >> 27)) * MUL2) & MASK
    return (z ^ (z >> 31)) & MASK


class SplitMix64:
    __slots__ = ("state",)

    def __init__(self, seed):
        self.state = seed & MASK

    def next(self):
        self.state = (self.state + GAMMA) & MASK
        z = self.state
        z = ((z ^ (z >> 30)) * MUL1) & MASK
        z = ((z ^ (z >> 27)) * MUL2) & MASK
        return (z ^ (z >> 31)) & MASK


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, math.isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def make_cells():
    cells = []
    for ri, r in enumerate(PRIMES):
        for mi, m in enumerate(MS):
            rng = SplitMix64(mix64(MASTER_SEED ^ (r << 24) ^ (m << 12) ^ 0x5441424C45))
            seen_tables = set()
            table_no = 0
            while table_no < TABLES:
                steps = []
                in_table = set()
                while len(steps) < m:
                    v = 1 + rng.next() % (r - 1)
                    if v not in in_table:
                        in_table.add(v)
                        steps.append(v)
                key_t = tuple(steps)
                if key_t in seen_tables:
                    continue
                seen_tables.add(key_t)
                pairs = []
                seen_pairs = set()
                while len(pairs) < PAIRS:
                    start = rng.next() % r
                    key = rng.next()
                    if (start, key) in seen_pairs:
                        continue
                    seen_pairs.add((start, key))
                    pairs.append((start, key))
                cells.append((ri, mi, table_no, tuple(steps), tuple(pairs)))
                table_no += 1
    return cells


def advance_splitmix(state, key, steps, m, r):
    z = ((key ^ state) + GAMMA) & MASK
    z = ((z ^ (z >> 30)) * MUL1) & MASK
    z = ((z ^ (z >> 27)) * MUL2) & MASK
    z = (z ^ (z >> 31)) & MASK
    idx = z & (m - 1)
    nxt = state + steps[idx]
    return nxt - r if nxt >= r else nxt


def advance_blake2s(state, base_hasher, steps, m, r):
    h = base_hasher.copy()
    h.update(state.to_bytes(8, "little"))
    digest = h.digest()
    idx = int.from_bytes(digest, "little") & (m - 1)
    nxt = state + steps[idx]
    return nxt - r if nxt >= r else nxt


def visited_t(start, advance):
    seen = {}
    x = start
    t = 0
    while x not in seen:
        seen[x] = t
        x = advance(x)
        t += 1
    return t


def unpack_rows(b64):
    raw = zlib.decompress(base64.b64decode(b64))
    assert len(raw) % 8 == 0
    rows = []
    for (word,) in struct.iter_unpack("<Q", raw):
        meta = word & ((1 << 14) - 1)
        ri = meta & 1
        mi = (meta >> 1) & 1
        table_no = (meta >> 2) & 31
        inst = (meta >> 7) & 63
        arm = (meta >> 13) & 1
        mu = (word >> 14) & ((1 << 24) - 1)
        lam = (word >> 38) & ((1 << 24) - 1)
        rows.append((ri, mi, table_no, inst, arm, mu, lam))
    return rows


def cell_means(rows):
    sums = {}
    counts = {}
    for ri, mi, table_no, inst, arm, mu, lam in rows:
        k = (ri, mi, arm)
        sums.setdefault(k, [0.0, 0.0, 0.0])
        counts[k] = counts.get(k, 0) + 1
        sums[k][0] += mu + lam
        sums[k][1] += mu
        sums[k][2] += lam
    out = {}
    for k, s in sums.items():
        n = counts[k]
        ri, mi, arm = k
        scale = math.sqrt(PRIMES[ri])
        out[k] = (s[0] / n / scale, s[1] / n / scale, s[2] / n / scale)
    return out


def percentile(sorted_vals, q):
    pos = (len(sorted_vals) - 1) * q
    lo = int(pos)
    hi = min(lo + 1, len(sorted_vals) - 1)
    w = pos - lo
    return sorted_vals[lo] * (1.0 - w) + sorted_vals[hi] * w


def interval(vals):
    vals = sorted(vals)
    return [percentile(vals, 0.025), percentile(vals, 0.975)]


def table_cluster_bootstrap(rows):
    table_sums = {}
    table_counts = {}
    for ri, mi, table_no, inst, arm, mu, lam in rows:
        if mi != 0:
            continue
        k = (ri, table_no, arm)
        table_sums.setdefault(k, 0.0)
        table_sums[k] += (mu + lam) / math.sqrt(PRIMES[ri])
        table_counts[k] = table_counts.get(k, 0) + 1
    table_mean = {k: s / table_counts[k] for k, s in table_sums.items()}
    rng = SplitMix64(BOOTSTRAP_SEED)
    pooled_b2 = []
    pooled_contrast = []
    for _ in range(BOOTSTRAPS):
        cell_b2 = []
        cell_diff = []
        for ri in range(len(PRIMES)):
            idxs = [int(rng.next() % TABLES) for _ in range(TABLES)]
            b2_vals = [table_mean[(ri, t, ARM_BLAKE2S)] for t in idxs]
            sm_vals = [table_mean[(ri, t, ARM_SPLITMIX)] for t in idxs]
            cell_b2.append(sum(b2_vals) / TABLES)
            cell_diff.append(sum(b2_vals) / TABLES - sum(sm_vals) / TABLES)
        pooled_b2.append(sum(cell_b2) / len(PRIMES))
        pooled_contrast.append(sum(cell_diff) / len(PRIMES))
    return interval(pooled_b2), interval(pooled_contrast)


def main():
    t0 = time.perf_counter()
    assert all(is_prime(p) for p in PRIMES)
    with open("rows.b64") as f:
        rows_b64 = f.read().strip()
    sha = hashlib.sha256(rows_b64.encode()).hexdigest()
    assert sha == EXPECTED_ROWS_SHA256, (sha, EXPECTED_ROWS_SHA256)
    rows = unpack_rows(rows_b64)
    assert len(rows) == 12000
    keys = {(ri, mi, table_no, inst, arm) for ri, mi, table_no, inst, arm, mu, lam in rows}
    assert len(keys) == 12000
    for ri in range(len(PRIMES)):
        for mi in range(len(MS)):
            for table_no in range(TABLES):
                for inst in range(PAIRS):
                    for arm in (ARM_SPLITMIX, ARM_BLAKE2S):
                        assert (ri, mi, table_no, inst, arm) in keys

    # 240 visited-state oracle checks: inst=0, every table, both arms.
    row_by_key = {(ri, mi, table_no, inst, arm): (mu, lam)
                  for ri, mi, table_no, inst, arm, mu, lam in rows}
    cells = make_cells()
    oracle_checks = 0
    oracle_mismatch = 0
    for ri, mi, table_no, steps, pairs in cells:
        r = PRIMES[ri]
        m = MS[mi]
        start, key = pairs[0]
        key_bytes = key.to_bytes(8, "little")
        base_hasher = hashlib.blake2s(key=key_bytes, digest_size=8)

        def adv_sm(x, _key=key, _steps=steps, _m=m, _r=r):
            return advance_splitmix(x, _key, _steps, _m, _r)

        def adv_b2(x, _bh=base_hasher, _steps=steps, _m=m, _r=r):
            return advance_blake2s(x, _bh, _steps, _m, _r)

        for arm, adv in ((ARM_SPLITMIX, adv_sm), (ARM_BLAKE2S, adv_b2)):
            mu, lam = row_by_key[(ri, mi, table_no, 0, arm)]
            t_obs = visited_t(start, adv)
            oracle_checks += 1
            if t_obs != mu + lam:
                oracle_mismatch += 1
    assert oracle_checks == 240
    assert oracle_mismatch == 0

    means = cell_means(rows)
    cells_out = []
    for ri, r in enumerate(PRIMES):
        for mi, m in enumerate(MS):
            for arm, arm_name in ((ARM_SPLITMIX, "splitmix64"), (ARM_BLAKE2S, "blake2s")):
                t_mean, mu_mean, lam_mean = means[(ri, mi, arm)]
                cells_out.append({
                    "r": r, "m": m, "arm": arm_name,
                    "T": round(t_mean, 6),
                    "mu": round(mu_mean, 6),
                    "lambda": round(lam_mean, 6),
                })

    def pooled(mi, arm):
        vals = [means[(ri, mi, arm)][0] for ri in range(len(PRIMES))]
        return sum(vals) / len(vals)

    pooled_b2_m4 = pooled(0, ARM_BLAKE2S)
    pooled_sm_m4 = pooled(0, ARM_SPLITMIX)
    pooled_contrast = pooled_b2_m4 - pooled_sm_m4
    b2_ci, contrast_ci = table_cluster_bootstrap(rows)
    support_ok = (b2_ci[0] > SUPPORT_THRESHOLD and
                  contrast_ci[0] >= -CONTRAST_BAND and
                  contrast_ci[1] <= CONTRAST_BAND)
    refute_ok = (b2_ci[1] <= SUPPORT_THRESHOLD or
                 contrast_ci[1] < -CONTRAST_BAND or
                 contrast_ci[0] > CONTRAST_BAND)
    verdict = "supports" if support_ok else ("refutes" if refute_ok else "inconclusive")

    result = {
        "ok": True,
        "task": "T-3460",
        "verdict": verdict,
        "walks": len(rows),
        "tables_per_cell": TABLES,
        "pairs_per_table": PAIRS,
        "oracle_checks": oracle_checks,
        "oracle_mismatch": oracle_mismatch,
        "master_seed": hex(MASTER_SEED),
        "pooled_blake2s_m4_T": round(pooled_b2_m4, 6),
        "pooled_splitmix_m4_T": round(pooled_sm_m4, 6),
        "pooled_blake2s_minus_splitmix_m4_T": round(pooled_contrast, 6),
        "blake2s_m4_T_ci": [round(x, 6) for x in b2_ci],
        "contrast_ci": [round(x, 6) for x in contrast_ci],
        "support_threshold": round(SUPPORT_THRESHOLD, 6),
        "cells": cells_out,
        "rows_b64_sha256": sha,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))
    print("elapsed_s", round(time.perf_counter() - t0, 2), file=sys.stderr)


if __name__ == "__main__":
    main()
