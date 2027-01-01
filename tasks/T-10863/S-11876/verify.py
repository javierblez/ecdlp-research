#!/usr/bin/env python3
"""Independent verifier for T-10863 census.

Re-derives all curve parameters, exact point counts, largest prime factors,
smooth indicators, control integers, and summary statistics from scratch.
Point counting here uses an independent y-multiplicity counter:
    freq[z] = #{y in F_r : y^2 = z}
    #E = 1 + sum_x freq[x^3 + a x + b]
which is mathematically equivalent to the Legendre-symbol sum but implemented
without Legendre signs.  Also performs direct O(r^2) pair enumeration on 50
sampled curves, computes [N]P = O on sampled curves, and checks primality and
divisibility of every largest prime factor q.
"""

import base64
import hashlib
import json
import lzma
import math
import struct
from pathlib import Path

import numpy as np
from sympy import isprime

RHO2 = 1.0 - math.log(2.0)


def primes_between(lo, hi):
    sieve = bytearray([1]) * hi
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(hi - 1) + 1):
        if sieve[p]:
            sieve[p * p:hi:p] = bytearray(len(range(p * p, hi, p)))
    return [r for r in range(max(2, lo + 1), hi) if sieve[r]]


def largest_prime_factor_and_primality(n):
    """Independent trial-division factorisation; returns largest prime factor."""
    m = n
    best = 1
    p = 2
    while p * p <= m:
        if m % p == 0:
            best = p
            while m % p == 0:
                m //= p
        p += 1 if p == 2 else 2
    if m > 1:
        best = m
    if not isprime(best) or n % best != 0:
        raise ValueError(f"bad largest factor {best} for {n}")
    return best


def sha_int(msg):
    return int.from_bytes(hashlib.sha256(msg.encode("ascii")).digest(), "big")


def gen_curve(r, seed):
    j = 0
    while True:
        v = sha_int(f"T-10784L|r={r}|seed={seed}|attempt={j}")
        a = v % r
        b = (v // r) % r
        if (4 * a * a * a + 27 * b * b) % r != 0:
            return a, b
        j += 1


def hasse_window(r):
    s = math.isqrt(4 * r)
    return r + 1 - s, r + 1 + s


def control_integer(r, i):
    lo, hi = hasse_window(r)
    W = hi - lo + 1
    v = sha_int(f"T-10784L-ctrl|r={r}|i={i}")
    return lo + (v % W)


def wilson_interval(k, n, z=1.959963984540054):
    p = k / n
    den = 1.0 + z * z / n
    centre = (p + z * z / (2 * n)) / den
    half = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / den
    return [centre - half, centre + half]


def load_packed(path):
    """Decode the compact b85+zlib artifact into per-prime arrays."""
    raw = lzma.decompress(base64.b85decode(path.read_text().strip()))
    magic = b"T10863CENSUS1"
    if raw[:len(magic)] != magic:
        raise ValueError("bad header")
    off = len(magic)
    nprime, seeds = struct.unpack_from(">II", raw, off)
    off += 8
    recs = []
    for _ in range(nprime):
        r = struct.unpack_from(">H", raw, off)[0]
        off += 2
        Ns, qs, ns, cqs = [], [], [], []
        for _ in range(seeds):
            N, q = struct.unpack_from(">HH", raw, off)
            off += 4
            Ns.append(N)
            qs.append(q)
        for _ in range(seeds):
            n, q = struct.unpack_from(">HH", raw, off)
            off += 4
            ns.append(n)
            cqs.append(q)
        recs.append({"r": r, "N": Ns, "qmax": qs, "n": ns, "ctrl_qmax": cqs})
    if off != len(raw):
        raise ValueError("trailing bytes in packed artifact")
    return recs


# ---- affine elliptic-curve arithmetic over F_r ----
def ec_add(P, Q, a, r):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % r == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, r - 2, r) % r
    else:
        lam = (y2 - y1) * pow(x2 - x1, r - 2, r) % r
    x3 = (lam * lam - x1 - x2) % r
    y3 = (lam * (x1 - x3) - y1) % r
    return (x3, y3)


def ec_mul(k, P, a, r):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, r)
        Q = ec_add(Q, Q, a, r)
        k >>= 1
    return R


def find_point(a, b, r, sqrts):
    for x in range(r):
        rhs = (x * x * x + a * x + b) % r
        y = sqrts[rhs]
        if y is not None:
            return (x, y)
    return None


def main():
    here = Path(__file__).resolve().parent
    records = load_packed(here / "data.bin.b85")
    ppd = json.load(open(here / "per_prime.json"))
    summ = json.load(open(here / "summary.json"))
    primes = primes_between(400, 5000)
    assert len(primes) == 591 and len(records) == 591
    assert [rec["r"] for rec in records] == primes
    assert ppd["r"] == primes
    for key in ("k_ec", "k_ctrl", "we_lo", "we_hi", "wc_lo", "wc_hi"):
        assert len(ppd[key]) == len(primes)

    mismatches = 0
    point_checks = 0
    q_checks = 0
    brute_force_checks = 0
    mul_order_checks = 0
    ec_counts = []
    ctrl_counts = []

    # Curves under ~600: O(r^2) brute-force pair enumeration on 50 sampled curves
    brute_indices = list(range(min(50, len(primes))))

    for pi, r in enumerate(primes):
        rec = records[pi]
        idx = np.arange(r, dtype=np.int64)
        # Independent y-multiplicity counter
        freq = np.bincount((idx * idx) % r, minlength=r)
        assert int(freq.sum()) == r
        x3 = (idx * idx % r) * idx % r

        A = np.empty(100, dtype=np.int64)
        B = np.empty(100, dtype=np.int64)
        for i in range(100):
            a, b = gen_curve(r, i)
            A[i] = a
            B[i] = b

        Y = (x3[None, :] + A[:, None] * idx[None, :] + B[:, None]) % r
        Nv = 1 + freq[Y].sum(axis=1)

        k_ec = 0
        for i in range(100):
            N = int(Nv[i])
            point_checks += 1
            if N != rec["N"][i]:
                mismatches += 1
            q = largest_prime_factor_and_primality(N)
            q_checks += 1
            if q != rec["qmax"][i]:
                mismatches += 1
            sm = 1 if q * q < r else 0
            k_ec += sm
        if k_ec != ppd["k_ec"][pi]:
            mismatches += 1
        ec_counts.append(k_ec)

        # Controls
        k_ctrl = 0
        for i in range(100):
            c = control_integer(r, i)
            if c != rec["n"][i]:
                mismatches += 1
            q = largest_prime_factor_and_primality(c)
            q_checks += 1
            if q != rec["ctrl_qmax"][i]:
                mismatches += 1
            sm = 1 if q * q < r else 0
            k_ctrl += sm
        if k_ctrl != ppd["k_ctrl"][pi]:
            mismatches += 1
        ctrl_counts.append(k_ctrl)

        # Per-prime Wilson intervals (stored rounded to 4 decimals)
        we = wilson_interval(k_ec, 100)
        wc = wilson_interval(k_ctrl, 100)
        if abs(we[0] - ppd["we_lo"][pi]) > 1e-4 or abs(we[1] - ppd["we_hi"][pi]) > 1e-4:
            mismatches += 1
        if abs(wc[0] - ppd["wc_lo"][pi]) > 1e-4 or abs(wc[1] - ppd["wc_hi"][pi]) > 1e-4:
            mismatches += 1

        # Direct O(r^2) pair enumeration on 50 sampled curves
        if pi in brute_indices:
            a0, b0 = int(A[0]), int(B[0])
            X = np.arange(r, dtype=np.int64)
            XX, YY = np.meshgrid(X, X, indexing="ij")
            lhs = (YY * YY) % r
            rhs = (XX * XX % r * XX + a0 * XX + b0) % r
            brute_N = int(np.count_nonzero(lhs == rhs)) + 1
            brute_force_checks += 1
            if brute_N != int(Nv[0]):
                mismatches += 1

        # [N]P = O check on seed 0 and (for sampled primes) seeds 1,2
        sqrts = [None] * r
        for y in range(r):
            if sqrts[(y * y) % r] is None:
                sqrts[(y * y) % r] = y
        seeds = [0, 1, 2] if pi in brute_indices else [0]
        for i in seeds:
            a, b = int(A[i]), int(B[i])
            P = find_point(a, b, r, sqrts)
            if P is not None and ec_mul(int(Nv[i]), P, a, r) is not None:
                mismatches += 1
            mul_order_checks += 1

    # Recompute pooled statistics and compare with summary.json
    K1 = sum(ec_counts)
    K2 = sum(ctrl_counts)
    N = len(primes) * 100
    ec_frac = K1 / N
    ctrl_frac = K2 / N

    def zscore(p):
        return (p - RHO2) / math.sqrt(RHO2 * (1 - RHO2) / N)

    z_ec = zscore(ec_frac)
    z_ctrl = zscore(ctrl_frac)
    stats = {
        "ec_smooth": K1, "ctrl_smooth": K2, "total_each": N,
        "ec_fraction": ec_frac, "ctrl_fraction": ctrl_frac,
        "ec_z_vs_rho2": z_ec, "ctrl_z_vs_rho2": z_ctrl,
    }
    for key, val in [
        ("ec_smooth", summ["pooled_ec"]["smooth"]),
        ("ctrl_smooth", summ["pooled_ctrl"]["smooth"]),
        ("ec_fraction", summ["pooled_ec"]["fraction"]),
        ("ctrl_fraction", summ["pooled_ctrl"]["fraction"]),
        ("ec_z_vs_rho2", summ["pooled_ec"]["z"]),
        ("ctrl_z_vs_rho2", summ["pooled_ctrl"]["z"]),
    ]:
        ref = stats[key]
        if isinstance(val, int):
            if val != ref:
                mismatches += 1
        elif abs(val - ref) > 1e-12:
            mismatches += 1

    # Chi-square homogeneity check (4-cell Pearson statistic)
    p_pool = (K1 + K2) / (2 * N)
    exp = [[N * p_pool, N * (1 - p_pool)], [N * p_pool, N * (1 - p_pool)]]
    obs = [[K1, N - K1], [K2, N - K2]]
    chi2 = 0.0
    for row_o, row_e in zip(obs, exp):
        for o, e in zip(row_o, row_e):
            chi2 += (o - e) ** 2 / e
    if abs(chi2 - summ["homogeneity_ec_vs_ctrl"]["chi2_1df"]) > 1e-6:
        mismatches += 1
    stats["homogeneity_chi2_1df"] = chi2

    out = {
        "ok": mismatches == 0,
        "mismatches": mismatches,
        "point_count_checks": point_checks,
        "q_factor_checks": q_checks,
        "brute_force_curve_checks": brute_force_checks,
        "mul_order_checks": mul_order_checks,
        "primes_checked": len(primes),
        **stats,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))
    if mismatches != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
