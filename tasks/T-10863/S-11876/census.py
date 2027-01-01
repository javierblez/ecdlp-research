#!/usr/bin/env python3
"""T-10863: Larger-prime Maurer-Wolf smoothness census with Hasse-window control.

Census over all primes 400 < r < 5000, 100 deterministic seeds each.
Curve generator: SHA-256 of 'T-10784L|r=<r>|seed=<i>|attempt=<j>',
big-endian integer v, a = v mod r, b = floor(v/r) mod r, redraw until
4a^3 + 27b^2 != 0 mod r.  Exact #E(F_r) via the Legendre-symbol sum:
#E = r + 1 + sum_x chi(x^3 + a x + b), chi(0)=0.
Control: SHA-256 of 'T-10784L-ctrl|r=<r>|i=<i>', v big-endian,
n = lo + v mod W, W = hi-lo+1, lo = ceil(r+1-2sqrt(r)), hi = floor(r+1+2sqrt(r)).
"""

import base64
import hashlib
import json
import lzma
import math
import struct
from pathlib import Path

import numpy as np

RHO2 = 1.0 - math.log(2.0)


def primes_between(lo, hi):
    """All primes r with lo < r < hi."""
    sieve = bytearray([1]) * hi
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(hi - 1) + 1):
        if sieve[p]:
            sieve[p * p:hi:p] = bytearray(len(range(p * p, hi, p)))
    return [r for r in range(max(2, lo + 1), hi) if sieve[r]]


def build_lpf_table(limit):
    """Smallest-prime-factor sieve and largest-prime-factor table up to limit."""
    spf = list(range(limit + 1))
    for p in range(2, math.isqrt(limit) + 1):
        if spf[p] == p:
            for m in range(p * p, limit + 1, p):
                if spf[m] == m:
                    spf[m] = p
    lpf = [1] * (limit + 1)
    for n in range(2, limit + 1):
        m, best = n, 1
        while m > 1:
            p = spf[m]
            if p > best:
                best = p
            while m % p == 0:
                m //= p
        lpf[n] = best
    return spf, lpf


def gen_curve(r, seed):
    j = 0
    while True:
        msg = f"T-10784L|r={r}|seed={seed}|attempt={j}".encode("ascii")
        v = int.from_bytes(hashlib.sha256(msg).digest(), "big")
        a = v % r
        b = (v // r) % r
        if (4 * a * a * a + 27 * b * b) % r != 0:
            return a, b, j
        j += 1


def hasse_window(r):
    s = math.isqrt(4 * r)  # floor(2 sqrt(r)); r prime is never a square
    lo = r + 1 - s
    hi = r + 1 + s
    return lo, hi


def control_integer(r, i):
    lo, hi = hasse_window(r)
    W = hi - lo + 1
    msg = f"T-10784L-ctrl|r={r}|i={i}".encode("ascii")
    v = int.from_bytes(hashlib.sha256(msg).digest(), "big")
    return lo + (v % W)


def wilson_interval(k, n, z=1.959963984540054):
    p = k / n
    den = 1.0 + z * z / n
    centre = (p + z * z / (2 * n)) / den
    half = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / den
    return [centre - half, centre + half]


def chi2_1df_pvalue(x):
    # survival function of chi-square with 1 degree of freedom
    return math.erfc(math.sqrt(x / 2.0))


def bin_stats(rows, p0=RHO2):
    """Rows: list of (r, k, n). Return z-test and chi-square against p0."""
    K = sum(k for _, k, _ in rows)
    N = sum(n for _, _, n in rows)
    phat = K / N
    se = math.sqrt(p0 * (1 - p0) / N)
    z = (phat - p0) / se
    # two-sided p-value for z
    pval_z = math.erfc(abs(z) / math.sqrt(2.0))
    exp_s, exp_ns = N * p0, N * (1 - p0)
    chi2 = (K - exp_s) ** 2 / exp_s + ((N - K) - exp_ns) ** 2 / exp_ns
    return {
        "smooth": K,
        "total": N,
        "fraction": phat,
        "rho2": p0,
        "diff": phat - p0,
        "se": se,
        "z": z,
        "p_value_z_two_sided": pval_z,
        "chi2_1df": chi2,
        "p_value_chi2": chi2_1df_pvalue(chi2),
        "wilson95_pooled": wilson_interval(K, N),
    }


def main():
    here = Path(__file__).resolve().parent
    primes = primes_between(400, 5000)
    assert len(primes) >= 500, len(primes)
    # largest possible N or control value: floor(r+1+2sqrt(r)) for r<5000 < 5143
    spf, lpf = build_lpf_table(6000)

    ec_rows = []     # (r, smooth_count, 100)
    ctrl_rows = []
    curve_details = []
    control_details = []

    for r in primes:
        # Legendre symbol via quadratic-residue boolean table (0 is marked True).
        idx = np.arange(r, dtype=np.int64)
        qr = np.zeros(r, dtype=bool)
        qr[(idx * idx) % r] = True
        x3 = (idx * idx % r) * idx % r
        ab = []
        ns = []
        qs = []
        sm = []
        a_arr = np.empty(100, dtype=np.int64)
        b_arr = np.empty(100, dtype=np.int64)
        for i in range(100):
            a, b, _ = gen_curve(r, i)
            a_arr[i] = a
            b_arr[i] = b
        Y = (x3[None, :] + a_arr[:, None] * idx[None, :] + b_arr[:, None]) % r
        Z = (Y == 0)
        # chi(y) = 0 at y=0, +1 at nonzero square, -1 otherwise.
        # qr[0]=True, so count(qr[Y]) = A+B where A=#zeros, B=#nonzero squares.
        A = Z.sum(axis=1)
        AB = qr[Y].sum(axis=1)
        sum_chi = 2 * AB - A - r
        Nvec = r + 1 + sum_chi
        for i in range(100):
            N = int(Nvec[i])
            assert 0 < N < len(lpf)
            q = lpf[N]
            Nt = N
            while Nt % q == 0:
                Nt //= q
            assert Nt == 1 or lpf[Nt] < q
            assert N % q == 0
            ab.append([int(a_arr[i]), int(b_arr[i])])
            ns.append(N)
            qs.append(q)
            sm.append(1 if q * q < r else 0)
        ec_rows.append([r, int(sum(sm)), 100])
        curve_details.append({
            "r": r,
            "a": [x[0] for x in ab],
            "b": [x[1] for x in ab],
            "N": ns,
            "qmax": qs,
            "smooth": sm,
            "smooth_count": int(sum(sm)),
        })

        lo, hi = hasse_window(r)
        cn, cq, csm = [], [], []
        for i in range(100):
            c = control_integer(r, i)
            q = lpf[c]
            cn.append(c)
            cq.append(q)
            csm.append(1 if q * q < r else 0)
        ctrl_rows.append([r, int(sum(csm)), 100])
        control_details.append({
            "r": r,
            "n": cn,
            "qmax": cq,
            "smooth": csm,
            "smooth_count": int(sum(csm)),
        })

    # Per-prime Wilson intervals (only smooth counts; enough for reconstruction)
    ec_pp = []
    ctrl_pp = []
    for (r, k, n), (rr, kc, nc), det in zip(ec_rows, ctrl_rows, curve_details):
        ec_pp.append({
            "r": r, "k": k, "n": n, "wilson95": wilson_interval(k, n),
        })
        ctrl_pp.append({
            "r": r, "k": kc, "n": nc, "wilson95": wilson_interval(kc, nc),
        })

    pooled_ec = bin_stats([(r, k, n) for r, k, n in ec_rows])
    pooled_ctrl = bin_stats([(r, k, n) for r, k, n in ctrl_rows])

    # 2x2 homogeneity chi-square (EC vs control)
    K1 = pooled_ec["smooth"]
    N1 = pooled_ec["total"]
    K2 = pooled_ctrl["smooth"]
    N2 = pooled_ctrl["total"]
    p_pool = (K1 + K2) / (N1 + N2)
    exp = [[N1 * p_pool, N1 * (1 - p_pool)], [N2 * p_pool, N2 * (1 - p_pool)]]
    obs = [[K1, N1 - K1], [K2, N2 - K2]]
    chi2_hom = 0.0
    for row_o, row_e in zip(obs, exp):
        for o, e in zip(row_o, row_e):
            chi2_hom += (o - e) ** 2 / e
    hom = {
        "chi2_1df": chi2_hom,
        "p_value": chi2_1df_pvalue(chi2_hom),
        "p_pooled": p_pool,
        "ec_fraction": K1 / N1,
        "ctrl_fraction": K2 / N2,
    }

    # Binned trends (log-spaced by prime value)
    edges = [400, 800, 1600, 3200, 5000]
    bins = []
    for a, b in zip(edges[:-1], edges[1:]):
        ecb = [(r, k, n) for r, k, n in ec_rows if a < r <= b]
        cb = [(r, k, n) for r, k, n in ctrl_rows if a < r <= b]
        bins.append({
            "range": [a, b],
            "n_primes": len(ecb),
            "ec": bin_stats(ecb),
            "ctrl": bin_stats(cb),
        })

    # Exact uniform Hasse-window reference: enumerate every integer in every window.
    win_smooth = 0
    win_total = 0
    for r in primes:
        lo, hi = hasse_window(r)
        for n in range(lo, hi + 1):
            win_total += 1
            if lpf[n] * lpf[n] < r:
                win_smooth += 1
    exact_window = {
        "smooth": win_smooth,
        "total": win_total,
        "fraction": win_smooth / win_total,
    }

    # Small-prime divisibility bias of elliptic orders vs matched controls.
    small_div = {}
    for p in (2, 3, 5, 7, 11, 13):
        ec_div = sum(1 for det in curve_details for N in det["N"] if N % p == 0)
        ct_div = sum(1 for det in control_details for n in det["n"] if n % p == 0)
        small_div[str(p)] = {
            "ec_rate": ec_div / (len(primes) * 100),
            "ctrl_rate": ct_div / (len(primes) * 100),
            "uniform_1_over_p": 1.0 / p,
        }

    # Correlation of prime size with smoothness (point-biserial via per-prime counts)
    # Also EC-control paired difference per prime.
    diffs = [k - kc for (_, k, _), (_, kc, _) in zip(ec_rows, ctrl_rows)]
    mean_diff = sum(diffs) / len(diffs)
    var_diff = sum((d - mean_diff) ** 2 for d in diffs) / (len(diffs) - 1)
    se_diff = math.sqrt(var_diff / len(diffs))
    z_pair = mean_diff / se_diff if se_diff > 0 else 0.0
    paired = {
        "mean_ec_minus_ctrl_per_prime_smooth_count": mean_diff,
        "se": se_diff,
        "z": z_pair,
        "p_value_two_sided": math.erfc(abs(z_pair) / math.sqrt(2)),
    }

    summary = {
        "range": [400, 5000],
        "n_primes": len(primes),
        "seeds_per_prime": 100,
        "grid": "all primes 400<r<5000",
        "rho2": RHO2,
        "curve_generator": "SHA-256('T-10784L|r=<r>|seed=<i>|attempt=<j>'), a=v mod r, b=floor(v/r) mod r, redraw if 4a^3+27b^2=0 mod r",
        "control_mapping": "n = lo + (int(SHA-256('T-10784L-ctrl|r=<r>|i=<i>')) mod (hi-lo+1)), lo=r+1-isqrt(4r), hi=r+1+isqrt(4r)",
        "pooled_ec": pooled_ec,
        "pooled_ctrl": pooled_ctrl,
        "homogeneity_ec_vs_ctrl": hom,
        "exact_uniform_hasse_window_reference": exact_window,
        "small_prime_divisibility": small_div,
        "bins": bins,
        "paired_per_prime": paired,
        "prior_reference": {
            "source": "S-11777 T-10784 (all 60 primes 64<r<400, 100 seeds each)",
            "note": "prior small-prime fraction ~0.41; compare with pooled_ec here",
        },
    }

    out = {
        "summary": summary,
        "per_prime_ec": ec_pp,
        "per_prime_ctrl": ctrl_pp,
        "curves": curve_details,
        "controls": control_details,
    }
    with open(here / "census_data.json", "w") as f:
        json.dump(out, f, separators=(",", ":"))
    with open(here / "summary.json", "w") as f:
        json.dump(summary, f, indent=2)

    # Compact self-contained artifact for submission size limits:
    # b85(zlib(header || for each prime [r, (N,q)x100, (n,q)x100])), all uint16.
    buf = bytearray(b"T10863CENSUS1" + struct.pack(">II", len(primes), 100))
    readable = {"r": [], "k_ec": [], "k_ctrl": [],
                "we_lo": [], "we_hi": [], "wc_lo": [], "wc_hi": []}
    for det, cdet in zip(curve_details, control_details):
        buf += struct.pack(">H", det["r"])
        for N, q in zip(det["N"], det["qmax"]):
            buf += struct.pack(">HH", N, q)
        for n, q in zip(cdet["n"], cdet["qmax"]):
            buf += struct.pack(">HH", n, q)
        we = wilson_interval(det["smooth_count"], 100)
        wc = wilson_interval(cdet["smooth_count"], 100)
        readable["r"].append(det["r"])
        readable["k_ec"].append(det["smooth_count"])
        readable["k_ctrl"].append(cdet["smooth_count"])
        readable["we_lo"].append(round(we[0], 4))
        readable["we_hi"].append(round(we[1], 4))
        readable["wc_lo"].append(round(wc[0], 4))
        readable["wc_hi"].append(round(wc[1], 4))
    b85 = base64.b85encode(lzma.compress(bytes(buf), preset=9)).decode("ascii")
    with open(here / "data.bin.b85", "w") as f:
        f.write(b85 + "\n")
    with open(here / "per_prime.json", "w") as f:
        json.dump(readable, f, separators=(",", ":"))
    print(json.dumps({
        "n_primes": len(primes),
        "ec_pooled_fraction": pooled_ec["fraction"],
        "ctrl_pooled_fraction": pooled_ctrl["fraction"],
        "ec_z": pooled_ec["z"],
        "ctrl_z": pooled_ctrl["z"],
        "hom_chi2": chi2_hom,
    }))


if __name__ == "__main__":
    main()
