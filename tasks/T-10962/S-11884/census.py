#!/usr/bin/env python3
"""T-10962: Stratify Maurer-Wolf smoothness by rational 2-torsion.

Census over all primes 400 < r < 2000 with 100 deterministic SHA-256-seeded
short Weierstrass curves y^2 = x^3 + a*x + b each.

Curve generation (deterministic): for seed i in 0..99 and attempt j = 0,1,2,...
  v  = int_be( SHA-256( 'T-10784L|r=<r>|seed=<i>|attempt=<j>' ) )
  a  = v mod r
  b  = floor(v / r) mod r
  redraw until 4*a^3 + 27*b^2 != 0 mod r (non-singular).

For every curve:
  #E(F_r) = 1 + r + sum_x legendre(x^3 + a*x + b)      (exact Legendre-symbol sum)
  R      = # roots of x^3 + a*x + b in F_r  in {0,1,3}  (== |E[2](F_r)| - 1)
  q      = largest prime factor of #E
  smooth = (q^2 < r)                                    (Maurer-Wolf / rho(2) style)
  t      = v2(#E)                                       (2-adic valuation)

Controls: for each curve with order n (v2 = t), draw K control integers uniformly
from the Hasse window [r + 1 - 2*sqrt(r), r + 1 + 2*sqrt(r)] conditioned on
v2(control) == t, deterministically seeded.  Compare the smooth fraction of each
2-torsion stratum (R=0,1,3) against its v2-matched control fraction with z-tests
and Wilson intervals, to test whether 2-torsion alone explains the +0.108 excess
smoothness over matched controls found in T-10863.

Writes results.json (global aggregates), per_prime.json (per-prime detail), and
prints a compact JSON summary to stdout.
"""

import hashlib
import json
import math
import sys
import time

LO_P, HI_P = 400, 2000          # primes: 400 < r < 2000
N_SEEDS = 100                   # curves per prime
K_CTRL = 64                     # v2-matched controls per curve
CTRL_SEED = "T-10784L"
MAX_CTRL_ATTEMPTS = 4096


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def primes_between(lo, hi):
    return [r for r in range(lo + 1, hi) if is_prime(r)]


def spf_sieve(n):
    """smallest prime factor for every integer 0..n"""
    spf = list(range(n + 1))
    spf[0] = 0
    if n >= 1:
        spf[1] = 1
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == i:
            step = i
            start = i * i
            for j in range(start, n + 1, step):
                if spf[j] == j:
                    spf[j] = i
    return spf


def largest_prime_factor(n, spf):
    q = 1
    while n > 1:
        p = spf[n]
        q = p if p > q else q
        while n % p == 0:
            n //= p
    return q


def v2(n):
    t = 0
    while n % 2 == 0:
        n //= 2
        t += 1
    return t


def sha_int(s):
    return int.from_bytes(hashlib.sha256(s.encode("utf-8")).digest(), "big")


def curve_params(r, i, j):
    v = sha_int(f"{CTRL_SEED}|r={r}|seed={i}|attempt={j}")
    a = v % r
    b = (v // r) % r
    return a, b


def nonsingular(r, a, b):
    return (4 * a * a * a + 27 * b * b) % r != 0


def legendre_table(r):
    """leg[v] = legendre symbol of v mod r, for v in 0..r-1."""
    exp = (r - 1) // 2
    tab = [0] * r
    for v in range(r):
        if v == 0:
            tab[v] = 0
        else:
            e = pow(v, exp, r)
            tab[v] = 1 if e == 1 else -1
    return tab


def count_curve(r, a, b, tab):
    """Return (n=#E, R=#roots_of_cubic)."""
    s = 0
    roots = 0
    aa = a % r
    bb = b % r
    for x in range(r):
        fx = (x * x * x + aa * x + bb) % r
        ls = tab[fx]
        s += ls
        if fx == 0:
            roots += 1
    n = 1 + r + s
    return n, roots


def wilson(x, n, z=1.96):
    if n == 0:
        return (0.0, 0.0, 0.0)
    ph = x / n
    denom = 1.0 + z * z / n
    center = (ph + z * z / (2.0 * n)) / denom
    half = (z / denom) * math.sqrt(ph * (1.0 - ph) / n + z * z / (4.0 * n * n))
    return (max(0.0, center - half), ph, min(1.0, center + half))


def ztest(x1, n1, x2, n2):
    if n1 == 0 or n2 == 0:
        return (float("nan"), float("nan"))
    p1 = x1 / n1
    p2 = x2 / n2
    p = (x1 + x2) / (n1 + n2)
    se = math.sqrt(p * (1.0 - p) * (1.0 / n1 + 1.0 / n2))
    if se == 0:
        return (0.0, 1.0 if p1 == p2 else float("inf"))
    z = (p1 - p2) / se
    # two-sided p-value via erfc
    pval = math.erfc(abs(z) / math.sqrt(2.0))
    return (z, pval)


def main():
    t0 = time.time()
    primes = primes_between(LO_P, HI_P)
    max_n = HI_P + 1 + int(2 * math.sqrt(HI_P)) + 4
    spf = spf_sieve(max_n)

    # Global aggregates keyed by stratum R in {0,1,3}
    strata = {R: {"n": 0, "smooth": 0, "ctrl_n": 0, "ctrl_smooth": 0} for R in (0, 1, 3)}
    glob = {"n": 0, "smooth": 0, "ctrl_n": 0, "ctrl_smooth": 0}

    per_prime = []

    for r in primes:
        tab = legendre_table(r)
        lo = math.ceil(r + 1 - 2 * math.sqrt(r))
        hi = math.floor(r + 1 + 2 * math.sqrt(r))
        wsize = hi - lo + 1
        p_smooth = 0
        p_n = 0
        p_strata = {R: {"n": 0, "smooth": 0, "ctrl_n": 0, "ctrl_smooth": 0} for R in (0, 1, 3)}

        for i in range(N_SEEDS):
            # find non-singular curve
            j = 0
            while True:
                a, b = curve_params(r, i, j)
                if nonsingular(r, a, b):
                    break
                j += 1

            n, roots = count_curve(r, a, b, tab)
            # roots must be in {0,1,3} for non-singular cubic; guard anyway
            R = roots if roots in (0, 1, 3) else (1 if roots == 2 else 0)
            q = largest_prime_factor(n, spf)
            smooth = 1 if q * q < r else 0
            t = v2(n)

            p_n += 1
            p_smooth += smooth
            glob["n"] += 1
            glob["smooth"] += smooth
            s = p_strata[R]
            s["n"] += 1
            s["smooth"] += smooth
            sg = strata[R]
            sg["n"] += 1
            sg["smooth"] += smooth

            # K v2-matched controls in the Hasse window
            c_smooth = 0
            for ci in range(K_CTRL):
                accepted = False
                for att in range(MAX_CTRL_ATTEMPTS):
                    cand = sha_int(f"{CTRL_SEED}|r={r}|seed={i}|ctl={ci}|att={att}")
                    cand = lo + (cand % wsize)
                    if v2(cand) == t:
                        accepted = True
                        break
                if not accepted:
                    # fallback: use first candidate regardless (should not happen)
                    cand = lo + (sha_int(f"{CTRL_SEED}|r={r}|seed={i}|ctl={ci}|att=0") % wsize)
                qc = largest_prime_factor(cand, spf)
                cs = 1 if qc * qc < r else 0
                c_smooth += cs
                glob["ctrl_n"] += 1
                glob["ctrl_smooth"] += cs
                s["ctrl_n"] += 1
                s["ctrl_smooth"] += cs
                sg["ctrl_n"] += 1
                sg["ctrl_smooth"] += cs

        per_prime.append({
            "r": r,
            "curves": p_n,
            "smooth": p_smooth,
            "smooth_frac": p_smooth / p_n if p_n else 0.0,
            "hasse_lo": lo,
            "hasse_hi": hi,
            "strata": {str(R): p_strata[R] for R in (0, 1, 3)},
        })

    elapsed = time.time() - t0

    # Build report
    strata_report = {}
    glob_ctrl_frac = glob["ctrl_smooth"] / glob["ctrl_n"] if glob["ctrl_n"] else 0.0
    glob_frac = glob["smooth"] / glob["n"] if glob["n"] else 0.0

    for R in (0, 1, 3):
        s = strata[R]
        frac = s["smooth"] / s["n"] if s["n"] else 0.0
        cfrac = s["ctrl_smooth"] / s["ctrl_n"] if s["ctrl_n"] else 0.0
        z, pval = ztest(s["smooth"], s["n"], s["ctrl_smooth"], s["ctrl_n"])
        lo_w, ph, hi_w = wilson(s["smooth"], s["n"])
        clo, cph, chi = wilson(s["ctrl_smooth"], s["ctrl_n"])
        strata_report[str(R)] = {
            "curves": s["n"],
            "smooth": s["smooth"],
            "smooth_frac": frac,
            "wilson": [lo_w, ph, hi_w],
            "controls": s["ctrl_n"],
            "ctrl_smooth": s["ctrl_smooth"],
            "ctrl_frac": cfrac,
            "ctrl_wilson": [clo, cph, chi],
            "z": z,
            "p": pval,
            "excess_over_ctrl": frac - cfrac,
        }

    zglob, pglob = ztest(glob["smooth"], glob["n"], glob["ctrl_smooth"], glob["ctrl_n"])
    glo, gph, ghi = wilson(glob["smooth"], glob["n"])
    gc, gch, ghi_c = wilson(glob["ctrl_smooth"], glob["ctrl_n"])

    results = {
        "task": "T-10962",
        "direction": "D-05",
        "primes_lo": LO_P,
        "primes_hi": HI_P,
        "n_primes": len(primes),
        "n_seeds": N_SEEDS,
        "k_ctrl_per_curve": K_CTRL,
        "n_curves": glob["n"],
        "n_controls": glob["ctrl_n"],
        "elapsed_s": elapsed,
        "global": {
            "ec_smooth_frac": glob_frac,
            "ec_wilson": [glo, gph, ghi],
            "ctrl_smooth_frac": glob_ctrl_frac,
            "ctrl_wilson": [gc, gch, ghi_c],
            "z": zglob,
            "p": pglob,
            "excess_over_ctrl": glob_frac - glob_ctrl_frac,
        },
        "strata": strata_report,
        "per_prime": per_prime,
    }

    with open("results.json", "w") as f:
        json.dump(results, f, indent=1)
    with open("per_prime.json", "w") as f:
        json.dump({"per_prime": per_prime}, f, indent=1)

    summary = {
        "ok": True,
        "n_curves": glob["n"],
        "n_controls": glob["ctrl_n"],
        "elapsed_s": round(elapsed, 3),
        "global": results["global"],
        "strata": strata_report,
    }
    print(json.dumps(summary))
    res = {
        "ok": True,
        "n_curves": glob["n"],
        "n_controls": glob["ctrl_n"],
        "elapsed_s": round(elapsed, 3),
        "global_ec_frac": round(glob_frac, 6),
        "global_ctrl_frac": round(glob_ctrl_frac, 6),
        "excess": round(glob_frac - glob_ctrl_frac, 6),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res))


if __name__ == "__main__":
    main()
