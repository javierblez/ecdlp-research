#!/usr/bin/env python3
"""T-10972: Extend 2-torsion stratification census to primes 2000<r<6000.

Pure-stdlib deterministic replication of the T-10962 two-torsion
stratification census.

For every prime r with 2000 < r < 6000 (480 primes), generate 100
deterministic SHA-256-seeded short Weierstrass curves y^2 = x^3 + a*x + b
using the same T-10784L generator as T-10962.  For each curve compute:
  * exact point count #E(F_r) via Legendre-symbol table sum;
  * R = number of F_r-roots of x^3 + a*x + b in {0,1,3}
        (computed exactly via gcd(f, X^r - X) over F_r);
  * q = largest prime factor of #E, smooth iff q^2 < r;
  * t = v2(#E).

For each curve draw K=64 deterministic controls uniformly (with replacement)
from Hasse-window integers conditioned on v2 == t, using a SHA-256-seeded
Python Mersenne-Twister stream over the precomputed exact v2-matched
Hasse-window candidate list.  Compare curve smooth fractions with
v2-matched control fractions per R stratum (R=0,1,3) and pooled, with
two-proportion z-tests and Wilson 95% intervals.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math
import random
import time

LO_P, HI_P = 2000, 6000
N_SEEDS = 100
K_CTRL = 64
CTRL_SEED = "T-10972"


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
    spf = list(range(n + 1))
    spf[0] = 0
    if n >= 1:
        spf[1] = 1
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def lpf_sieve(n, spf):
    """largest prime factor of every integer 0..n."""
    lpf = [1] * (n + 1)
    for v in range(2, n + 1):
        x = v
        best = 1
        while x > 1:
            p = spf[x]
            if p > best:
                best = p
            while x % p == 0:
                x //= p
        lpf[v] = best
    return lpf


def v2_table(n):
    v = [0] * (n + 1)
    for x in range(2, n + 1, 2):
        v[x] = v[x // 2] + 1
    return v


def sha_int(s):
    return int.from_bytes(hashlib.sha256(s.encode("utf-8")).digest(), "big")


def curve_params(r, i, j):
    v = sha_int(f"T-10784L|r={r}|seed={i}|attempt={j}")
    return v % r, (v // r) % r


def legendre_table(r):
    chi = [-1] * r
    chi[0] = 0
    for y in range(1, (r + 1) // 2):
        chi[y * y % r] = 1
    return chi


def cubic_root_count(a, b, r):
    """Number of roots in F_r of f(x)=x^3+a*x+b via gcd(f, x^r-x)."""
    # arithmetic in F_r[x]/(f), represented as length-3 coefficient tuples
    def mul(u, v):
        u0, u1, u2 = u
        v0, v1, v2 = v
        w0 = u0 * v0
        w1 = u0 * v1 + u1 * v0
        w2 = u0 * v2 + u1 * v1 + u2 * v0
        w3 = u1 * v2 + u2 * v1
        w4 = u2 * v2
        return ((w0 - b * w3) % r,
                (w1 - a * w3 - b * w4) % r,
                (w2 - a * w4) % r)

    res = (1, 0, 0)
    base = (0, 1, 0)
    e = r
    while e:
        if e & 1:
            res = mul(res, base)
        base = mul(base, base)
        e >>= 1
    # polynomial x^r - x mod f
    h = [res[0], (res[1] - 1) % r, res[2]]
    while h and h[-1] % r == 0:
        h.pop()
    # f = x^3 + a*x + b
    f = [b % r, a % r, 0, 1]
    # Euclidean gcd degree over F_r
    while h:
        if len(f) < len(h):
            f, h = h, f
        while len(f) >= len(h) and f:
            lead = f[-1] % r
            if lead == 0:
                f.pop()
                continue
            factor = lead * pow(h[-1], r - 2, r) % r
            shift = len(f) - len(h)
            for j in range(len(h)):
                f[j + shift] = (f[j + shift] - factor * h[j]) % r
            while f and f[-1] == 0:
                f.pop()
        f, h = h, f
    return len(f) - 1


def wilson(x, n, z=1.96):
    if n == 0:
        return (0.0, 0.0, 0.0)
    ph = x / n
    denom = 1.0 + z * z / n
    center = (ph + z * z / (2.0 * n)) / denom
    half = (z / denom) * math.sqrt(ph * (1.0 - ph) / n
                                   + z * z / (4.0 * n * n))
    return (max(0.0, center - half), ph, min(1.0, center + half))


def ztest(x1, n1, x2, n2):
    if n1 == 0 or n2 == 0:
        return (float("nan"), float("nan"))
    p1 = x1 / n1
    p2 = x2 / n2
    p = (x1 + x2) / (n1 + n2)
    se = math.sqrt(p * (1.0 - p) * (1.0 / n1 + 1.0 / n2))
    if se == 0.0:
        return (0.0, 1.0 if p1 == p2 else float("inf"))
    z = (p1 - p2) / se
    pval = math.erfc(abs(z) / math.sqrt(2.0))
    return (z, pval)


def main():
    t0 = time.time()
    primes = primes_between(LO_P, HI_P)
    max_n = HI_P + 1 + int(2 * math.sqrt(HI_P)) + 10
    spf = spf_sieve(max_n)
    lpf = lpf_sieve(max_n, spf)
    v2tab = v2_table(max_n)

    strata = {R: {"n": 0, "smooth": 0, "ctrl_n": 0, "ctrl_smooth": 0}
              for R in (0, 1, 3)}
    glob = {"n": 0, "smooth": 0, "ctrl_n": 0, "ctrl_smooth": 0}
    all_v2_matched = True
    all_orders_in_hasse = True
    all_roots_valid = True
    per_prime_excess = []
    per_prime_stats = []

    for r in primes:
        chi = legendre_table(r)
        xs = list(range(r))
        x3 = [(x * x % r) * x % r for x in xs]
        lo = math.ceil(r + 1 - 2 * math.sqrt(r))
        hi = math.floor(r + 1 + 2 * math.sqrt(r))
        cands_by_v2 = {}
        for cand in range(lo, hi + 1):
            t = v2tab[cand]
            cands_by_v2.setdefault(t, []).append(cand)
        p_n = p_smooth = 0
        p_strata = {R: {"n": 0, "smooth": 0, "ctrl_n": 0, "ctrl_smooth": 0}
                    for R in (0, 1, 3)}
        for i in range(N_SEEDS):
            j = 0
            while True:
                a, b = curve_params(r, i, j)
                if (4 * a * a * a + 27 * b * b) % r != 0:
                    break
                j += 1
            s = sum(chi[(c + a * x + b) % r] for x, c in zip(xs, x3))
            n = 1 + r + s
            if not (lo <= n <= hi):
                all_orders_in_hasse = False
            roots = cubic_root_count(a, b, r)
            if roots not in (0, 1, 3):
                all_roots_valid = False
            R = roots
            q = lpf[n]
            smooth = 1 if q * q < r else 0
            t = v2tab[n]
            p_n += 1
            p_smooth += smooth
            for d in (p_strata[R], strata[R], glob):
                d["n"] += 1
                d["smooth"] += smooth

            cands = cands_by_v2.get(t)
            if not cands:
                # Extremely unlikely; deterministic fallback to nearest
                # v2-t integer outside the window (kept v2-matched).
                step = 1 << t
                m = (lo // step) * step
                while (m // (1 << t)) % 2 == 0:
                    m += step
                cands = [m]
            rng = random.Random(int.from_bytes(hashlib.sha256(
                f"{CTRL_SEED}|r={r}|seed={i}|ctl".encode()).digest(), "big"))
            c_smooth = 0
            for _ in range(K_CTRL):
                cand = cands[rng.randrange(len(cands))]
                if v2tab[cand] != t:
                    all_v2_matched = False
                qc = lpf[cand]
                cs = 1 if qc * qc < r else 0
                c_smooth += cs
                for d in (p_strata[R], strata[R], glob):
                    d["ctrl_n"] += 1
                    d["ctrl_smooth"] += cs
            if K_CTRL:
                per_prime_excess.append(
                    (p_smooth / p_n) - (c_smooth / (p_n * K_CTRL)))
        per_prime_stats.append((r, p_n, p_smooth, p_strata))

    elapsed = time.time() - t0
    out = {
        "task": "T-10972",
        "primes_covered": len(primes),
        "curves_per_prime": N_SEEDS,
        "curves_total": glob["n"],
        "controls_per_curve": K_CTRL,
        "controls_total": glob["ctrl_n"],
        "all_v2_matched": all_v2_matched,
        "all_orders_in_hasse": all_orders_in_hasse,
        "all_roots_valid": all_roots_valid,
        "elapsed_seconds": round(elapsed, 3),
    }
    def add_block(prefix, d):
        n = d["n"]
        cn = d["ctrl_n"]
        sf = d["smooth"] / n if n else 0.0
        cf = d["ctrl_smooth"] / cn if cn else 0.0
        z, pval = ztest(d["smooth"], n, d["ctrl_smooth"], cn)
        wlo, wph, whi = wilson(d["smooth"], n)
        cwlo, cwph, cwhi = wilson(d["ctrl_smooth"], cn)
        out[f"{prefix}_curves"] = n
        out[f"{prefix}_smooth"] = d["smooth"]
        out[f"{prefix}_curve_frac"] = round(sf, 6)
        out[f"{prefix}_ctrl_n"] = cn
        out[f"{prefix}_ctrl_smooth"] = d["ctrl_smooth"]
        out[f"{prefix}_ctrl_frac"] = round(cf, 6)
        out[f"{prefix}_excess"] = round(sf - cf, 6)
        out[f"{prefix}_z"] = round(z, 4)
        out[f"{prefix}_pval"] = float(f"{pval:.6g}")
        out[f"{prefix}_wilson_lo"] = round(wlo, 6)
        out[f"{prefix}_wilson_hi"] = round(whi, 6)
        out[f"{prefix}_ctrl_wilson_lo"] = round(cwlo, 6)
        out[f"{prefix}_ctrl_wilson_hi"] = round(cwhi, 6)

    add_block("overall", glob)
    for R in (0, 1, 3):
        add_block(f"R{R}", strata[R])
    out["per_prime_min_excess"] = round(min(per_prime_excess), 6)
    out["per_prime_max_excess"] = round(max(per_prime_excess), 6)
    out["per_prime_mean_excess"] = round(
        sum(per_prime_excess) / len(per_prime_excess), 6)
    # Persistence criterion: residual excess > 0 with z > 3 (overall and R=0).
    out["overall_excess_positive"] = out["overall_excess"] > 0.0
    out["overall_z_gt_3"] = out["overall_z"] > 3.0
    out["R0_excess_positive"] = out["R0_excess"] > 0.0
    out["R0_z_gt_3"] = out["R0_z"] > 3.0
    out["persistence_confirmed"] = (
        out["overall_excess_positive"] and out["overall_z_gt_3"]
        and out["R0_excess_positive"] and out["R0_z_gt_3"])
    out["ok"] = (len(primes) > 0 and glob["n"] == len(primes) * N_SEEDS
                 and all_v2_matched and all_orders_in_hasse
                 and all_roots_valid)
    print("T-10972 2-torsion stratification census: primes 2000<r<6000")
    print(f"primes={len(primes)} curves={glob['n']} controls={glob['ctrl_n']} "
          f"elapsed={elapsed:.2f}s")
    for prefix in ("overall", "R0", "R1", "R3"):
        print(f"{prefix:>8}: curves={out[prefix+'_curve_frac']:.6f} "
              f"controls={out[prefix+'_ctrl_frac']:.6f} "
              f"excess={out[prefix+'_excess']:+.6f} "
              f"z={out[prefix+'_z']:.2f}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
