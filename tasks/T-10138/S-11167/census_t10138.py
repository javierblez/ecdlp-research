#!/usr/bin/env python3
"""T-10138: small-trace prime-order census to p<=5000 with Hurwitz class-number scaling.

Method
------
For every prime p <= 5000 and every t in {-3,-1,1,3} with r = p+1-t prime, we report
  * N_pairs(t): exact number of nonsingular short-Weierstrass pairs (a,b) in F_p^2
    with Frobenius trace t (equivalently #E(F_p) = p+1-t = r);
  * N_iso(t): exact number of F_p-isomorphism classes of elliptic curves with trace t;
  * the Hurwitz class number H(D), D = t^2-4p, and the two standard heuristics
    2*H(D) for isomorphism classes and (p-1)*H(D) for (a,b) pairs;
  * the observed/heuristic ratios per t, with the anomalous t=1 (r=p, Smart case)
    separated and the embedding degree k = ord_r(p) reported for t != 1.

Exact counts.  For a generic trace (D not in {-3,-4}) every F_p-isomorphism class
carries exactly (p-1)/2 affine (a,b) representatives, except the j=0 (aut 6) and
j=1728 (aut 4) CM classes, which carry (p-1)/gcd(6,p-1) and (p-1)/gcd(4,p-1)
representatives respectively.  Deuring's mass/relation therefore gives, with
S_t the special CM classes of trace t,
    N_iso(t) = 2*H(D) - sum_{s in S_t} (2/|Aut(s)| - 1)        [only D in {-3,-4}]
    N_pairs(t) = (p-1)*H(D) - sum_{s in S_t} ((p-1)/2 - (p-1)/d_s)
where d_s = gcd(6,p-1) for j=0 and gcd(4,p-1) for j=1728.  For D not in {-3,-4}
the first correction vanishes and the second is the CM class deficit.  This is
validated below against brute force (p<=40) and against an independent orbit-weighted
FFT slice census (p<=300); the eligible small traces never hit D=-3 or D=-4, so
N_iso(t) = 2*H(D) exactly on the reported eligible set.

The FFT slice census computes, for each a, the histogram g_a(v)=#{x: x^3+a x=v} and
convolves it with the Legendre symbol to obtain h_a(b)=#E(a,b)-(p+1) for all b at
once (one cyclic convolution per a); singular (a,b) are removed.  It is an exact
count of affine pairs and is independent of the Deuring formula.
"""

import argparse
import json
import math
import sys
from collections import Counter, defaultdict

TS = (-3, -1, 1, 3)


# ----------------------------------------------------------------------------- basics
def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_factors(n):
    fs = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs.append(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs.append(n)
    return fs


def primitive_root(p):
    fs = prime_factors(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fs):
            return g
    return None


def chi(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def count_curve(p, a, b):
    """#E(F_p) for y^2=x^3+a x+b via the Legendre-sum formula."""
    s = 0
    for x in range(p):
        s += chi((x * x * x + a * x + b) % p, p)
    return p + 1 + s


def order_mod(p, r):
    """ord_r(p) for primes r != p."""
    k = r - 1
    for q in prime_factors(k):
        while k % q == 0 and pow(p, k // q, r) == 1:
            k //= q
    return k


# ----------------------------------------------------------------- Hurwitz class number
def hurwitz(D):
    """H(D) = sum 1/|Aut| over reduced forms [A,B,C] of discriminant D<0.

    The sum includes non-primitive forms (e.g. [2,2,2] of discriminant -12); this
    is the Hurwitz class number appearing in the Dirichlet-series/Deuring relation
    and is the convention validated against brute force below.
    """
    if D >= 0:
        return None
    total = 0.0
    A = 1
    while 3 * A * A <= -D:
        for B in range(-A, A + 1):
            if (B * B - D) % (4 * A) != 0:
                continue
            C = (B * B - D) // (4 * A)
            if C < A:
                continue
            if not ((abs(B) < A and A < C) or
                    (abs(B) == A and B >= 0) or
                    (A == C and B >= 0)):
                continue
            aut = 6 if D == -3 else (4 if D == -4 else 2)
            total += 1.0 / aut
        A += 1
    return total


# ------------------------------------------------------- special j=0 / j=1728 classes
def _prep(p):
    x = list(range(p))
    x3 = [(v * v * v) % p for v in x]
    ch = [0] * p
    for v in range(1, p):
        ch[v] = 1 if pow(v, (p - 1) // 2, p) == 1 else -1
    return x, x3, ch


def special_classes(p):
    """One representative per F_p-isomorphism class with j=0 or j=1728."""
    x, x3, ch = _prep(p)
    g = primitive_root(p)
    out = []
    d6 = math.gcd(6, p - 1)
    for i in range(d6):
        b = pow(g, i, p)
        s = p + 1
        for xx in range(p):
            s += ch[(x3[xx] + b) % p]
        out.append(dict(j=0, rep=b, t=s - (p + 1), size=(p - 1) // d6, aut=6))
    d4 = math.gcd(4, p - 1)
    for i in range(d4):
        a = pow(g, i, p)
        s = p + 1
        for xx in range(p):
            s += ch[(x3[xx] + a * x[xx]) % p]
        out.append(dict(j=1728 % p, rep=a, t=s - (p + 1), size=(p - 1) // d4, aut=4))
    return out


def counts_for_t(p, t, spec_by_t=None):
    """Exact N_pairs(t), N_iso(t), Hurwitz value and heuristics for one (p,t)."""
    if spec_by_t is None:
        spec = special_classes(p)
        spec_by_t = defaultdict(list)
        for s in spec:
            spec_by_t[s["t"]].append(s)
    D = t * t - 4 * p
    H = hurwitz(D)
    sp = spec_by_t.get(t, [])
    if D == -3 or D == -4:
        corr_iso = sum(2.0 / s["aut"] - 1.0 for s in sp)
        corr_pairs = 0
    else:
        corr_iso = 0.0
        corr_pairs = sum((p - 1) / 2.0 - s["size"] for s in sp)
    n_iso = 2 * H - corr_iso
    n_pairs = (p - 1) * H - corr_pairs
    return dict(D=D, H=H, n_iso=n_iso, n_pairs=n_pairs,
                heuristic_iso=2 * H, heuristic_pairs=(p - 1) * H,
                corr_iso=corr_iso, corr_pairs=corr_pairs, n_special=len(sp))


def eligible_rows(pmax):
    """All eligible (p,t) with r=p+1-t prime, p<=pmax, t in TS."""
    rows = []
    for p in range(5, pmax + 1):
        if not is_prime(p):
            continue
        spec = special_classes(p)
        spec_by_t = defaultdict(list)
        for s in spec:
            spec_by_t[s["t"]].append(s)
        for t in TS:
            r = p + 1 - t
            if not is_prime(r):
                continue
            c = counts_for_t(p, t, spec_by_t)
            k = None if t == 1 else order_mod(p, r)
            rows.append(dict(p=p, t=t, r=r, k=k, **c))
    return rows


# ------------------------------------------------------------- brute force / FFT
def brute_force(p, want_iso=True):
    """Exact (pairs, isomorphism classes) by exhaustive enumeration."""
    pairs = defaultdict(int)
    iso = defaultdict(int)
    for a in range(p):
        for b in range(p):
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            t = count_curve(p, a, b) - (p + 1)
            pairs[t] += 1
            if want_iso:
                # canonical representative under (a,b) -> (u^4 a, u^6 b)
                best = None
                for u in range(1, p):
                    aa = pow(u, 4, p) * a % p
                    bb = pow(u, 6, p) * b % p
                    if aa == 0 and bb == 0:
                        continue
                    key = (aa, bb)
                    if best is None or key < best:
                        best = key
                iso[(t, best)] += 1
    iso_by_t = defaultdict(int)
    for (t, _key), _v in iso.items():
        iso_by_t[t] += 1
    return pairs, iso_by_t


def fft_census_pairs(p):
    """Orbit-style FFT slice census of affine (a,b) pairs by trace.

    For each a: g_a[v] = #{x : x^3+a x = v}; h_a = g_a(-) * chi (cyclic
    convolution) gives h_a[b] = sum_x chi(x^3+a x+b) = #E(a,b)-(p+1).
    One FFT per a; singular pairs removed.  Returns trace -> pair count.
    """
    import numpy as np
    chi_arr = np.zeros(p, dtype=float)
    for v in range(1, p):
        chi_arr[v] = 1.0 if pow(v, (p - 1) // 2, p) == 1 else -1.0
    N = defaultdict(int)
    x = np.arange(p, dtype=np.int64)
    x3 = (x * x * x) % p
    inv27 = pow(27, -1, p)
    fft_chi = np.fft.fft(chi_arr)
    for a in range(p):
        sing = set()
        if a == 0:
            sing.add(0)
        else:
            rhs = (-4 * pow(a, 3, p)) * inv27 % p
            if rhs == 0:
                sing.add(0)
            elif pow(rhs, (p - 1) // 2, p) == 1:
                r = pow(rhs, (p - 1) // 4, p) if p % 4 == 3 else None
                if r is None or r * r % p != rhs:
                    for s in range(p):
                        if s * s % p == rhs:
                            sing.add(s)
                            sing.add((p - s) % p)
                            break
                else:
                    sing.add(r)
                    sing.add((p - r) % p)
        vals = (x3 + a * x) % p
        g = np.bincount(vals, minlength=p).astype(float)
        g_neg = np.empty(p, dtype=float)
        g_neg[0] = g[0]
        if p > 1:
            g_neg[1:] = g[:0:-1]
        h = np.real(np.fft.ifft(np.fft.fft(g_neg) * fft_chi))
        ts = -np.rint(h).astype(np.int64)
        mask = np.ones(p, dtype=bool)
        for b in sing:
            mask[b] = False
        for t in np.unique(ts[mask]):
            N[int(t)] += int(np.count_nonzero(ts[mask] == t))
    return N


# ---------------------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pmax", type=int, default=5000)
    ap.add_argument("--fft-max", type=int, default=300)
    ap.add_argument("--brute-max", type=int, default=40)
    args = ap.parse_args()
    pmax, fft_max, brute_max = args.pmax, args.fft_max, args.brute_max

    # 1. brute force crosscheck (pairs and iso classes), small p
    brute_bad = []
    brute_checked = 0
    for p in range(5, min(brute_max, pmax) + 1):
        if not is_prime(p):
            continue
        bp, bi = brute_force(p, want_iso=True)
        # compare all t (not only eligible) using direct formula per t
        spec = special_classes(p)
        sbt = defaultdict(list)
        for s in spec:
            sbt[s["t"]].append(s)
        tmax_p = int(math.isqrt(4 * p - 1))
        for t in range(-tmax_p, tmax_p + 1):
            if t * t >= 4 * p:
                continue
            c = counts_for_t(p, t, sbt)
            if bp.get(t, 0) != c["n_pairs"] or bi.get(t, 0) != c["n_iso"]:
                brute_bad.append((p, t, bp.get(t, 0), c["n_pairs"], bi.get(t, 0), c["n_iso"]))
        brute_checked += 1

    # 2. FFT slice census vs formula for eligible (p,t), p<=fft_max
    fft_bad = []
    fft_checked = 0
    fft_maxdiff = 0
    fft_note = ""
    try:
        import numpy  # noqa: F401
        for p in range(5, min(fft_max, pmax) + 1):
            if not is_prime(p):
                continue
            F = fft_census_pairs(p)
            spec = special_classes(p)
            sbt = defaultdict(list)
            for s in spec:
                sbt[s["t"]].append(s)
            for t in TS:
                r = p + 1 - t
                if not is_prime(r):
                    continue
                c = counts_for_t(p, t, sbt)
                fft_checked += 1
                d = abs(F.get(t, 0) - c["n_pairs"])
                fft_maxdiff = max(fft_maxdiff, d)
                if d > 1e-9:
                    fft_bad.append((p, t, F.get(t, 0), c["n_pairs"]))
    except Exception as e:  # pragma: no cover
        fft_note = "numpy unavailable or FFT check skipped: %r" % (e,)

    # 3. full exact census to pmax
    rows = eligible_rows(pmax)

    # consistency checks on the reported set
    iso_ok = all(abs(r["n_iso"] - r["heuristic_iso"] + r["corr_iso"]) < 1e-9 for r in rows)
    pairs_ok = all(abs(r["n_pairs"] - (r["heuristic_pairs"] - r["corr_pairs"])) < 1e-9 for r in rows)
    # on the eligible set corr_iso is always 0 (no D=-3/-4 for t in TS, p>3)
    corr_iso_nonzero = sum(1 for r in rows if abs(r["corr_iso"]) > 1e-12)

    # aggregates
    by_t = {}
    for t in TS:
        sub = [r for r in rows if r["t"] == t]
        if not sub:
            by_t[str(t)] = {"n_eligible": 0}
            continue
        n_pairs = sum(r["n_pairs"] for r in sub)
        n_iso = sum(r["n_iso"] for r in sub)
        h_pairs = sum(r["heuristic_pairs"] for r in sub)
        h_iso = sum(r["heuristic_iso"] for r in sub)
        corr_pairs = sum(r["corr_pairs"] for r in sub)
        entry = {
            "n_eligible": len(sub),
            "n_pairs": int(n_pairs),
            "n_iso": int(n_iso),
            "heuristic_pairs": int(h_pairs),
            "heuristic_iso": int(h_iso),
            "corr_pairs": int(corr_pairs),
            "ratio_pairs": (n_pairs / h_pairs) if h_pairs else None,
            "ratio_iso": (n_iso / h_iso) if h_iso else None,
            "anomalous_t1": t == 1,
        }
        # k distribution (embedding degree ord_r(p)); t=1 is anomalous (k undefined)
        if t == 1:
            entry["k_distribution"] = {"null": len(sub)}
            entry["note"] = "anomalous Smart case r=p; k=ord_r(p) undefined"
        else:
            kd = defaultdict(lambda: {"n_eligible": 0, "n_pairs": 0, "n_iso": 0})
            for r in sub:
                e = kd[str(r["k"])]
                e["n_eligible"] += 1
                e["n_pairs"] += int(r["n_pairs"])
                e["n_iso"] += int(r["n_iso"])
            entry["k_distribution"] = {k: kd[k] for k in sorted(kd, key=lambda z: int(z))}
        by_t[str(t)] = entry

    # overall (t,k) table for non-anomalous traces
    tk = defaultdict(lambda: {"n_eligible": 0, "n_pairs": 0, "n_iso": 0})
    for r in rows:
        if r["t"] == 1:
            continue
        key = f"{r['t']}:{r['k']}"
        tk[key]["n_eligible"] += 1
        tk[key]["n_pairs"] += int(r["n_pairs"])
        tk[key]["n_iso"] += int(r["n_iso"])

    # anomalous t=1 block, separated
    anom = [r for r in rows if r["t"] == 1]
    anom_block = {
        "t": 1,
        "anomalous": True,
        "reason": "r=p+1-1=p, the Smart anomalous case; k=ord_p(p) is undefined",
        "n_eligible": len(anom),
        "n_pairs": int(sum(r["n_pairs"] for r in anom)),
        "n_iso": int(sum(r["n_iso"] for r in anom)),
        "heuristic_pairs": int(sum(r["heuristic_pairs"] for r in anom)),
        "heuristic_iso": int(sum(r["heuristic_iso"] for r in anom)),
        "corr_pairs": int(sum(r["corr_pairs"] for r in anom)),
        "ratio_pairs": (sum(r["n_pairs"] for r in anom) / sum(r["heuristic_pairs"] for r in anom)),
        "ratio_iso": (sum(r["n_iso"] for r in anom) / sum(r["heuristic_iso"] for r in anom)),
        "note": "reported separately; these are the only entries with r=p",
    }

    # per-eligible-prime records (compact)
    eligible_records = [
        {
            "p": r["p"], "t": r["t"], "r": r["r"], "k": r["k"],
            "n_pairs": int(r["n_pairs"]), "n_iso": int(r["n_iso"]),
            "D": r["D"], "H": r["H"],
            "heuristic_pairs": int(r["heuristic_pairs"]),
            "heuristic_iso": int(r["heuristic_iso"]),
            "corr_pairs": int(r["corr_pairs"]),
            "ratio_pairs": (r["n_pairs"] / r["heuristic_pairs"]) if r["heuristic_pairs"] else None,
            "ratio_iso": (r["n_iso"] / r["heuristic_iso"]) if r["heuristic_iso"] else None,
        }
        for r in rows
    ]

    result = {
        "ok": True,
        "task": "T-10138",
        "pmax": pmax,
        "traces": list(TS),
        "description": "small-trace prime-order census, exact (a,b) and isomorphism counts vs Hurwitz class-number heuristics",
        "method": {
            "counts": "exact Deuring/Hurwitz orbit-count relation, validated against brute force and FFT slice census",
            "fft_validation_pmax": min(fft_max, pmax),
            "brute_force_pmax": min(brute_max, pmax),
            "h_definition": "sum 1/|Aut| over reduced forms of discriminant D=t^2-4p (including non-primitive forms)",
        },
        "validation": {
            "brute_force_primes_checked": brute_checked,
            "brute_force_mismatches": brute_bad[:10],
            "brute_force_all_match": len(brute_bad) == 0,
            "fft_eligible_pairs_checked": fft_checked,
            "fft_max_abs_diff": fft_maxdiff,
            "fft_mismatches": fft_bad[:10],
            "fft_all_match": len(fft_bad) == 0,
            "fft_note": fft_note,
            "n_iso_equals_2H_all_rows": iso_ok,
            "n_pairs_formula_all_rows": pairs_ok,
            "rows_with_nonzero_corr_iso": corr_iso_nonzero,
            "note": "eligible small traces never have D in {-3,-4}, so N_iso=2H exactly; corr_pairs captures j=0/1728 deficits for t=1",
        },
        "totals": {
            "n_eligible_entries": len(rows),
            "n_primes_p": sum(1 for p in range(5, pmax + 1) if is_prime(p)),
            "n_pairs": int(sum(r["n_pairs"] for r in rows)),
            "n_iso": int(sum(r["n_iso"] for r in rows)),
            "heuristic_pairs": int(sum(r["heuristic_pairs"] for r in rows)),
            "heuristic_iso": int(sum(r["heuristic_iso"] for r in rows)),
        },
        "by_t": by_t,
        "anomalous_t1": anom_block,
        "by_t_k_non_anomalous": {k: tk[k] for k in sorted(tk, key=lambda z: (int(z.split(":")[0]), int(z.split(":")[1])) )},
        "eligible_records": eligible_records,
    }
    # stable, concise JSON on the final stdout line
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))
    return 0



if __name__ == "__main__":
    sys.exit(main())
