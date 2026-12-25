#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8844 (revised after review):
Howgrave-Graham / Coppersmith cubic small-root recovery threshold
X = floor(N^0.28) vs. X = floor(N^0.38) for 64-bit semiprimes.

Exact rational/integer LLL (delta = 99/100) is implemented with Fraction
Gram-Schmidt data and incremental exact swap updates.  For each 64-bit
semiprime N = p q and centered monic cubic f(x) = x + a2 x^2 + a1 x + a0
mod N, the 12-dimensional Howgrave-Graham shift basis (m=3,t=3) is
  {N^(m-j) x^i f(x)^j : 0 <= j < m, 0 <= i < 3}
  union {x^i f(x)^m : 0 <= i < t},
with columns scaled by X^k.  The exact determinant is det(L) = N^18 X^66,
so det(L)^(1/12) / N^3 = N^(5.5*beta - 1.5), giving the exact
Howgrave-Graham ceiling beta_max = 1.5/5.5 = 3/11 = 0.272727... < 0.28.

After exact LLL, reduced basis rows are converted back to integer
polynomials g(x) = sum row[k]/X^k x^k.  The verifier reports separately:
  (a) literal shortest reduced vector B[0] root recovery,
  (b) shortest nonconstant reduced-vector polynomial root recovery,
  (c) full-basis scan over all nonconstant rows,
  (d) mean shortest nonconstant norm ratio ||g(xX)||_2 / N^m,
  (e) conditional mean root-vector norm ratio averaged only over trials
      where at least one root-bearing polynomial was found.

Runs 25 seeded trials at each threshold X=floor(N^0.28) and X=floor(N^0.38).
Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
experiment only; no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import random
import sys
import time
from fractions import Fraction

SEED = 8844
TRIALS = 25
M_MULT = 3
T_TRIALS = 3
DELTA = Fraction(99, 100)
HALF = Fraction(1, 2)


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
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


def nearest_int(fr):
    num, den = fr.numerator, fr.denominator
    return (2 * num + den) // (2 * den)


def gram_schmidt(B):
    n = len(B)
    dim = len(B[0])
    bstar = [[Fraction(0) for _ in range(dim)] for _ in range(n)]
    mu = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    Bnorm = [Fraction(0) for _ in range(n)]
    for i in range(n):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            dot = sum(B[i][k] * bstar[j][k] for k in range(dim))
            m = dot / Bnorm[j]
            mu[i][j] = m
            if m:
                for k in range(dim):
                    v[k] -= m * bstar[j][k]
        bstar[i] = v
        Bnorm[i] = sum(v[k] * v[k] for k in range(dim))
    return mu, Bnorm


def lll_reduce(B):
    """Exact incremental LLL with rational Gram-Schmidt data."""
    n = len(B)
    B = [list(row) for row in B]
    mu, Bnorm = gram_schmidt(B)
    k = 1
    iters = 0
    swaps = 0
    while k < n:
        iters += 1
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > HALF:
                q = nearest_int(mu[k][j])
                if q:
                    rowk = B[k]
                    rowj = B[j]
                    B[k] = [rowk[t] - q * rowj[t] for t in range(len(rowk))]
                    for l in range(j):
                        mu[k][l] -= q * mu[j][l]
                    mu[k][j] -= q
        if Bnorm[k] >= (DELTA - mu[k][k - 1] * mu[k][k - 1]) * Bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            m = mu[k][k - 1]
            Bp = Bnorm[k - 1]
            Bc = Bnorm[k]
            den = m * m * Bp + Bc
            new_mu = m * Bp / den
            new_Bprev = den
            new_Bcur = Bp * Bc / den
            old_km1 = mu[k - 1][:]
            old_k = mu[k][:]
            for j in range(k - 1):
                mu[k - 1][j] = old_k[j]
                mu[k][j] = old_km1[j]
            mu[k][k - 1] = new_mu
            for i in range(k + 1, n):
                alpha = mu[i][k - 1]
                beta = mu[i][k]
                mu[i][k - 1] = beta + new_mu * (alpha - beta * m)
                mu[i][k] = alpha - beta * m
            Bnorm[k - 1] = new_Bprev
            Bnorm[k] = new_Bcur
            swaps += 1
            k = max(k - 1, 1)
    return B, iters, swaps


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    return res


def poly_pow(f, e):
    r = [1]
    for _ in range(e):
        r = poly_mul(r, f)
    return r


def center_coeff(a, mod):
    if mod == 1:
        return a
    r = a % mod
    if r > mod // 2:
        r -= mod
    return r


def poly_pow_centered(f, e, N):
    if e == 0:
        return [1]
    p = poly_pow(f, e)
    mod = N ** e
    return [center_coeff(a, mod) for a in p]


def build_lattice(f, N, X):
    m, t = M_MULT, T_TRIALS
    dim = 3 * m + t
    rows = []
    for j in range(m):
        base = poly_pow_centered(f, j, N)
        scale = N ** (m - j)
        for i in range(3):
            gp = [0] * i + base
            row = [0] * dim
            for k, c in enumerate(gp):
                if k < dim:
                    row[k] = c * scale * (X ** k)
            rows.append(row)
    base = poly_pow_centered(f, m, N)
    for i in range(t):
        gp = [0] * i + base
        row = [0] * dim
        for k, c in enumerate(gp):
            if k < dim:
                row[k] = c * (X ** k)
        rows.append(row)
    return rows


def gen_prime(bits, rng):
    lo = 1 << (bits - 1)
    hi = 1 << bits
    while True:
        n = rng.randrange(lo, hi) | 1
        if is_prime(n):
            return n


def gen_semiprime(rng):
    while True:
        p = gen_prime(32, rng)
        q = gen_prime(32, rng)
        N = p * q
        if N.bit_length() == 64 and p != q:
            return N


def gen_poly(N, x0, rng):
    b = rng.randrange(N)
    c = rng.randrange(N)
    a2 = (b - x0) % N
    a1 = (c - b * x0) % N
    a0 = (-c * x0) % N
    return [center_coeff(a0, N), center_coeff(a1, N),
            center_coeff(a2, N), 1]


def row_to_poly(row, X):
    g = []
    for k, v in enumerate(row):
        xp = X ** k
        if v % xp != 0:
            return None
        g.append(v // xp)
    return g


def poly_eval(g, x0):
    val = 0
    for k in range(len(g) - 1, -1, -1):
        val = val * x0 + g[k]
    return val


def analyze_reduced_basis(rows, X, x0, N):
    """Return literal-shortest, shortest-nonconst and full-scan metrics."""
    dim = len(rows[0])
    Nm = N ** M_MULT
    info = []
    all_div_ok = True
    for idx, r in enumerate(rows):
        g = row_to_poly(r, X)
        if g is None:
            all_div_ok = False
            continue
        norm = math.sqrt(sum(v * v for v in r))
        deg = max((k for k, c in enumerate(g) if c != 0), default=-1)
        is_root = (poly_eval(g, x0) == 0)
        info.append({
            "idx": idx,
            "norm": norm,
            "ratio": norm / Nm,
            "deg": deg,
            "is_root": is_root,
        })
    if not info:
        return {"all_div_ok": False}
    # Literal shortest reduced vector (Euclidean minimum; tie earliest).
    shortest = min(info, key=lambda z: (z["norm"], z["idx"]))
    literal_shortest_root = (shortest["deg"] > 0 and shortest["is_root"])
    # Shortest nonconstant reduced-vector polynomial.
    nonconst = [z for z in info if z["deg"] > 0]
    if nonconst:
        snc = min(nonconst, key=lambda z: (z["norm"], z["idx"]))
        shortest_nonconst_root = snc["is_root"]
        shortest_nonconst_ratio = snc["ratio"]
    else:
        shortest_nonconst_root = False
        shortest_nonconst_ratio = 0.0
    # Full-basis scan over all nonconstant rows.
    root_nonconst = [z for z in nonconst if z["is_root"]]
    full_scan_root = len(root_nonconst) > 0
    root_ratio = (min(z["ratio"] for z in root_nonconst)
                  if root_nonconst else 0.0)
    return {
        "all_div_ok": all_div_ok,
        "literal_shortest_root": literal_shortest_root,
        "literal_shortest_ratio": shortest["ratio"],
        "literal_shortest_deg": shortest["deg"],
        "shortest_nonconst_root": shortest_nonconst_root,
        "shortest_nonconst_ratio": shortest_nonconst_ratio,
        "full_scan_root": full_scan_root,
        "root_row_count": len(root_nonconst),
        "root_ratio": root_ratio,
    }


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    semiprimes = [gen_semiprime(rng) for _ in range(TRIALS)]

    out = {
        "task": "T-8844",
        "seed": SEED,
        "trials_each": TRIALS,
        "m": M_MULT,
        "t": T_TRIALS,
        "lattice_dim": 12,
        "lll_delta": "99/100",
        "det_N_exponent": 18,
        "det_X_exponent": 66,
        "det_dim": 12,
        "howgrave_ceiling_beta_num": 3,
        "howgrave_ceiling_beta_den": 11,
        "howgrave_ceiling_beta": round(3 / 11, 6),
        "x028_above_howgrave_ceiling_ok": 0.28 > 3 / 11,
        "no_ecdlp_security_claim": True,
    }

    print(
        "| X regime | trials | literal shortest | shortest nonconst | "
        "full nonconst scan | mean shortest nonconst ratio | "
        "cond root ratio (n) | X bits |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|---:|---|---|", file=sys.stderr)

    results = {}
    for label, exp in (("x028", 0.28), ("x038", 0.38)):
        lit_count = snc_count = full_count = 0
        nonconst_ratios = []
        root_ratios = []
        root_trials = 0
        x_bits = []
        root_row_total = 0
        div_bad = 0
        for N in semiprimes:
            X = max(2, int(N ** exp))
            x0 = rng.randrange(1, X)
            f = gen_poly(N, x0, rng)
            if sum(c * pow(x0, k) for k, c in enumerate(f)) % N != 0:
                violations += 1
            rows = build_lattice(f, N, X)
            B, iters, swaps = lll_reduce(rows)
            res = analyze_reduced_basis(B, X, x0, N)
            if not res.get("all_div_ok", False):
                div_bad += 1
                violations += 1
            if res.get("literal_shortest_root", False):
                lit_count += 1
            if res.get("shortest_nonconst_root", False):
                snc_count += 1
            if res.get("full_scan_root", False):
                full_count += 1
                root_trials += 1
                root_ratios.append(res["root_ratio"])
            nonconst_ratios.append(res.get("shortest_nonconst_ratio", 0.0))
            root_row_total += res.get("root_row_count", 0)
            x_bits.append(X.bit_length())

        lit_rate = lit_count / TRIALS
        snc_rate = snc_count / TRIALS
        full_rate = full_count / TRIALS
        mean_nonconst_ratio = sum(nonconst_ratios) / TRIALS
        # Conditional mean only over recovered trials (no zero padding bug).
        cond_root_ratio = (sum(root_ratios) / root_trials
                           if root_trials else 0.0)
        results[label] = {
            "literal_shortest": lit_count,
            "shortest_nonconst": snc_count,
            "full_scan": full_count,
            "root_trials": root_trials,
            "mean_nonconst_ratio": mean_nonconst_ratio,
            "cond_root_ratio": cond_root_ratio,
        }
        print(
            f"| {label} (X=floor N^{exp}) | {TRIALS} | {lit_count} "
            f"({lit_rate:.3f}) | {snc_count} ({snc_rate:.3f}) | "
            f"{full_count} ({full_rate:.3f}) | {mean_nonconst_ratio:.6f} | "
            f"{cond_root_ratio:.6f} ({root_trials}) | "
            f"{min(x_bits)}-{max(x_bits)} |",
            file=sys.stderr,
        )
        out.update({
            f"{label}_literal_shortest_recovered": lit_count,
            f"{label}_literal_shortest_rate": round(lit_rate, 6),
            f"{label}_shortest_nonconst_recovered": snc_count,
            f"{label}_shortest_nonconst_rate": round(snc_rate, 6),
            f"{label}_full_nonconst_scan_recovered": full_count,
            f"{label}_full_nonconst_scan_rate": round(full_rate, 6),
            f"{label}_trials": TRIALS,
            f"{label}_recovered_trials": root_trials,
            f"{label}_root_rows_total": root_row_total,
            f"{label}_mean_shortest_nonconst_norm_ratio": round(
                mean_nonconst_ratio, 6
            ),
            f"{label}_conditional_mean_root_norm_ratio": round(
                cond_root_ratio, 6
            ),
            f"{label}_rows_divisibility_violations": div_bad,
            f"{label}_X_bits_min": min(x_bits),
            f"{label}_X_bits_max": max(x_bits),
        })

    # Literal hypothesis: shortest LLL vector polynomial must recover x0 on
    # >=90% at X=N^0.28 and 0% at X=N^0.38.
    lit_low_ok = results["x028"]["literal_shortest"] >= 0.90 * TRIALS
    snc_low_ok = results["x028"]["shortest_nonconst"] >= 0.90 * TRIALS
    full_low_ok = results["x028"]["full_scan"] >= 0.90 * TRIALS
    lit_high_zero = results["x038"]["literal_shortest"] == 0
    snc_high_zero = results["x038"]["shortest_nonconst"] == 0
    full_high_zero = results["x038"]["full_scan"] == 0
    supported = (
        lit_low_ok and snc_low_ok and full_low_ok
        and lit_high_zero and snc_high_zero and full_high_zero
        and violations == 0
    )
    out.update({
        "x028_literal_shortest_ge_90pct_ok": lit_low_ok,
        "x028_shortest_nonconst_ge_90pct_ok": snc_low_ok,
        "x028_full_scan_ge_90pct_ok": full_low_ok,
        "x038_literal_shortest_zero_ok": lit_high_zero,
        "x038_shortest_nonconst_zero_ok": snc_high_zero,
        "x038_full_scan_zero_ok": full_high_zero,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "violations": violations,
        "arithmetic_checks_ok": violations == 0,
        "ok": violations == 0,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8844 verification in {elapsed:.3f}s; "
        f"literal-shortest >=90%={lit_low_ok}, shortest-nonconst >=90%={snc_low_ok}, "
        f"full-scan >=90%={full_low_ok}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
