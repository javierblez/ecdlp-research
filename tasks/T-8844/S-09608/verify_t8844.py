#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8844:
Howgrave-Graham / Coppersmith cubic small-root recovery threshold
X = floor(N^0.28) vs. X = floor(N^0.38) for 64-bit semiprimes.

Exact rational/integer LLL (delta = 99/100) is implemented with Fraction
Gram-Schmidt data and incremental exact swap updates.  For each 64-bit
semiprime N = p q and centered monic cubic f(x) = x^3 + a2 x^2 + a1 x + a0
with planted root |x0| < X, the 12-dimensional Howgrave-Graham shift
basis (m=3,t=3) is built from
  {N^(m-j) x^i f(x)^j : 0 <= j < m, 0 <= i < 3}
  union {x^i f(x)^m : 0 <= i < t},
with columns scaled by X^k.  After exact LLL, reduced basis vectors are
converted back to integer polynomials g(x) = sum row[k]/X^k x^k; exact
integer root recovery is tested by g(x0) == 0 over the reduced basis rows
(standard Coppersmith root scan; the shortest nonconstant norm ratio is
also recorded).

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
    # centered coefficients modulo N, monic
    return [center_coeff(a0, N), center_coeff(a1, N),
            center_coeff(a2, N), 1]


def recover_from_rows(rows, X, x0, N):
    """Check reduced basis vectors for exact planted-root recovery."""
    nonconst_ratios = []
    root_ratios = []
    recovered = False
    for r in rows:
        norm = math.sqrt(sum(v * v for v in r))
        g = []
        okdiv = True
        for k, v in enumerate(r):
            xp = X ** k
            if v % xp != 0:
                okdiv = False
                break
            g.append(v // xp)
        if not okdiv:
            continue
        deg = max((k for k, c in enumerate(g) if c != 0), default=-1)
        if deg > 0:
            nonconst_ratios.append(norm / (N ** M_MULT))
            if sum(c * pow(x0, k) for k, c in enumerate(g)) == 0:
                recovered = True
                root_ratios.append(norm / (N ** M_MULT))
    ratio = min(nonconst_ratios) if nonconst_ratios else 0.0
    rratio = min(root_ratios) if root_ratios else 0.0
    return recovered, ratio, rratio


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
        "no_ecdlp_security_claim": True,
    }
    print("| X regime | trials | recovered | rate | mean shortest nonconst ratio | mean root-vector ratio |",
          file=sys.stderr)
    print("|---|---:|---:|---:|---:|---:|", file=sys.stderr)

    results = {}
    for label, exp in (("x028", 0.28), ("x038", 0.38)):
        recovered = 0
        ratios = []
        root_ratios = []
        x_bits = []
        for N in semiprimes:
            X = int(N ** exp)
            X = max(2, X)
            x0 = rng.randrange(1, X)
            f = gen_poly(N, x0, rng)
            # sanity: planted root modulo N
            if sum(c * pow(x0, k) for k, c in enumerate(f)) % N != 0:
                violations += 1
            rows = build_lattice(f, N, X)
            B, iters, swaps = lll_reduce(rows)
            hit, ratio, rratio = recover_from_rows(B, X, x0, N)
            if hit:
                recovered += 1
            ratios.append(ratio)
            root_ratios.append(rratio)
            x_bits.append(X.bit_length())
        rate = recovered / TRIALS
        mean_ratio = sum(ratios) / TRIALS
        mean_root_ratio = sum(root_ratios) / TRIALS
        results[label] = {
            "recovered": recovered,
            "rate": rate,
            "mean_ratio": mean_ratio,
            "mean_root_ratio": mean_root_ratio,
        }
        print(
            f"| {label} (X=floor N^{exp}) | {TRIALS} | {recovered} | "
            f"{rate:.3f} | {mean_ratio:.6f} | {mean_root_ratio:.6f} |",
            file=sys.stderr,
        )
        out.update({
            f"{label}_recovered": recovered,
            f"{label}_trials": TRIALS,
            f"{label}_recovery_rate": round(rate, 6),
            f"{label}_mean_shortest_nonconst_norm_ratio": round(mean_ratio, 6),
            f"{label}_mean_shortest_root_norm_ratio": round(mean_root_ratio, 6),
            f"{label}_X_bits_min": min(x_bits),
            f"{label}_X_bits_max": max(x_bits),
        })

    low_rate = results["x028"]["rate"]
    high_rate = results["x038"]["rate"]
    low_ok = low_rate >= 0.90
    high_ok = high_rate == 0.0
    supported = low_ok and high_ok and violations == 0
    out.update({
        "x028_recovery_ge_90pct_ok": low_ok,
        "x038_recovery_zero_ok": high_ok,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "violations": violations,
        "ok": violations == 0 and low_ok and high_ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8844 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
