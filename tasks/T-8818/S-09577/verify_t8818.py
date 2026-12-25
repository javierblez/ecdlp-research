#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8818:
LLL recovery threshold for ECDSA biased nonces with l-bit MSB leakage on
the 64-bit prime order r = 18446744073709551557 (2^64 - 59).

Exact integer/rational LLL with delta = 99/100 is implemented in pure
Python using Fraction for the exact Gram-Schmidt/incremental LLL updates.
For each l in {8, 12, 16}, simulated ECDSA signatures have private key d,
random r_i, h_i, and small nonces 0 < k_i < 2^(64-l), with
s_i = k_i^{-1} (h_i + d r_i) mod r, so alpha_i d + beta_i = k_i mod r
where alpha_i = r_i s_i^{-1} and beta_i = h_i s_i^{-1} mod r.

The (m+2)-dimensional Kannan-embedded Boneh-Venkatesan lattice has rows:
  diag(r^2) for the first m coordinates,
  row_alpha = (r alpha_i,..., B, 0),
  row_beta  = (r beta_i,..., 0, r B),   with B = 2^(64-l),
whose short target is (r k_1,...,r k_m, B d, r B).  After exact LLL,
rows with last coordinate +-rB yield candidate d = (v[-2]/B) * (v[-1]/(rB))^{-1}
mod r, checked against the true key.

Tests m_plus = ceil(1.35*64/l) and m_minus = floor(0.85*64/l), 20 seeded
trials each, and reports exact success rates and LLL iteration counts.
Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite statistical
experiment only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time
from fractions import Fraction

N = 18446744073709551557
SEED = 8818
TRIALS = 20
DELTA = Fraction(99, 100)
HALF = Fraction(1, 2)


def is_probable_prime(n):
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


def make_instance(rng, l, m):
    Bbound = 1 << (64 - l)
    d = rng.randrange(1, N)
    samples = []
    for _ in range(m):
        while True:
            k = rng.randrange(1, Bbound)
            r = rng.randrange(1, N)
            h = rng.randrange(1, N)
            rhs = (h + d * r) % N
            if rhs == 0:
                continue
            s = rhs * pow(k, -1, N) % N
            if s == 0:
                continue
            sinv = pow(s, -1, N)
            alpha = r * sinv % N
            beta = h * sinv % N
            if (alpha * d + beta) % N != k % N:
                raise RuntimeError("sample construction failed")
            samples.append((alpha, beta, k))
            break
    return d, samples


def build_lattice(samples, Bbound):
    m = len(samples)
    dim = m + 2
    rows = []
    for i in range(m):
        row = [0] * dim
        row[i] = N * N
        rows.append(row)
    rows.append([N * samples[i][0] for i in range(m)] + [Bbound, 0])
    rows.append([N * samples[i][1] for i in range(m)] + [0, N * Bbound])
    return rows


def recover_key(d, samples, l, m):
    Bbound = 1 << (64 - l)
    rows = build_lattice(samples, Bbound)
    Brow, iters, swaps = lll_reduce(rows)
    found = False
    for v in Brow:
        if v[-1] != 0 and v[-1] % (N * Bbound) == 0:
            y = v[-1] // (N * Bbound)
            if y != 0 and v[-2] % Bbound == 0:
                x = v[-2] // Bbound
                d_cand = (x % N) * pow(y % N, -1, N) % N
                if d_cand == d:
                    found = True
                    break
    return found, iters, swaps


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    r_prime = is_probable_prime(N)
    if not r_prime:
        violations += 1
    out = {
        "task": "T-8818",
        "r_hex": hex(N),
        "r_probable_prime_ok": r_prime,
        "seed": SEED,
        "trials_per_regime": TRIALS,
        "lll_delta": "99/100",
        "no_ecdlp_security_claim": True,
    }
    all_plus_ok = True
    all_minus_ok = True
    total_success = 0
    total_trials = 0
    total_iters = 0
    total_swaps = 0

    for l in (8, 12, 16):
        m_plus = (135 * 64 + 100 * l - 1) // (100 * l)
        m_minus = (85 * 64) // (100 * l)
        for tag, m in (("plus", m_plus), ("minus", m_minus)):
            succ = 0
            iters_sum = 0
            swaps_sum = 0
            for _ in range(TRIALS):
                d, samples = make_instance(rng, l, m)
                found, iters, swaps = recover_key(d, samples, l, m)
                if found:
                    succ += 1
                iters_sum += iters
                swaps_sum += swaps
            rate = succ / TRIALS
            total_success += succ
            total_trials += TRIALS
            total_iters += iters_sum
            total_swaps += swaps_sum
            key = f"l{l}_{tag}"
            out.update({
                f"{key}_m": m,
                f"{key}_success": succ,
                f"{key}_trials": TRIALS,
                f"{key}_success_rate": round(rate, 6),
                f"{key}_all_recovered": succ == TRIALS,
                f"{key}_avg_lll_iters": round(iters_sum / TRIALS, 4),
                f"{key}_avg_lll_swaps": round(swaps_sum / TRIALS, 4),
            })
            if tag == "plus" and succ < 0.85 * TRIALS:
                all_plus_ok = False
            if tag == "minus" and succ > 0.20 * TRIALS:
                all_minus_ok = False

    supported = all_plus_ok and all_minus_ok
    if not supported:
        violations += 1
    out.update({
        "total_trials": total_trials,
        "total_success": total_success,
        "total_lll_iters": total_iters,
        "total_lll_swaps": total_swaps,
        "plus_all_ge_85pct_ok": all_plus_ok,
        "minus_all_le_20pct_ok": all_minus_ok,
        "hypothesis_supported": supported,
        "verdict": "supports" if supported else "inconclusive",
        "violations": violations,
        "ok": violations == 0 and supported and total_trials == 120,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8818 verification in {elapsed:.3f}s", file=sys.stderr)
    for l in (8, 12, 16):
        for tag in ("plus", "minus"):
            key = f"l{l}_{tag}"
            print(
                f"l={l} {tag}: m={out[key + '_m']} success={out[key + '_success']}/{TRIALS} "
                f"rate={out[key + '_success_rate']}",
                file=sys.stderr,
            )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
