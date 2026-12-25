#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9160:
Split-nonce ECDSA leakage (half MSB + half LSB) HNP LLL recovery parity
with pure MSB for r = 2^64 - 59.

Exact integer LLL (delta=0.99, Cohen 2.6.7) and a (m+2)-dimensional
Kannan-embedded HNP lattice (scaled integer basis equivalent to rational
weight B/r in the d-coordinate) are used. For each l in {8,12,16} and
m = ceil(1.35*64/l), 20 seeded trials of valid ECDSA congruences
s_i k_i = z_i + d*r_i (mod r) compare exact private-key recovery for:
  (a) pure l-bit MSB leakage (unknown residual < B=2^(64-l));
  (b) split l/2 MSB + l/2 LSB leakage transformed by 2^(-l/2) mod r,
      also reducing to an unknown residual < B.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite experiment only; no ECDLP/security claim.
"""
from fractions import Fraction
import json
import math
import random
import sys
import time

SEED = 9160
R = (1 << 64) - 59
TRIALS = 20
L_VALUES = (8, 12, 16)
DELTA_NUM = 99
DELTA_DEN = 100


def is_prime_64(n):
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Deterministic Miller-Rabin bases for n < 2^64.
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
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


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def nearest_int_div(num, den):
    return (2 * num + den) // (2 * den)


def integer_lll(basis):
    """Exact integer LLL (Cohen Algorithm 2.6.7), delta=99/100."""
    d = len(basis)
    B = [row[:] for row in basis]
    D_arr = [1] * (d + 1)
    lam = [[0] * d for _ in range(d)]

    def incremental_gs(k):
        for j in range(k + 1):
            u = dot(B[k], B[j])
            for i in range(j):
                u = (D_arr[i + 1] * u - lam[k][i] * lam[j][i]) // D_arr[i]
            if j < k:
                lam[k][j] = u
            else:
                D_arr[k + 1] = u

    def red(k, l):
        if 2 * abs(lam[k][l]) <= D_arr[l + 1]:
            return
        q_int = nearest_int_div(lam[k][l], D_arr[l + 1])
        bk = B[k]
        bl = B[l]
        for idx in range(d):
            bk[idx] -= q_int * bl[idx]
        lam[k][l] -= q_int * D_arr[l + 1]
        for i in range(l):
            lam[k][i] -= q_int * lam[l][i]

    def swap_rows(k):
        B[k], B[k - 1] = B[k - 1], B[k]
        for j in range(k - 1):
            lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
        lam_kk1 = lam[k][k - 1]
        b_new = (D_arr[k - 1] * D_arr[k + 1] +
                 lam_kk1 * lam_kk1) // D_arr[k]
        for i in range(k + 1, k_max + 1):
            t = lam[i][k]
            lam[i][k] = (D_arr[k + 1] * lam[i][k - 1] -
                         lam_kk1 * t) // D_arr[k]
            lam[i][k - 1] = (b_new * t + lam_kk1 * lam[i][k]) // D_arr[k + 1]
        D_arr[k] = b_new

    incremental_gs(0)
    k = 1
    k_max = 0
    while k < d:
        if k > k_max:
            k_max = k
            incremental_gs(k)
        red(k, k - 1)
        lhs = DELTA_DEN * (D_arr[k - 1] * D_arr[k + 1] +
                           lam[k][k - 1] ** 2)
        rhs = DELTA_NUM * D_arr[k] ** 2
        if lhs < rhs:
            swap_rows(k)
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1
    return B


def hnp_recover(a_list, b_list, B_bound, r, d_check=None):
    """Solve a_i*d + b_i = small (< B_bound) mod r via (m+2)-dim
    Kannan-embedded integer lattice and exact LLL.
    Basis (scaled by r from rational d-weight B/r):
      rows i<m: r^2 e_i
      row m: (r*a_i..., B, 0)
      row m+1: (r*b_i..., 0, r*B)
    """
    m = len(a_list)
    dim = m + 2
    M = [[0] * dim for _ in range(dim)]
    for i in range(m):
        M[i][i] = r * r
    for i in range(m):
        M[m][i] = r * a_list[i]
        M[m + 1][i] = r * b_list[i]
    M[m][m] = B_bound
    M[m + 1][m + 1] = r * B_bound
    red = integer_lll(M)
    candidates = []
    for row in red:
        # Column m is always a multiple of B_bound.
        if row[m] % B_bound != 0:
            continue
        cm = row[m] // B_bound
        for cand in (cm % r, (-cm) % r):
            if cand in (0,):
                continue
            if all((a_list[i] * cand + b_list[i]) % r < B_bound
                   for i in range(m)):
                candidates.append(cand)
                break
        if candidates:
            break
    if candidates:
        return candidates[0]
    return None


def make_trials(rng, d_true, l, m):
    """Generate m valid ECDSA congruences s_i k_i = z_i + d r_i (mod r)
    and record nonce k_i and signature coefficients (a_i,b_i)."""
    samples = []
    for _ in range(m):
        k = rng.randrange(1, R)
        ri = rng.randrange(1, R)
        si = rng.randrange(1, R)
        zi = (si * k - d_true * ri) % R
        inv_s = pow(si, -1, R)
        a_i = ri * inv_s % R
        b_i = zi * inv_s % R
        if (a_i * d_true + b_i) % R != k:
            raise RuntimeError("ECDSA congruence construction failed")
        samples.append((a_i, b_i, k))
    return samples


def main():
    t0 = time.perf_counter()
    violations = 0
    r_is_prime = is_prime_64(R)
    if not (R == (1 << 64) - 59 and r_is_prime):
        violations += 1

    results = {}
    all_rates_ok = True
    for l in L_VALUES:
        m = math.ceil(1.35 * 64 / l)
        B_bound = 1 << (64 - l)
        half = l // 2
        inv2 = pow(1 << half, -1, R)
        ratio_checks = []
        pure_ok = 0
        split_ok = 0
        for trial in range(TRIALS):
            rng = random.Random(SEED * 1000 + l * 37 + trial)
            d_true = rng.randrange(1, R)
            samples = make_trials(rng, d_true, l, m)
            # Pure l-bit MSB leakage.
            a_pure = []
            b_pure = []
            # Split l/2 MSB + l/2 LSB leakage reduced by 2^(-l/2).
            a_split = []
            b_split = []
            for (a_i, b_i, k) in samples:
                c_hi = k >> (64 - l)
                c_hi_s = k >> (64 - half)
                c_lo = k & ((1 << half) - 1)
                # Pure MSB: k = c_hi*2^(64-l) + x, x < 2^(64-l)=B.
                b_p = (b_i - (c_hi << (64 - l))) % R
                a_pure.append(a_i)
                b_pure.append(b_p)
                # Split: multiply congruence by 2^{-l/2}.
                # k*2^{-h} = c_hi_s*2^(64-l) + k' + c_lo*2^{-h}.
                a_s = a_i * inv2 % R
                b_s = (b_i * inv2 - (c_hi_s << (64 - l)) -
                       c_lo * inv2) % R
                a_split.append(a_s)
                b_split.append(b_s)
            d_pure = hnp_recover(a_pure, b_pure, B_bound, R, d_true)
            d_split = hnp_recover(a_split, b_split, B_bound, R, d_true)
            if d_pure == d_true:
                pure_ok += 1
            if d_split == d_true:
                split_ok += 1
            ratio_checks.append((d_pure == d_true, d_split == d_true))
        pure_rate = pure_ok / TRIALS
        split_rate = split_ok / TRIALS
        diff_ok = abs(split_rate - pure_rate) <= 0.10 + 1e-12
        split_min_ok = split_rate >= 0.85 - 1e-12
        if not (diff_ok and split_min_ok):
            all_rates_ok = False
        results[f"l{l}"] = (m, B_bound, pure_ok, split_ok,
                            pure_rate, split_rate, diff_ok, split_min_ok)
        print(f"l={l} m={m} Bbits={64-l}: pure={pure_ok}/{TRIALS} "
              f"split={split_ok}/{TRIALS} diff_ok={diff_ok} "
              f"split>=85%={split_min_ok}", file=sys.stderr)

    all_ok = (violations == 0 and all_rates_ok)
    out = {
        "task_id": "T-9160",
        "seed": SEED,
        "r": str(R),
        "r_prime_ok": r_is_prime,
        "trials_per_setting": TRIALS,
        "l_values": ",".join(str(l) for l in L_VALUES),
        "all_split_ge_85pct_ok": all(
            results[f"l{l}"][7] for l in L_VALUES),
        "all_parity_within_10pct_ok": all(
            results[f"l{l}"][6] for l in L_VALUES),
        "all_settings_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    for l in L_VALUES:
        m, B_bound, pure_ok, split_ok, pr, sr, diff_ok, smin = results[f"l{l}"]
        out.update({
            f"l{l}_m": m,
            f"l{l}_unknown_bits": 64 - l,
            f"l{l}_pure_ok": pure_ok,
            f"l{l}_pure_rate": round(pr, 4),
            f"l{l}_split_ok": split_ok,
            f"l{l}_split_rate": round(sr, 4),
            f"l{l}_split_ge_85pct_ok": smin,
            f"l{l}_parity_within_10pct_ok": diff_ok,
        })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9160 in {elapsed:.3f}s; "
        + ", ".join(f"l{l}: pure={results[f'l{l}'][2]}/20 "
                    f"split={results[f'l{l}'][3]}/20" for l in L_VALUES)
        + f"; verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
