#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8952:
Geometric Series Assumption (GSA) slope alpha of exact LLL (delta = 0.99)
on 25 seeded 20-dimensional q-ary lattices (q = 65537, k = 10).

Implements exact integer LLL (Cohen Algorithm 2.6.7 / de Weger) with
delta = 99/100, exact integer Gram determinants/scaled Gram-Schmidt
numerators, and exact-Fraction Gram-Schmidt certification of size
reduction and Lovasz condition.  For each reduced basis, computes the
exact rational squared Gram-Schmidt norms ||b_i^*||_2^2, takes
y_i = ln ||b_i^*||_2 = 0.5*ln(||b_i^*||_2^2) for i = 1..20, and fits
    y_i = c + (i - 1) * ln(alpha)
by ordinary least squares.  Reports mean/min/max alpha = exp(slope),
mean R^2, and fraction of lattices with R^2 > 0.90.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite lattice experiment only; no ECDLP complexity or security claim.
"""
from fractions import Fraction
import json
import math
import random
import sys
import time

Q = 65537
D = 20
K = D // 2
N_LATTICES = 25
SEED = 8952
DELTA_NUM = 99
DELTA_DEN = 100


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def nearest_int_div(num, den):
    return (2 * num + den) // (2 * den)


def is_q_prime():
    if Q < 2:
        return False
    d = 2
    while d * d <= Q:
        if Q % d == 0:
            return False
        d += 1
    return True


def make_qary_hnf(d, rng):
    k = d // 2
    m = d - k
    A = [[rng.randrange(0, Q) for _ in range(m)] for _ in range(k)]
    B = []
    for i in range(k):
        row = [0] * d
        row[i] = 1
        for j in range(m):
            row[k + j] = A[i][j]
        B.append(row)
    for j in range(m):
        row = [0] * d
        row[k + j] = Q
        B.append(row)
    return B, A, k, m


def integer_lll(basis):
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


def exact_gs_certify(B):
    d = len(B)
    bstar = []
    norm2 = []
    mu = [[Fraction(0)] * d for _ in range(d)]
    size_ok = True
    lovasz_ok = True
    delta = Fraction(DELTA_NUM, DELTA_DEN)
    for i in range(d):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            num = sum(Fraction(B[i][c]) * bstar[j][c] for c in range(d))
            m = num / norm2[j]
            mu[i][j] = m
            if abs(m) > Fraction(1, 2):
                size_ok = False
            for c in range(d):
                v[c] -= m * bstar[j][c]
        n2 = sum(x * x for x in v)
        if n2 <= 0:
            return False, False, []
        bstar.append(v)
        norm2.append(n2)
        if i >= 1 and norm2[i] < (delta - mu[i][i - 1] ** 2) * norm2[i - 1]:
            lovasz_ok = False
    return size_ok, lovasz_ok, norm2


def check_qary_membership(B_red, A, k, m):
    for v in B_red:
        for j in range(m):
            s = sum(v[i] * A[i][j] for i in range(k)) % Q
            if v[k + j] % Q != s:
                return False
    return True


def fit_alpha_r2(norm2):
    xs = list(range(len(norm2)))
    ys = [0.5 * math.log(float(n)) for n in norm2]
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    slope = sxy / sxx
    intercept = my - slope * mx
    ss_res = sum((y - (intercept + slope * x)) ** 2
                 for x, y in zip(xs, ys))
    ss_tot = sum((y - my) ** 2 for y in ys)
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0.0 else 1.0
    alpha = math.exp(slope)
    return alpha, r2


def main():
    t0 = time.perf_counter()
    violations = 0
    q_ok = is_q_prime()
    if not q_ok:
        violations += 1

    rng = random.Random(SEED)
    alphas = []
    r2s = []
    lll_certified = 0
    membership_ok_count = 0
    per_lattice = []

    for idx in range(N_LATTICES):
        B0, A, k, m = make_qary_hnf(D, rng)
        B = integer_lll(B0)
        size_ok, lovasz_ok, norms = exact_gs_certify(B)
        member_ok = check_qary_membership(B, A, k, m)
        if size_ok and lovasz_ok:
            lll_certified += 1
        else:
            violations += 1
        if member_ok:
            membership_ok_count += 1
        if not norms:
            violations += 1
            continue
        alpha, r2 = fit_alpha_r2(norms)
        alphas.append(alpha)
        r2s.append(r2)
        per_lattice.append((alpha, r2, size_ok and lovasz_ok and member_ok))
        if not (size_ok and lovasz_ok and member_ok):
            violations += 1

    mean_alpha = sum(alphas) / len(alphas) if alphas else 0.0
    min_alpha = min(alphas) if alphas else 0.0
    max_alpha = max(alphas) if alphas else 0.0
    mean_r2 = sum(r2s) / len(r2s) if r2s else 0.0
    r2_gt_90_count = sum(1 for r in r2s if r > 0.90)
    r2_gt_90_frac = r2_gt_90_count / len(r2s) if r2s else 0.0
    mean_alpha_in_band = 0.93 <= mean_alpha <= 0.98
    r2_fraction_ok = r2_gt_90_frac >= 0.90
    all_lll_ok = (lll_certified == N_LATTICES and
                  membership_ok_count == N_LATTICES and
                  len(per_lattice) == N_LATTICES)

    supported = (
        violations == 0
        and q_ok
        and all_lll_ok
        and mean_alpha_in_band
        and r2_fraction_ok
    )

    out = {
        "task": "T-8952",
        "seed": SEED,
        "q": Q,
        "q_prime_ok": q_ok,
        "dimension": D,
        "k": K,
        "n_lattices": N_LATTICES,
        "delta": "99/100",
        "gama_nguyen_alpha_0p9576": 0.9576,
        "mean_alpha": round(mean_alpha, 6),
        "min_alpha": round(min_alpha, 6),
        "max_alpha": round(max_alpha, 6),
        "mean_alpha_in_0p93_0p98_ok": mean_alpha_in_band,
        "mean_alpha_diff_from_0p9576": round(mean_alpha - 0.9576, 6),
        "mean_r2": round(mean_r2, 6),
        "r2_gt_0p90_count": r2_gt_90_count,
        "r2_gt_0p90_fraction": round(r2_gt_90_frac, 6),
        "r2_gt_0p90_fraction_ge_0p90_ok": r2_fraction_ok,
        "lll_exact_certified_count": lll_certified,
        "qary_membership_ok_count": membership_ok_count,
        "all_lll_exact_certified_ok": all_lll_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "computation_ok": violations == 0,
    }
    for idx, (alpha, r2, ok) in enumerate(per_lattice):
        out[f"l{idx}_alpha"] = round(alpha, 6)
        out[f"l{idx}_r2"] = round(r2, 6)
        out[f"l{idx}_ok"] = ok

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0

    print("| lattice | alpha | R^2 | lll_cert |", file=sys.stderr)
    print("|---:|---:|---:|---|", file=sys.stderr)
    for idx, (alpha, r2, ok) in enumerate(per_lattice):
        print(f"| {idx} | {alpha:.6f} | {r2:.6f} | {ok} |", file=sys.stderr)
    print("", file=sys.stderr)
    print("| metric | value | criterion |", file=sys.stderr)
    print("|---|---:|---|", file=sys.stderr)
    print(f"| mean alpha | {mean_alpha:.6f} | in [0.93, 0.98] |", file=sys.stderr)
    print(f"| min / max alpha | {min_alpha:.6f} / {max_alpha:.6f} | - |", file=sys.stderr)
    print(f"| comparison to 0.9576 | {mean_alpha - 0.9576:+.6f} | reference |", file=sys.stderr)
    print(f"| mean R^2 | {mean_r2:.6f} | - |", file=sys.stderr)
    print(f"| R^2 > 0.90 fraction | {r2_gt_90_count}/{N_LATTICES} = {r2_gt_90_frac:.4f} | >= 0.90 |", file=sys.stderr)
    print(f"| exact LLL certified | {lll_certified}/{N_LATTICES} | 25/25 |", file=sys.stderr)
    print(f"Completed T-8952 verification in {elapsed:.3f}s; "
          f"mean_alpha={mean_alpha:.6f} (band={mean_alpha_in_band}), "
          f"mean_r2={mean_r2:.6f}, r2_gt90={r2_gt_90_count}/{N_LATTICES} "
          f"({r2_gt_90_frac:.4f}), lll={lll_certified}/{N_LATTICES}, "
          f"verdict={out['hypothesis_verdict']}, violations={violations}",
          file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
