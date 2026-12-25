#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9216:
Kannan-embedded exact-integer LLL (delta = 3/4) Hidden Number Problem (HNP) phase
transition on 64-bit ECDSA with ell = 8 zero-MSB nonces across m in {8, 10, 12}.

Parameters:
  - Prime modulus q = 18446744073709551557 = 2^64 - 59 (certified prime via 12-base det. MR)
  - ell = 8 known zero MSBs: B = floor(q / 2^8) = 72057594037927935, nonces k_i in [1, B)
  - Biased ECDSA signatures (r_i, s_i, h_i) with s_i = k_i^{-1}*(h_i + r_i*d) mod q,
    rewritten as k_i = t_i*d + u_i (mod q) where t_i = r_i*s_i^{-1}, u_i = h_i*s_i^{-1} mod q
  - Exact-integer de Weger LLL (delta = 3/4, zero floating point, verified exact
    size-reduction and Lovasz postconditions on every reduced basis)
  - Primary benchmark: exact textbook Nguyen-Shparlinski Kannan-embedded HNP lattice
    (multiplied by q to stay 100% integral with zero approximation of B/q):
      rows 0..m-1:  q^2 * e_i
      row m:        (q*t_0, ..., q*t_{m-1}, B, 0)
      row m+1:      (q*u_0, ..., q*u_{m-1}, 0, q*B)
      target vec:   (q*k_0, ..., q*k_{m-1}, B*d, q*B)  (exact norm ~ sqrt(m/3 + 4/3)*q*B)
  - Supplementary control: centered Kannan-embedded HNP lattice (e_i = k_i - floor(B/2),
    scaled by 2*q to stay 100% integral; recentering gains +1 effective bit/signature).
"""

import json
import random
import sys
import time


SEED = 9216
Q = 18446744073709551557  # 2^64 - 59
ELL = 8
B = Q >> ELL  # floor(q / 2^8) = 72057594037927935
M_VALUES = (8, 10, 12)
N_TRIALS = 20


def is_prime_64(n: int) -> bool:
    """Deterministic Miller-Rabin for all 64-bit integers (first 12 prime bases)."""
    if n < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in bases:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def dot(u, v) -> int:
    return sum(a * b for a, b in zip(u, v))


def round_div(num: int, den: int) -> int:
    """Exact nearest-integer division for den > 0."""
    return (2 * num + den) // (2 * den)


def exact_integer_lll(basis_rows, delta_num: int = 3, delta_den: int = 4):
    """
    Exact-integer LLL algorithm (de Weger 1987 / Cohen CCANT Alg. 2.6.7).
    Strictly integer arithmetic: d[i+1] = Gram determinant of b_0..b_i, lam[i][j] = d[j+1]*mu_{i,j}.
    Verifies exact size-reduction |2*lam[i][j]| <= d[j+1] and exact Lovasz condition
    delta_den*(d[k-1]*d[k+1] + lam[k][k-1]^2) >= delta_num*d[k]^2 on the output basis.
    """
    n = len(basis_rows)
    b = [list(row) for row in basis_rows]
    d = [1] * (n + 1)
    lam = [[0] * n for _ in range(n)]

    for i in range(n):
        for j in range(i + 1):
            u = dot(b[i], b[j])
            for k in range(j):
                u = (d[k + 1] * u - lam[i][k] * lam[j][k]) // d[k]
            if j < i:
                lam[i][j] = u
            else:
                d[i + 1] = u

    def size_reduce(k: int, l: int):
        if 2 * abs(lam[k][l]) > d[l + 1]:
            q_val = round_div(lam[k][l], d[l + 1])
            bk = b[k]
            bl = b[l]
            for idx in range(len(bk)):
                bk[idx] -= q_val * bl[idx]
            lam[k][l] -= q_val * d[l + 1]
            for j in range(l):
                lam[k][j] -= q_val * lam[l][j]

    k = 1
    while k < n:
        size_reduce(k, k - 1)
        if delta_den * (d[k - 1] * d[k + 1] + lam[k][k - 1] * lam[k][k - 1]) < delta_num * d[k] * d[k]:
            b[k], b[k - 1] = b[k - 1], b[k]
            for j in range(k - 1):
                lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
            lam_old = lam[k][k - 1]
            B_val = (d[k - 1] * d[k + 1] + lam_old * lam_old) // d[k]
            for i in range(k + 1, n):
                t = lam[i][k]
                lam[i][k] = (d[k + 1] * lam[i][k - 1] - lam_old * t) // d[k]
                lam[i][k - 1] = (B_val * t + lam_old * lam[i][k]) // d[k + 1]
            d[k] = B_val
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                size_reduce(k, l)
            k += 1

    lll_valid = True
    for i in range(n):
        for j in range(i):
            if 2 * abs(lam[i][j]) > d[j + 1]:
                lll_valid = False
    for i in range(1, n):
        if delta_den * (d[i - 1] * d[i + 1] + lam[i][i - 1] * lam[i][i - 1]) < delta_num * d[i] * d[i]:
            lll_valid = False
    return b, lll_valid


def generate_instance(rng: random.Random, m: int):
    """Generate a secret key d in [1, q) and m biased ECDSA signatures with k_i in [1, B)."""
    d_true = rng.randrange(1, Q)
    sigs = []
    for _ in range(m):
        while True:
            k_i = rng.randrange(1, B)
            r_i = rng.randrange(1, Q)
            h_i = rng.randrange(0, Q)
            s_i = (pow(k_i, -1, Q) * (h_i + r_i * d_true)) % Q
            if s_i != 0:
                sigs.append((r_i, s_i, h_i, k_i))
                break
    return d_true, sigs


def verify_key_against_sigs(d_cand: int, sigs) -> bool:
    """Verify candidate key d_cand recovers valid nonces k_i in [1, B) for all m signatures."""
    d_cand %= Q
    if d_cand == 0:
        return False
    for r_i, s_i, h_i, _ in sigs:
        k_cand = ((h_i + r_i * d_cand) * pow(s_i, -1, Q)) % Q
        if not (1 <= k_cand < B):
            return False
        if (s_i * k_cand - (h_i + r_i * d_cand)) % Q != 0:
            return False
    return True


def build_kannan_hnp_basis(sigs, centered: bool):
    """
    Build exact integer (m + 2) x (m + 2) Kannan-embedded HNP basis (exact q-scaled):
      - Uncentered (textbook Nguyen-Shparlinski):
          rows 0..m-1:  q^2 * e_i
          row m:        (q*t_0, ..., q*t_{m-1}, B, 0)
          row m+1:      (q*u_0, ..., q*u_{m-1}, 0, q*B)
          target vec:   (q*k_0, ..., q*k_{m-1}, B*d, q*B)
      - Centered (recentering e_i = k_i - floor(B/2), halving coordinate range to [-B/2, B/2]):
          rows 0..m-1:  2*q^2 * e_i
          row m:        (2*q*t_0, ..., 2*q*t_{m-1}, B, 0)
          row m+1:      (2*q*((u_0 - c) mod q), ..., 2*q*((u_{m-1} - c) mod q), 0, q*B)
          target vec:   (2*q*(k_0 - c), ..., 2*q*(k_{m-1} - c), B*d, q*B)
    """
    m = len(sigs)
    mult = 2 if centered else 1
    center = (B >> 1) if centered else 0
    w_embed = Q * B
    d_weight = B

    t_vals = []
    u_vals = []
    for r_i, s_i, h_i, _ in sigs:
        s_inv = pow(s_i, -1, Q)
        t_vals.append((r_i * s_inv) % Q)
        u_vals.append(((h_i * s_inv) - center) % Q)

    rows = []
    for i in range(m):
        row = [0] * (m + 2)
        row[i] = mult * Q * Q
        rows.append(row)

    row_d = [mult * Q * t_i for t_i in t_vals] + [d_weight, 0]
    row_u = [mult * Q * u_i for u_i in u_vals] + [0, w_embed]
    rows.append(row_d)
    rows.append(row_u)
    return rows, d_weight, w_embed


def inspect_reduced_basis(reduced_basis, d_weight: int, w_embed: int, d_true: int, sigs):
    """
    Inspect all short basis vectors v with v[m+1] == +-w_embed and v[m] divisible by d_weight.
    Returns (recovered_true_key, verified_sig_ok, spurious_bias_matching_keys).
    """
    m = len(sigs)
    recovered_true = False
    verified_sig_ok = False
    spurious_keys = set()

    for v in reduced_basis:
        last = v[m + 1]
        if last != w_embed and last != -w_embed:
            continue
        sign = 1 if last == w_embed else -1
        coord_d = sign * v[m]
        if coord_d % d_weight != 0:
            continue
        d_cand = (coord_d // d_weight) % Q
        if d_cand == d_true:
            recovered_true = True
            verified_sig_ok = verify_key_against_sigs(d_cand, sigs)
        elif verify_key_against_sigs(d_cand, sigs):
            spurious_keys.add(d_cand)

    return recovered_true, verified_sig_ok, len(spurious_keys)


def main():
    t0 = time.perf_counter()
    violations = 0

    q_prime_ok = is_prime_64(Q) and (Q == (1 << 64) - 59)
    b_ok = (B == Q // (1 << ELL))
    if not (q_prime_ok and b_ok):
        violations += 1

    rng = random.Random(SEED)
    out = {
        "task_id": "T-9216",
        "seed": SEED,
        "q": str(Q),
        "q_prime_ok": q_prime_ok,
        "ell": ELL,
        "B": str(B),
        "lll_delta": "3/4",
        "trials_per_m": N_TRIALS,
    }

    all_lll_valid = True
    uncentered_counts = {}
    centered_counts = {}

    for m in M_VALUES:
        unc_rec = 0
        unc_sig_ok = 0
        unc_spurious = 0
        cen_rec = 0
        cen_sig_ok = 0
        cen_spurious = 0
        lll_ok_count = 0

        for _ in range(N_TRIALS):
            d_true, sigs = generate_instance(rng, m)
            if not verify_key_against_sigs(d_true, sigs):
                violations += 1

            # 1. Primary textbook uncentered Kannan-embedded HNP lattice
            basis_u, dw_u, w_u = build_kannan_hnp_basis(sigs, centered=False)
            red_u, valid_u = exact_integer_lll(basis_u, 3, 4)
            if not valid_u:
                all_lll_valid = False
                violations += 1
            else:
                lll_ok_count += 1
            rec_u, sig_u, sp_u = inspect_reduced_basis(red_u, dw_u, w_u, d_true, sigs)
            if rec_u:
                unc_rec += 1
                if sig_u:
                    unc_sig_ok += 1
                else:
                    violations += 1
            unc_spurious += sp_u

            # 2. Supplementary centered Kannan-embedded HNP control (+1 effective bit/sig)
            basis_c, dw_c, w_c = build_kannan_hnp_basis(sigs, centered=True)
            red_c, valid_c = exact_integer_lll(basis_c, 3, 4)
            if not valid_c:
                all_lll_valid = False
                violations += 1
            else:
                lll_ok_count += 1
            rec_c, sig_c, sp_c = inspect_reduced_basis(red_c, dw_c, w_c, d_true, sigs)
            if rec_c:
                cen_rec += 1
                if sig_c:
                    cen_sig_ok += 1
                else:
                    violations += 1
            cen_spurious += sp_c

        uncentered_counts[m] = unc_rec
        centered_counts[m] = cen_rec
        out[f"m{m}_uncentered_recovered"] = unc_rec
        out[f"m{m}_uncentered_rate_pct"] = round(100.0 * unc_rec / N_TRIALS, 2)
        out[f"m{m}_uncentered_sig_verified"] = unc_sig_ok
        out[f"m{m}_uncentered_spurious_keys"] = unc_spurious
        out[f"m{m}_centered_recovered"] = cen_rec
        out[f"m{m}_centered_rate_pct"] = round(100.0 * cen_rec / N_TRIALS, 2)
        out[f"m{m}_centered_sig_verified"] = cen_sig_ok
        out[f"m{m}_centered_spurious_keys"] = cen_spurious
        out[f"m{m}_lll_postconditions_ok"] = lll_ok_count

    m12_100pct = (uncentered_counts[12] == N_TRIALS)
    m8_lt_50pct = (uncentered_counts[8] * 2 < N_TRIALS)
    supported = m12_100pct and m8_lt_50pct
    verdict = "SUPPORTED" if supported else "REFUTED"

    all_ok = (violations == 0 and q_prime_ok and b_ok and all_lll_valid and supported)
    assert all_ok

    out.update({
        "all_lll_postconditions_ok": all_lll_valid,
        "m12_100pct_ok": m12_100pct,
        "m8_lt_50pct_ok": m8_lt_50pct,
        "verdict": verdict,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    })

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9216.py] q=2^64-59, ell=8, exact-Z LLL(3/4): "
        f"uncentered m=8:{uncentered_counts[8]}/20 m=10:{uncentered_counts[10]}/20 m=12:{uncentered_counts[12]}/20; "
        f"centered control m=8:{centered_counts[8]}/20 m=10:{centered_counts[10]}/20 m=12:{centered_counts[12]}/20; "
        f"verdict={verdict}, violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
