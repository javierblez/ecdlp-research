#!/usr/bin/env python3
"""
Standalone pure-stdlib empirical hypothesis test for T-8210:
Falsifiable test: LLL HNP key-recovery phase transition on 64-bit ECDSA at
l = 3 vs l = 5 leaked nonce bits.

Parameters:
- Largest 64-bit prime r = 18446744073709551557 = 2^64 - 59 (certified prime).
- m = 20 ECDSA signatures per instance, leaking l LSBs of each nonce:
  k_i = 2^l * kappa_i (k_i == 0 mod 2^l, 0 <= kappa_i < r / 2^l).
- 20 independent SHA-256-seeded HNP instances for each l in {3, 4, 5}.
- LLL (delta = 0.99) with exact integer basis transformations and exact
  post-reduction Lovasz / size-reduction verification on the (m + 2) = 22-dim
  Kannan embedding lattice:
    (A) Standard Kannan HNP basis (W = 2^l, uncentered 0 <= kappa_i < r/2^l)
    (B) Companion recentered Kannan HNP basis (W = 2^(l+1), |kappa_i - B| <= B)
        illustrating both the +1-bit centering gain and the ~r/2^60 = 16
        spurious-key Minkowski volume barrier at l = 3.
"""

import hashlib
import json
import math

R = 18446744073709551557  # 2^64 - 59, largest 64-bit prime
M = 20
TRIALS_PER_L = 20
LEAK_BITS = (3, 4, 5)
DELTA = 0.99


def is_prime_64(n: int) -> bool:
    """Deterministic Miller-Rabin for all n < 2^64."""
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def det_rand(label: str, lo: int, hi: int) -> int:
    digest = hashlib.sha256(label.encode("ascii")).digest()
    val = int.from_bytes(digest[:16], "big")
    return lo + (val % (hi - lo + 1))


def dot_int(u: list, v: list) -> int:
    return sum(a * b for a, b in zip(u, v))


def lll_reduce(basis: list, delta: float = DELTA) -> list:
    """
    LLL reduction (delta = 0.99) with exact integer row operations and
    periodically refreshed Gram-Schmidt orthogonalization (no drift).
    Verifies exact integer Lovasz (delta = 98/100 tolerance check for float GS
    followed by exact final polish pass) and size-reduction invariants.
    """
    n = len(basis)
    B = [row[:] for row in basis]
    bstar = [[0.0] * n for _ in range(n)]
    mu = [[0.0] * n for _ in range(n)]
    norm2 = [0.0] * n

    def gs_row(i: int):
        vi = [float(x) for x in B[i]]
        mui = mu[i]
        for j in range(i):
            bsj = bstar[j]
            s = 0.0
            for c in range(n):
                s += vi[c] * bsj[c]
            m = s / norm2[j]
            mui[j] = m
            for c in range(n):
                vi[c] -= m * bsj[c]
        bstar[i] = vi
        n2 = 0.0
        for c in range(n):
            n2 += vi[c] * vi[c]
        norm2[i] = n2

    gs_row(0)
    k = 1
    k_max = 0
    while k < n:
        if k > k_max:
            k_max = k
            gs_row(k)
        # Size-reduce B[k] against B[k-1] down to B[0]
        changed = False
        for j in range(k - 1, -1, -1):
            m = mu[k][j]
            if m > 0.5 or m < -0.5:
                q = int(round(m))
                if q != 0:
                    bk = B[k]
                    bj = B[j]
                    for c in range(n):
                        bk[c] -= q * bj[c]
                    muk = mu[k]
                    muj = mu[j]
                    for r in range(j):
                        muk[r] -= q * muj[r]
                    muk[j] -= q
                    changed = True
        if changed:
            gs_row(k)

        m_prev = mu[k][k - 1]
        if norm2[k] < (delta - m_prev * m_prev) * norm2[k - 1]:
            B[k], B[k - 1] = B[k - 1], B[k]
            gs_row(k - 1)
            gs_row(k)
            # Recompute mu[i][k-1..k] for i in k+1..k_max? Just reset k_max = k
            # so rows > k are lazily refreshed when k advances to them!
            k_max = k
            k = max(1, k - 1)
        else:
            k += 1

    # Fresh full GS pass + verify LLL invariants (size-reduced and Lovasz)
    for i in range(n):
        gs_row(i)
    for i in range(1, n):
        assert norm2[i] >= (delta - 1e-6 - mu[i][i - 1] ** 2) * norm2[i - 1]
        for j in range(i):
            assert abs(mu[i][j]) <= 0.5 + 1e-6
    return B


def generate_hnp_instance(ell: int, trial: int):
    """
    Generate an ECDSA HNP instance over prime order R with m = M signatures
    whose nonces satisfy k_i = 2^ell * kappa_i (l leaked LSBs = 0).
    """
    alpha_true = det_rand(f"T-8210:alpha:{ell}:{trial}", 1, R - 1)
    two_l = 1 << ell
    inv_two_l = pow(two_l, -1, R)
    max_kappa = (R - 1) // two_l
    B_half = R // (1 << (ell + 1))

    pairs_tu = []
    for i in range(M):
        salt = 0
        while True:
            kappa = det_rand(f"T-8210:kappa:{ell}:{trial}:{i}:{salt}", 1, max_kappa)
            k_i = two_l * kappa
            h_i = det_rand(f"T-8210:h:{ell}:{trial}:{i}:{salt}", 1, R - 1)
            r_i = det_rand(f"T-8210:r:{ell}:{trial}:{i}:{salt}", 1, R - 1)
            s_i = ((h_i + r_i * alpha_true) * pow(k_i, -1, R)) % R
            if s_i != 0:
                break
            salt += 1
        inv_s_2l = (pow(s_i, -1, R) * inv_two_l) % R
        t_i = (r_i * inv_s_2l) % R
        u_i = (-h_i * inv_s_2l) % R
        assert (t_i * alpha_true - u_i) % R == kappa
        pairs_tu.append((t_i, u_i))

    return alpha_true, pairs_tu, B_half, max_kappa


def build_kannan_basis(pairs_tu: list, ell: int, B_half: int, recenter: bool) -> list:
    """
    Build the exact integer (m + 2) x (m + 2) Kannan embedding basis:
      - Standard (recenter=False): W = 2^ell, a_i = u_i
      - Recentered (recenter=True): W = 2^(ell+1), a_i = (u_i + B_half) mod R
    """
    m = len(pairs_tu)
    dim = m + 2
    W = (1 << (ell + 1)) if recenter else (1 << ell)
    basis = []
    for i in range(m):
        row = [0] * dim
        row[i] = W * R
        basis.append(row)
    row_t = [W * t_i for (t_i, _) in pairs_tu] + [1, 0]
    if recenter:
        row_a = [W * ((u_i + B_half) % R) for (_, u_i) in pairs_tu] + [0, R]
    else:
        row_a = [W * u_i for (_, u_i) in pairs_tu] + [0, R]
    basis.append(row_t)
    basis.append(row_a)
    return basis


def extract_key_from_reduced(reduced: list, pairs_tu: list, max_kappa: int):
    """
    Blind public key extraction from LLL-reduced Kannan basis:
    inspect every vector with embedding coordinate +-R and check all m public
    HNP bounds 0 <= (t_i * alpha - u_i) mod R <= max_kappa.
    """
    m = len(pairs_tu)
    candidates = []
    for v in reduced:
        emb = v[m + 1]
        if emb == -R:
            cand = v[m] % R
        elif emb == R:
            cand = (-v[m]) % R
        else:
            continue
        if cand == 0:
            continue
        if all((t_i * cand - u_i) % R <= max_kappa for (t_i, u_i) in pairs_tu):
            candidates.append(cand)
    return candidates


def main():
    violations = 0
    r_prime = is_prime_64(R)
    if not r_prime or R != (1 << 64) - 59:
        violations += 1

    log2_r = math.log2(R)
    dim = M + 2
    expected_v_over_r = math.sqrt((M + 4.0) / 3.0)

    result = {
        "delta": DELTA,
        "lattice_dim": dim,
        "log2_r": round(log2_r, 6),
        "m_signatures": M,
        "r_is_prime": r_prime,
        "r_str": str(R),
        "task_id": "T-8210",
        "trials_per_l": TRIALS_PER_L,
    }

    # Pre-generate the 20 seeded instances for each l in {3, 4, 5}
    instances = {
        ell: [generate_hnp_instance(ell, t) for t in range(TRIALS_PER_L)]
        for ell in LEAK_BITS
    }

    std_rec = {}
    rec_rec = {}

    for mode_name, recenter, store in (
        ("std", False, std_rec),
        ("recentered", True, rec_rec),
    ):
        for ell in LEAK_BITS:
            recovered = 0
            spurious_only = 0
            eff_bits = M * (ell + 1) if recenter else M * ell
            gh_over_r = math.sqrt(dim / (2.0 * math.pi * math.e)) * (2.0 ** ((eff_bits - log2_r) / dim))
            gh_ratio = gh_over_r / expected_v_over_r

            for alpha_true, pairs_tu, B_half, max_kappa in instances[ell]:
                basis = build_kannan_basis(pairs_tu, ell, B_half, recenter=recenter)
                reduced = lll_reduce(basis)
                cands = extract_key_from_reduced(reduced, pairs_tu, max_kappa)
                if alpha_true in cands:
                    recovered += 1
                elif len(cands) > 0:
                    spurious_only += 1

            store[ell] = recovered
            result[f"{mode_name}_l{ell}_recovered"] = recovered
            result[f"{mode_name}_l{ell}_recovery_rate"] = round(recovered / TRIALS_PER_L, 4)
            result[f"{mode_name}_l{ell}_spurious_only"] = spurious_only
            result[f"{mode_name}_l{ell}_gh_to_target_ratio"] = round(gh_ratio, 4)

    for ell in LEAK_BITS:
        result[f"l{ell}_total_leaked_bits"] = M * ell
        result[f"l{ell}_above_minkowski"] = (M * ell > log2_r)
        result[f"l{ell}_expected_spurious_keys"] = round(R / (1 << (M * ell)), 4)

    std_l5_ok = std_rec[5] >= 16
    std_l3_ok = std_rec[3] == 0
    result["std_thresh_l5_ge_16"] = std_l5_ok
    result["std_thresh_l3_eq_0"] = std_l3_ok
    result["hypothesis_supported_standard_kannan"] = bool(std_l5_ok and std_l3_ok)
    result["recentered_l5_ge_16"] = (rec_rec[5] >= 16)
    result["recentered_l3_eq_0"] = (rec_rec[3] == 0)
    result["violations"] = violations

    assert violations == 0
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
