#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8926:
Babai Nearest-Plane vs. Babai Rounding CVP residual norm and exact
planted-error recovery across d in {8, 12, 16, 20}.

Implements exact integer LLL (delta = 99/100) and exact-Fraction
Gram-Schmidt certification on q-ary lattices q = 65537, k = d/2,
20 seeded lattices per dimension.  For each reduced basis:
  (a) 20 uniform random integer targets (400 per dimension): compute
      Gram-Schmidt Babai Nearest-Plane and Babai Rounding CVP lattice
      vectors and compare mean residual Euclidean norms;
  (b) 20 planted-error targets v0 + e with ||e||_2 = 0.35*||b1*||_2
      (400 per dimension): compare exact recovery counts v == v0 for both
      algorithms.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite lattice
experiment only; no ECDLP complexity or cryptographic security claim.
"""
from fractions import Fraction
import json
import math
import random
import sys
import time

Q = 65537
DIMS = (8, 12, 16, 20)
LATTICES_PER_DIM = 20
TARGETS_PER_LATTICE = 20
SEED = 8926
DELTA_NUM = 99
DELTA_DEN = 100


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def nearest_int_div(num, den):
    return (2 * num + den) // (2 * den)


def bareiss_det(mat):
    n = len(mat)
    M = [row[:] for row in mat]
    prev_pivot = 1
    sign = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            swap_idx = None
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    swap_idx = r
                    break
            if swap_idx is None:
                return 0
            M[k], M[swap_idx] = M[swap_idx], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * piv - M[i][k] * M[k][j]) // prev_pivot
            M[i][k] = 0
        prev_pivot = piv
    return sign * M[n - 1][n - 1]


def integer_lll(basis):
    d = len(basis)
    B = [row[:] for row in basis]
    D = [1] * (d + 1)
    lam = [[0] * d for _ in range(d)]

    def incremental_gs(k):
        for j in range(k + 1):
            u = dot(B[k], B[j])
            for i in range(j):
                u = (D[i + 1] * u - lam[k][i] * lam[j][i]) // D[i]
            if j < k:
                lam[k][j] = u
            else:
                D[k + 1] = u

    def red(k, l):
        if 2 * abs(lam[k][l]) <= D[l + 1]:
            return
        q_int = nearest_int_div(lam[k][l], D[l + 1])
        bk = B[k]
        bl = B[l]
        for idx in range(d):
            bk[idx] -= q_int * bl[idx]
        lam[k][l] -= q_int * D[l + 1]
        for i in range(l):
            lam[k][i] -= q_int * lam[l][i]

    def swap_rows(k):
        B[k], B[k - 1] = B[k - 1], B[k]
        for j in range(k - 1):
            lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
        lam_kk1 = lam[k][k - 1]
        B_new = (D[k - 1] * D[k + 1] + lam_kk1 * lam_kk1) // D[k]
        for i in range(k + 1, k_max + 1):
            t = lam[i][k]
            lam[i][k] = (D[k + 1] * lam[i][k - 1] - lam_kk1 * t) // D[k]
            lam[i][k - 1] = (B_new * t + lam_kk1 * lam[i][k]) // D[k + 1]
        D[k] = B_new

    incremental_gs(0)
    k = 1
    k_max = 0
    while k < d:
        if k > k_max:
            k_max = k
            incremental_gs(k)
        red(k, k - 1)
        lhs = DELTA_DEN * (D[k - 1] * D[k + 1] + lam[k][k - 1] ** 2)
        rhs = DELTA_NUM * D[k] ** 2
        if lhs < rhs:
            swap_rows(k)
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1
    return B


def verify_lll_exact_fraction(B):
    d = len(B)
    b_star = []
    norm2 = []
    mu = [[Fraction(0)] * d for _ in range(d)]
    size_ok = True
    lovasz_ok = True
    delta = Fraction(DELTA_NUM, DELTA_DEN)
    for i in range(d):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            num = sum(Fraction(B[i][c]) * b_star[j][c] for c in range(d))
            m = num / norm2[j]
            mu[i][j] = m
            if abs(m) > Fraction(1, 2):
                size_ok = False
            for c in range(d):
                v[c] -= m * b_star[j][c]
        n2 = sum(x * x for x in v)
        if n2 <= 0:
            return False, False
        b_star.append(v)
        norm2.append(n2)
        if i >= 1 and norm2[i] < (delta - mu[i][i - 1] ** 2) * norm2[i - 1]:
            lovasz_ok = False
    return size_ok, lovasz_ok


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


def check_qary_membership(B_red, A, k, m):
    for v in B_red:
        for j in range(m):
            s = sum(v[i] * A[i][j] for i in range(k)) % Q
            if v[k + j] % Q != s:
                return False
    return True


def gs_float(B):
    d = len(B)
    bstar = []
    norm2 = []
    mu = [[0.0] * d for _ in range(d)]
    for i in range(d):
        v = [float(x) for x in B[i]]
        for j in range(i):
            dotv = sum(float(B[i][k]) * bstar[j][k] for k in range(d))
            m = dotv / norm2[j]
            mu[i][j] = m
            for k in range(d):
                v[k] -= m * bstar[j][k]
        bstar.append(v)
        n2 = sum(x * x for x in v)
        if n2 <= 0.0:
            raise ValueError("degenerate Gram-Schmidt")
        norm2.append(n2)
    return bstar, norm2, mu


def babai_np(B, t, bstar, norm2):
    d = len(B)
    res = [float(x) for x in t]
    coeff = [0] * d
    for i in range(d - 1, -1, -1):
        num = sum(res[k] * bstar[i][k] for k in range(d))
        c = int(math.floor(num / norm2[i] + 0.5))
        coeff[i] = c
        if c != 0:
            row = B[i]
            for k in range(d):
                res[k] -= c * row[k]
    v = [sum(coeff[i] * B[i][k] for i in range(d)) for k in range(d)]
    nrm = math.sqrt(sum((t[k] - v[k]) ** 2 for k in range(d)))
    return v, nrm


def babai_round(B, t, bstar, norm2, mu):
    d = len(B)
    tcoord = [sum(float(t[k]) * bstar[i][k] for k in range(d)) / norm2[i]
              for i in range(d)]
    c_real = [0.0] * d
    for i in range(d - 1, -1, -1):
        val = tcoord[i]
        for j in range(i + 1, d):
            val -= c_real[j] * mu[j][i]
        c_real[i] = val
    coeff = [int(math.floor(x + 0.5)) for x in c_real]
    v = [sum(coeff[i] * B[i][k] for i in range(d)) for k in range(d)]
    nrm = math.sqrt(sum((t[k] - v[k]) ** 2 for k in range(d)))
    return v, nrm


def main():
    t0 = time.perf_counter()
    violations = 0
    q_prime_ok = all(Q % d != 0 for d in range(2, math.isqrt(Q) + 1))
    if not q_prime_ok:
        violations += 1

    out = {
        "task": "T-8926",
        "seed": SEED,
        "q": Q,
        "q_prime_ok": q_prime_ok,
        "lll_delta": "99/100",
        "lattices_per_dim": LATTICES_PER_DIM,
        "targets_per_lattice": TARGETS_PER_LATTICE,
        "total_lattices": len(DIMS) * LATTICES_PER_DIM,
        "no_ecdlp_security_claim": True,
    }
    all_dim_np_smaller = True
    ratio_d20_lt_090 = False
    all_recovery_np_ge = True
    total_planted = 0
    total_np_recovered = 0
    total_round_recovered = 0

    print(
        "| d | lattices | uniform mean NP norm | uniform mean Round norm | "
        "ratio NP/Round | planted recover NP | planted recover Round |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---:|", file=sys.stderr)

    for d in DIMS:
        lat_rng = random.Random(SEED * 100 + d)
        np_norms = []
        round_norms = []
        plant_np_ok = 0
        plant_round_ok = 0
        plant_total = 0
        lll_ok_count = 0
        for lidx in range(LATTICES_PER_DIM):
            B0, A, k, m = make_qary_hnf(d, lat_rng)
            B = integer_lll(B0)
            size_ok, lovasz_ok = verify_lll_exact_fraction(B)
            member_ok = check_qary_membership(B, A, k, m)
            gram = [[dot(B[i], B[j]) for j in range(d)] for i in range(d)]
            det_ok = (bareiss_det(gram) == Q ** (2 * (d - k)))
            if size_ok and lovasz_ok and member_ok and det_ok:
                lll_ok_count += 1
            else:
                violations += 1
            bstar, norm2, mu = gs_float(B)
            # Uniform random integer targets.
            trng = random.Random(SEED * 10000 + d * 1000 + lidx)
            for _ in range(TARGETS_PER_LATTICE):
                t = [trng.randrange(0, Q) for _ in range(d)]
                _, n_np = babai_np(B, t, bstar, norm2)
                _, n_round = babai_round(B, t, bstar, norm2, mu)
                np_norms.append(n_np)
                round_norms.append(n_round)
            # Planted-error targets.
            b1star_norm = math.sqrt(norm2[0])
            for _ in range(TARGETS_PER_LATTICE):
                coeff0 = [trng.randrange(-3, 4) for _ in range(d)]
                v0 = [sum(coeff0[i] * B[i][c] for i in range(d))
                      for c in range(d)]
                g = [trng.uniform(-1.0, 1.0) for _ in range(d)]
                gn = math.sqrt(sum(x * x for x in g))
                if gn == 0.0:
                    g[0] = 1.0
                    gn = 1.0
                scale = 0.35 * b1star_norm / gn
                t = [v0[c] + g[c] * scale for c in range(d)]
                v_np, _ = babai_np(B, t, bstar, norm2)
                v_r, _ = babai_round(B, t, bstar, norm2, mu)
                plant_total += 1
                if v_np == v0:
                    plant_np_ok += 1
                if v_r == v0:
                    plant_round_ok += 1

        mean_np = sum(np_norms) / len(np_norms)
        mean_round = sum(round_norms) / len(round_norms)
        ratio = mean_np / mean_round
        rec_np = plant_np_ok / plant_total
        rec_r = plant_round_ok / plant_total
        np_smaller = (mean_np < mean_round)
        if not np_smaller:
            all_dim_np_smaller = False
            violations += 1
        if d == 20:
            ratio_d20_lt_090 = (ratio < 0.90)
            if not ratio_d20_lt_090:
                violations += 1
        np_higher = (rec_np > rec_r)
        np_ge = (rec_np >= rec_r)
        if not np_ge:
            all_recovery_np_ge = False
            violations += 1
        total_planted += plant_total
        total_np_recovered += plant_np_ok
        total_round_recovered += plant_round_ok
        if lll_ok_count != LATTICES_PER_DIM:
            violations += 1
        out.update({
            f"d{d}_lattices": LATTICES_PER_DIM,
            f"d{d}_lll_certified": lll_ok_count,
            f"d{d}_uniform_queries": len(np_norms),
            f"d{d}_np_mean_norm": round(mean_np, 6),
            f"d{d}_round_mean_norm": round(mean_round, 6),
            f"d{d}_np_over_round_ratio": round(ratio, 6),
            f"d{d}_np_strictly_smaller_ok": np_smaller,
            f"d{d}_planted_total": plant_total,
            f"d{d}_planted_np_recovered": plant_np_ok,
            f"d{d}_planted_round_recovered": plant_round_ok,
            f"d{d}_planted_np_rate": round(rec_np, 6),
            f"d{d}_planted_round_rate": round(rec_r, 6),
            f"d{d}_np_recovery_strictly_higher_ok": np_higher,
            f"d{d}_np_recovery_ge_round_ok": np_ge,
        })
        print(
            f"| {d} | {LATTICES_PER_DIM} | {mean_np:.4f} | {mean_round:.4f} | "
            f"{ratio:.4f} | {plant_np_ok}/{plant_total} | "
            f"{plant_round_ok}/{plant_total} |",
            file=sys.stderr,
        )

    aggregate_np_rate = (total_np_recovered / total_planted
                         if total_planted else 0.0)
    aggregate_round_rate = (total_round_recovered / total_planted
                            if total_planted else 0.0)
    aggregate_np_higher = (aggregate_np_rate > aggregate_round_rate)
    supported = (
        violations == 0
        and q_prime_ok
        and all_dim_np_smaller
        and ratio_d20_lt_090
        and all_recovery_np_ge
        and aggregate_np_higher
    )
    out.update({
        "all_dimensions_np_smaller_ok": all_dim_np_smaller,
        "d20_ratio_lt_0p90_ok": ratio_d20_lt_090,
        "all_dimensions_np_recovery_ge_round_ok": all_recovery_np_ge,
        "planted_total_all_dims": total_planted,
        "planted_np_recovered_all_dims": total_np_recovered,
        "planted_round_recovered_all_dims": total_round_recovered,
        "aggregate_np_recovery_rate": round(aggregate_np_rate, 6),
        "aggregate_round_recovery_rate": round(aggregate_round_rate, 6),
        "aggregate_np_recovery_strictly_higher_ok": aggregate_np_higher,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8926 verification in {elapsed:.3f}s; "
        f"all_np_smaller={all_dim_np_smaller}, ratio_d20_ok={ratio_d20_lt_090}, "
        f"aggregate_recovery_np_higher={aggregate_np_higher} "
        f"({total_np_recovered}/{total_planted} vs "
        f"{total_round_recovered}/{total_planted}), "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
