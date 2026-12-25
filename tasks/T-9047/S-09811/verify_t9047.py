#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9047:
Exact LLL (delta = 99/100) vs exact Schnorr-Euchner SVP enumeration on
seeded q-ary lattices for dimensions d in {10, 14, 18}.

Lattices: q = 65537, k = d/2, m = d-k.  For random A (k x m) mod q,
basis rows are [I_k | A] and [0 | q I_m], determinant q^m = q^(d/2).

Methods:
  - exact integer LLL (Cohen Algorithm 2.6.7, delta=99/100) with exact
    Fraction Gram-Schmidt size/Lovasz certification;
  - exact Schnorr-Euchner depth-first SVP enumeration using exact
    Fraction Gram-Schmidt coefficients and exact rational integer bounds,
    pruned only by the current shortest integer vector norm, so the
    returned minimum is guaranteed to be lambda_1(Lambda);
  - Gaussian heuristic GH = sqrt(d/(2*pi*e)) * det(Lambda)^(1/d)
    = sqrt(d/(2*pi*e)) * sqrt(q).

For each d, 15 seeded lattices are generated with
random.Random(9047*100 + d).  Reports exact-SVP hit rate of LLL,
mean ||b1_LLL|| / lambda_1, and mean lambda_1 / GH.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite lattice experiment only; no ECDLP complexity or security claim.
"""
from fractions import Fraction
import json
import math
import random
import sys
import time

SEED = 9047
Q = 65537
D_VALUES = (10, 14, 18)
N_LATTICES = 15
DELTA_NUM = 99
DELTA_DEN = 100
GH_LOW = 0.80
GH_HIGH = 1.15
RATIO_MAX_D18 = 1.25


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def nearest_int_div(num, den):
    return (2 * num + den) // (2 * den)


def integer_lll(basis):
    """Exact integer LLL, Cohen Algorithm 2.6.7, delta = 99/100."""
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


def exact_gs(B):
    """Exact Fraction Gram-Schmidt: mu, squared norms, and LLL cert flags."""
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
            return mu, norm2, False, False
        bstar.append(v)
        norm2.append(n2)
        if i >= 1 and norm2[i] < (delta - mu[i][i - 1] ** 2) * norm2[i - 1]:
            lovasz_ok = False
    return mu, norm2, size_ok, lovasz_ok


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


def qary_membership_ok(B, A, k, m):
    for v in B:
        for j in range(m):
            s = sum(v[i] * A[i][j] for i in range(k)) % Q
            if v[k + j] % Q != s:
                return False
    return True


def exact_svp_enum(B, mu, norm2):
    """Exact Schnorr-Euchner depth-first SVP enumeration (pruned only by
    current shortest integer vector norm).  Returns (lambda1_sq, nodes)."""
    d = len(B)
    best = [sum(x * x for x in B[0])]
    best_vec = [None]
    x = [0] * d
    nodes = [0]

    def rec(k, partial):
        nodes[0] += 1
        off = Fraction(0)
        for i in range(k + 1, d):
            if x[i]:
                off += x[i] * mu[i][k]
        rem = best[0] - partial
        if rem <= 0:
            return
        Bk = norm2[k]
        ratio = rem / Bk
        rnum = ratio.numerator
        rden = ratio.denominator
        cnum = -off.numerator
        cden = off.denominator
        # |x_k*cden - cnum| <= cden*sqrt(rnum/rden), floored exactly.
        M = math.isqrt((cden * cden * rnum) // rden)
        lo = (cnum - M + cden - 1) // cden
        hi = (cnum + M) // cden
        if lo > hi:
            return
        xs = list(range(lo, hi + 1))
        xs.sort(key=lambda xx: abs(xx * cden - cnum))
        for xx in xs:
            y = Fraction(xx) + off
            add = Bk * y * y
            if partial + add >= best[0]:
                continue
            x[k] = xx
            if k == 0:
                if any(z != 0 for z in x):
                    vec = [sum(x[i] * B[i][c] for i in range(d))
                           for c in range(d)]
                    nsq = sum(v * v for v in vec)
                    if nsq < best[0]:
                        best[0] = nsq
                        best_vec[0] = x[:]
            else:
                rec(k - 1, partial + add)
        x[k] = 0

    rec(d - 1, Fraction(0))
    return best[0], nodes[0]


def main():
    t0 = time.perf_counter()
    violations = 0
    q_ok = (Q == 65537)
    if q_ok:
        d = 2
        while d * d <= Q:
            if Q % d == 0:
                q_ok = False
                break
            d += 1
    if not q_ok:
        violations += 1

    out = {
        "task": "T-9047",
        "seed": SEED,
        "q": Q,
        "q_prime_ok": q_ok,
        "n_lattices_per_d": N_LATTICES,
        "delta": "99/100",
        "d_values": "10,14,18",
        "all_lambda1_le_b1_ok": True,
        "all_lll_gs_certified_ok": True,
        "all_qary_membership_ok": True,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| d | lattice | b1_LLL^2 | lambda1^2 | b1/lambda1 | lambda1/GH | "
        "LLL hit | nodes | LLL cert |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---:|---:|---|---:|---|",
        file=sys.stderr,
    )

    per_d_stats = {}
    all_ratio_gh = []
    all_approx_ratios = []
    total_hits = 0
    total_lattices = 0
    max_nodes = 0
    for d in D_VALUES:
        rng = random.Random(SEED * 100 + d)
        hits = 0
        ratios_approx = []
        ratios_gh = []
        nodes_d = 0
        max_ratio_d = 0.0
        for idx in range(N_LATTICES):
            B0, A, k, m = make_qary_hnf(d, rng)
            B = integer_lll(B0)
            mu, norm2, size_ok, lovasz_ok = exact_gs(B)
            mem_ok = qary_membership_ok(B, A, k, m)
            if not (size_ok and lovasz_ok):
                out["all_lll_gs_certified_ok"] = False
                violations += 1
            if not mem_ok:
                out["all_qary_membership_ok"] = False
                violations += 1
            b1_sq = sum(x * x for x in B[0])
            lam1_sq, nodes = exact_svp_enum(B, mu, norm2)
            nodes_d += nodes
            if nodes > max_nodes:
                max_nodes = nodes
            if lam1_sq > b1_sq:
                out["all_lambda1_le_b1_ok"] = False
                violations += 1
            hit = (lam1_sq == b1_sq)
            if hit:
                hits += 1
            ratio_approx = math.sqrt(b1_sq) / math.sqrt(lam1_sq)
            det_root = Q ** 0.5  # det = q^(d/2), det^(1/d) = q^(1/2)
            gh = math.sqrt(d / (2.0 * math.pi * math.e)) * det_root
            ratio_gh = math.sqrt(lam1_sq) / gh
            ratios_approx.append(ratio_approx)
            ratios_gh.append(ratio_gh)
            if ratio_approx > max_ratio_d:
                max_ratio_d = ratio_approx
            all_approx_ratios.append(ratio_approx)
            all_ratio_gh.append(ratio_gh)
            total_hits += 1 if hit else 0
            total_lattices += 1
            print(
                f"| {d} | {idx} | {b1_sq} | {lam1_sq} | "
                f"{ratio_approx:.6f} | {ratio_gh:.6f} | {hit} | "
                f"{nodes} | {size_ok and lovasz_ok and mem_ok} |",
                file=sys.stderr,
            )
        mean_approx = sum(ratios_approx) / N_LATTICES
        mean_gh = sum(ratios_gh) / N_LATTICES
        per_d_stats[d] = {
            "hits": hits,
            "hit_rate": hits / N_LATTICES,
            "mean_approx": mean_approx,
            "max_approx": max_ratio_d,
            "mean_gh": mean_gh,
            "min_gh": min(ratios_gh),
            "max_gh": max(ratios_gh),
            "nodes": nodes_d,
        }
        out.update({
            f"d{d}_lattices": N_LATTICES,
            f"d{d}_svp_hits": hits,
            f"d{d}_svp_hit_rate": round(hits / N_LATTICES, 6),
            f"d{d}_mean_b1_over_lambda1": round(mean_approx, 6),
            f"d{d}_max_b1_over_lambda1": round(max_ratio_d, 6),
            f"d{d}_mean_lambda1_over_GH": round(mean_gh, 6),
            f"d{d}_min_lambda1_over_GH": round(min(ratios_gh), 6),
            f"d{d}_max_lambda1_over_GH": round(max(ratios_gh), 6),
            f"d{d}_enum_nodes_total": nodes_d,
        })

    overall_hit_rate = total_hits / total_lattices if total_lattices else 0.0
    overall_mean_approx = (sum(all_approx_ratios) / len(all_approx_ratios)
                           if all_approx_ratios else 0.0)
    overall_mean_gh = (sum(all_ratio_gh) / len(all_ratio_gh)
                       if all_ratio_gh else 0.0)
    hit_rate_100_ok = (total_hits == total_lattices)
    ratio_lt_1p25_ok = (per_d_stats[18]["mean_approx"] < RATIO_MAX_D18)
    gh_band_ok = (GH_LOW <= overall_mean_gh <= GH_HIGH)
    all_per_d_ratio_ok = all(
        per_d_stats[d]["mean_approx"] < RATIO_MAX_D18 for d in D_VALUES
    )
    all_per_d_gh_in_band = all(
        GH_LOW <= per_d_stats[d]["mean_gh"] <= GH_HIGH for d in D_VALUES
    )

    out.update({
        "total_lattices": total_lattices,
        "total_svp_hits": total_hits,
        "overall_svp_hit_rate": round(overall_hit_rate, 6),
        "overall_mean_b1_over_lambda1": round(overall_mean_approx, 6),
        "overall_mean_lambda1_over_GH": round(overall_mean_gh, 6),
        "overall_mean_gh_band_ok": gh_band_ok,
        "gh_low": GH_LOW,
        "gh_high": GH_HIGH,
        "all_per_d_mean_approx_lt_1p25_ok": all_per_d_ratio_ok,
        "all_per_d_mean_gh_in_band": all_per_d_gh_in_band,
        "max_enum_nodes": max_nodes,
        "lambda1_le_b1_100pct_ok": out["all_lambda1_le_b1_ok"],
        "d18_mean_approx_lt_1p25_ok": ratio_lt_1p25_ok,
    })
    # Clause (b): mean ratio < 1.25 even at d=18.
    # Clause (c): overall mean lambda1/GH across all three dimensions in band.
    hypothesis_ok = (
        violations == 0 and q_ok
        and out["all_lambda1_le_b1_ok"]
        and out["all_lll_gs_certified_ok"]
        and out["all_qary_membership_ok"]
        and ratio_lt_1p25_ok
        and gh_band_ok
    )
    computation_ok = (
        violations == 0 and q_ok and total_lattices ==
        len(D_VALUES) * N_LATTICES and out["all_lambda1_le_b1_ok"]
        and out["all_lll_gs_certified_ok"] and out["all_qary_membership_ok"]
    )
    out.update({
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "computation_ok": computation_ok,
        "violations": violations,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        "| d | hit rate | mean ||b1||/lambda1 | max ratio | "
        "mean lambda1/GH | LLL cert |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---|", file=sys.stderr)
    for d in D_VALUES:
        st = per_d_stats[d]
        enabled = st["mean_approx"] < RATIO_MAX_D18
        print(
            f"| {d} | {st['hits']}/{N_LATTICES} = {st['hit_rate']:.4f} | "
            f"{st['mean_approx']:.6f} | {st['max_approx']:.6f} | "
            f"{st['mean_gh']:.6f} | {enabled} |",
            file=sys.stderr,
        )
    print(
        f"| all | {total_hits}/{total_lattices} = "
        f"{overall_hit_rate:.4f} | {overall_mean_approx:.6f} | "
        f"- | {overall_mean_gh:.6f} | - |",
        file=sys.stderr,
    )
    print(
        f"Completed T-9047 in {elapsed:.3f}s; hits={total_hits}/"
        f"{total_lattices}, mean_gh={overall_mean_gh:.6f} "
        f"(band={gh_band_ok}), d18_ratio={per_d_stats[18]['mean_approx']:.6f} "
        f"(lt1.25={ratio_lt_1p25_ok}), per_d_gh_in_band="
        f"{all_per_d_gh_in_band}, max_nodes={max_nodes}, "
        f"verdict={out['hypothesis_verdict']}, "
        f"computation_ok={computation_ok}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
