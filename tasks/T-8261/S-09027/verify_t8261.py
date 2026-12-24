#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8261:
Prime-field 2-point Semaev decomposition density on E: y^2 = x^3 + 7 across
p in {10007, 20011, 40009, 80021, 160001} at B = floor(p^(1/2)) and B = floor(p^(1/3)).

Enumerates all affine points of E(F_p) exactly in O(p) via a quadratic-residue table,
draws 5000 truly uniform deterministically seeded affine targets, computes exact
distinct-sum coverage |SumSet(F(B)+F(B)) \ {O}| / #E(F_p), verifies every target hit
with an explicit witness pair (P1, P2) in F(B) x F(B) (plus independent R - P1 lookup
cross-check), and computes exact binomial z-scores (3-SD tolerance).

Emits flat, timing-free ECDLP_RESULT_JSON. No o(sqrt(r)) claim.
"""

import json
import math
import random

PRIMES = [10007, 20011, 40009, 80021, 160001]
B_COEF = 7
N_TARGETS = 5000
BASE_SEED = 20268261


def is_prime(n: int) -> bool:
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


def isqrt_exact(n: int) -> int:
    return math.isqrt(n)


def icbrt_exact(n: int) -> int:
    r = int(round(n ** (1.0 / 3.0)))
    while (r + 1) ** 3 <= n:
        r += 1
    while r ** 3 > n:
        r -= 1
    return r


def ec_add(P1, P2, p: int):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(Pt, p: int):
    return None if Pt is None else (Pt[0], (-Pt[1]) % p)


def enumerate_curve_affine(p: int):
    """Exact O(p) enumeration of all affine points on y^2 = x^3 + 7 mod p."""
    sqrt_tbl = [-1] * p
    sqrt_tbl[0] = 0
    for y in range(1, (p + 1) // 2):
        sqrt_tbl[(y * y) % p] = y
    pts = []
    for x in range(p):
        rhs = (x * x % p * x + B_COEF) % p
        y = sqrt_tbl[rhs]
        if y == -1:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, p - y))
    return pts


def run_case(p: int, affine_pts, bound: int, label: str, seed: int):
    order = len(affine_pts) + 1  # including O
    fb = [pt for pt in affine_pts if pt[0] < bound]
    fb_set = set(fb)

    # Exact distinct affine sum set with explicit witnesses (P1, P2)
    sum_witness = {}
    n_fb = len(fb)
    for i in range(n_fb):
        Pi = fb[i]
        for j in range(i, n_fb):
            Pj = fb[j]
            S = ec_add(Pi, Pj, p)
            if S is not None and S not in sum_witness:
                sum_witness[S] = (Pi, Pj)

    distinct_sums = len(sum_witness)
    exact_cov_E = distinct_sums / order
    exact_cov_aff = distinct_sums / len(affine_pts)

    rng = random.Random(seed)
    targets = [affine_pts[rng.randrange(len(affine_pts))] for _ in range(N_TARGETS)]

    hits = 0
    witness_ok = 0
    for R in targets:
        if R in sum_witness:
            hits += 1
            P1, P2 = sum_witness[R]
            if P1 in fb_set and P2 in fb_set and ec_add(P1, P2, p) == R:
                witness_ok += 1

    # Independent direct R - P1 in F(B) cross-check (all 5000 for cbrt, first 400 for sqrt)
    direct_n = N_TARGETS if label == "cbrt" else 400
    direct_agree = 0
    for R in targets[:direct_n]:
        in_set = R in sum_witness
        direct_found = False
        for P1 in fb:
            if ec_add(R, ec_neg(P1, p), p) in fb_set:
                direct_found = True
                break
        if direct_found == in_set:
            direct_agree += 1

    emp_rate = hits / N_TARGETS
    # Exact binomial SE around exact_cov_E (and exact_cov_aff)
    se_E = math.sqrt(exact_cov_E * (1.0 - exact_cov_E) / N_TARGETS)
    z_E = (emp_rate - exact_cov_E) / se_E if se_E > 0 else 0.0
    se_aff = math.sqrt(exact_cov_aff * (1.0 - exact_cov_aff) / N_TARGETS)
    z_aff = (emp_rate - exact_cov_aff) / se_aff if se_aff > 0 else 0.0

    return {
        "p": p,
        "label": label,
        "bound": bound,
        "fb_size": n_fb,
        "order": order,
        "distinct_sums": distinct_sums,
        "exact_cov_E": round(exact_cov_E, 6),
        "exact_cov_aff": round(exact_cov_aff, 6),
        "hits": hits,
        "emp_rate": round(emp_rate, 6),
        "binomial_se": round(se_E, 6),
        "z_score_E": round(z_E, 4),
        "z_score_aff": round(z_aff, 4),
        "within_3sd": abs(z_E) <= 3.0 and abs(z_aff) <= 3.0,
        "witness_all_ok": witness_ok == hits,
        "direct_check_ok": direct_agree == direct_n,
    }


def main():
    rows = {}
    for p in PRIMES:
        assert is_prime(p)
        assert (27 * B_COEF * B_COEF) % p != 0
        affine_pts = enumerate_curve_affine(p)
        b_half = isqrt_exact(p)
        b_third = icbrt_exact(p)
        rows[(p, "sqrt")] = run_case(p, affine_pts, b_half, "sqrt", BASE_SEED + p * 10 + 1)
        rows[(p, "cbrt")] = run_case(p, affine_pts, b_third, "cbrt", BASE_SEED + p * 10 + 2)

    all_sqrt_in_band = all(0.25 <= rows[(p, "sqrt")]["emp_rate"] <= 0.60 for p in PRIMES)
    all_cbrt_in_band = all(0.005 <= rows[(p, "cbrt")]["emp_rate"] <= 0.06 for p in PRIMES)
    all_within_3sd = all(rows[(p, lbl)]["within_3sd"] for p in PRIMES for lbl in ("sqrt", "cbrt"))
    all_witness_ok = all(rows[(p, lbl)]["witness_all_ok"] for p in PRIMES for lbl in ("sqrt", "cbrt"))
    all_direct_ok = all(rows[(p, lbl)]["direct_check_ok"] for p in PRIMES for lbl in ("sqrt", "cbrt"))
    max_abs_z = max(abs(rows[(p, lbl)]["z_score_E"]) for p in PRIMES for lbl in ("sqrt", "cbrt"))

    hypothesis_supported = bool(all_sqrt_in_band and all_cbrt_in_band and all_within_3sd)

    # Flat top-level timing-free JSON summary
    summary = {
        "n_targets": N_TARGETS,
        "seed": BASE_SEED,
        "all_sqrt_in_025_060": all_sqrt_in_band,
        "all_cbrt_in_0005_006": all_cbrt_in_band,
        "all_within_3sd": all_within_3sd,
        "max_abs_z_score": round(max_abs_z, 4),
        "all_witness_ok": all_witness_ok,
        "all_direct_ok": all_direct_ok,
        "hypothesis_supported": hypothesis_supported,
        "ok": bool(all_witness_ok and all_direct_ok),
    }
    for p in PRIMES:
        for lbl in ("sqrt", "cbrt"):
            r = rows[(p, lbl)]
            prefix = f"p{p}_{lbl}"
            summary[f"{prefix}_B"] = r["bound"]
            summary[f"{prefix}_fb"] = r["fb_size"]
            summary[f"{prefix}_order"] = r["order"]
            summary[f"{prefix}_sums"] = r["distinct_sums"]
            summary[f"{prefix}_cov"] = r["exact_cov_E"]
            summary[f"{prefix}_hits"] = r["hits"]
            summary[f"{prefix}_rate"] = r["emp_rate"]
            summary[f"{prefix}_z"] = r["z_score_E"]

    print("=== T-8261 Prime-Field 2-Point Semaev Density Results (E: y^2 = x^3 + 7, N = 5000) ===")
    for p in PRIMES:
        for lbl in ("sqrt", "cbrt"):
            r = rows[(p, lbl)]
            print(
                f"  p={p:>6d} {lbl:4s} B={r['bound']:>3d}: |F|={r['fb_size']:>3d}, #E={r['order']:>6d}, "
                f"|Sum|={r['distinct_sums']:>5d}, cov={r['exact_cov_E']:.4f}, "
                f"hits={r['hits']:>4d}/5000 ({r['emp_rate']:.4f}), z={r['z_score_E']:+.2f}, 3sd={r['within_3sd']}"
            )
    print(
        f"Summary: sqrt_band={all_sqrt_in_band}, cbrt_band={all_cbrt_in_band}, "
        f"within_3sd={all_within_3sd} (max|z|={max_abs_z:.2f}), supported={hypothesis_supported}"
    )
    assert summary["ok"], "Internal verification check failed"
    print("ECDLP_RESULT_JSON: " + json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
