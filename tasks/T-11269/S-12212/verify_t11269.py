#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11269.

For prime r in {2,3,5,7,11,13} enumerate every subset S of Z/rZ.  For each
subset of size s compute the nontrivial Fourier magnitudes
hat(m)=sum_{a in S} exp(2*pi*i*m*a/r), m=1..r-1, the maximum
lambda2=max_m |hat(m)|^2, and the cleared gap
gap = lambda2*(r-1) - s*(r-s).  Also compute exact integer autocorrelations
g(d)=|S intersect (S+d)| for d=1..r-1 and check whether g is constant
(cyclic difference-set property).  The script checks:

  * gap == 0 exactly matches constant |hat(m)|^2 over m!=0 and exact
    difference-set condition g(d)=lambda for all d!=0;
  * every equality case satisfies lambda=s(s-1)/(r-1) as an integer parameter
    identity and has constant nontrivial |hat|^2;
  * every non-equality subset satisfies gap > 0 strictly and has nonconstant
    nontrivial magnitudes;
  * records every equality case by (r,s,lambda), mask, and orbit information.

Final stdout line: ECDLP_RESULT_JSON: <flat timing-free scalar JSON>.
"""
import cmath
import json
import math

PRIMES = (2, 3, 5, 7, 11, 13)
TOL = 1e-8


def main():
    out = {
        "task": "T-11269",
        "primes_tested": len(PRIMES),
        "total_subsets_enumerated": 0,
        "total_trivial_equality_cases": 0,
        "total_nontrivial_equality_cases": 0,
        "non_equality_cases": 0,
        "equality_with_constant_magnitudes_ok": 0,
        "equality_with_difference_set_ok": 0,
        "non_equality_strict_gap_ok": 0,
        "non_equality_nonconstant_ok": 0,
        "violations": 0,
        "min_positive_gap": None,
        "max_equality_span": 0.0,
        "max_gap_abs_on_equality": 0.0,
        "nontrivial_tuples_count": 0,
        "equality_mask_list": "",
    }
    examples = []  # strings r;s;lambda;count;first_mask;affine_orbit_count
    mask_chunks = []
    for r in PRIMES:
        roots = [cmath.exp(2j * math.pi * k / r) for k in range(r)]
        subsets = 0
        trivial_eq = 0
        nontrivial_eq = 0
        eq_by_tuple = {}
        for mask in range(1 << r):
            subsets += 1
            S = [a for a in range(r) if (mask >> a) & 1]
            s = len(S)
            Sset = set(S)
            # Nontrivial Fourier magnitudes squared.
            norms = []
            if r > 1:
                for m in range(1, r):
                    val = sum(roots[(m * a) % r] for a in S)
                    norms.append(abs(val) ** 2)
            maxn = max(norms) if norms else 0.0
            minn = min(norms) if norms else 0.0
            span = maxn - minn
            gap = maxn * (r - 1) - s * (r - s)
            # Exact autocorrelation / difference-set check.
            gd = []
            for d in range(1, r):
                cnt = 0
                for a in S:
                    if (a + d) % r in Sset:
                        cnt += 1
                gd.append(cnt)
            diff_const = (len(gd) == 0 or all(x == gd[0] for x in gd))
            lam = gd[0] if gd else 0
            if diff_const and lam * (r - 1) != s * (s - 1):
                out["violations"] += 1
            eq_num = abs(gap) < TOL
            # Equality should coincide with exact difference-set condition
            # and with constant nontrivial magnitudes.
            if eq_num != diff_const:
                out["violations"] += 1
            if eq_num:
                if span < TOL:
                    out["equality_with_constant_magnitudes_ok"] += 1
                else:
                    out["violations"] += 1
                if diff_const:
                    out["equality_with_difference_set_ok"] += 1
                else:
                    out["violations"] += 1
                if abs(gap) > out["max_gap_abs_on_equality"]:
                    out["max_gap_abs_on_equality"] = abs(gap)
                if span > out["max_equality_span"]:
                    out["max_equality_span"] = span
                trivial = s in (0, 1, r - 1, r)
                if trivial:
                    trivial_eq += 1
                else:
                    nontrivial_eq += 1
                    eq_by_tuple[(r, s, lam)] = (
                        eq_by_tuple.get((r, s, lam), 0) + 1)
                    mask_chunks.append(f"{r}:{s}:{lam}:{mask}")
            else:
                out["non_equality_cases"] += 1
                if gap > 0:
                    out["non_equality_strict_gap_ok"] += 1
                    if out["min_positive_gap"] is None or gap < out["min_positive_gap"]:
                        out["min_positive_gap"] = gap
                else:
                    out["violations"] += 1
                if span > TOL:
                    out["non_equality_nonconstant_ok"] += 1
                else:
                    out["violations"] += 1
        out["total_subsets_enumerated"] += subsets
        out["total_trivial_equality_cases"] += trivial_eq
        out["total_nontrivial_equality_cases"] += nontrivial_eq
        out[f"p{r}_subsets"] = subsets
        out[f"p{r}_trivial_equality"] = trivial_eq
        out[f"p{r}_nontrivial_equality"] = nontrivial_eq
        out[f"p{r}_non_equality"] = subsets - trivial_eq - nontrivial_eq
        # Record tuple counts/examples.
        for (rr, ss, ll), cnt in sorted(eq_by_tuple.items()):
            first_mask = None
            for a in S:
                pass
            # find first matching mask recorded earlier
            for chunk in mask_chunks:
                parts = chunk.split(":")
                if int(parts[0]) == rr and int(parts[1]) == ss and int(parts[2]) == ll:
                    first_mask = int(parts[3])
                    break
            out[f"tuple_r{rr}_s{ss}_lambda{ll}_count"] = cnt
            examples.append(
                f"(r={rr},s={ss},lambda={ll},count={cnt},first_mask={first_mask})")
    out["nontrivial_tuples_count"] = len(examples)
    out["nontrivial_tuple_summary"] = ";".join(examples)
    out["min_positive_gap"] = round(out["min_positive_gap"], 12)
    out["max_equality_span"] = round(out["max_equality_span"], 12)
    out["max_gap_abs_on_equality"] = round(out["max_gap_abs_on_equality"], 12)
    # Compact complete mask list may be long but remains a scalar string.
    out["equality_mask_list"] = ";".join(mask_chunks)
    out["all_equality_cases_constant_and_ds"] = bool(
        out["equality_with_constant_magnitudes_ok"] ==
        out["total_trivial_equality_cases"] +
        out["total_nontrivial_equality_cases"] and
        out["equality_with_difference_set_ok"] ==
        out["total_trivial_equality_cases"] +
        out["total_nontrivial_equality_cases"])
    out["all_non_equality_strict_and_nonconstant"] = bool(
        out["non_equality_strict_gap_ok"] == out["non_equality_cases"] and
        out["non_equality_nonconstant_ok"] == out["non_equality_cases"])
    out["ok"] = bool(
        out["violations"] == 0
        and out["total_subsets_enumerated"] == sum(1 << r for r in PRIMES)
        and out["all_equality_cases_constant_and_ds"]
        and out["all_non_equality_strict_and_nonconstant"])
    print("T-11269 cyclic spectral-bound equality classification audit")
    print(f"subsets={out['total_subsets_enumerated']} "
          f"trivial_eq={out['total_trivial_equality_cases']} "
          f"nontrivial_eq={out['total_nontrivial_equality_cases']} "
          f"non_eq={out['non_equality_cases']} "
          f"min_gap={out['min_positive_gap']} "
          f"max_span_eq={out['max_equality_span']} "
          f"tuples={out['nontrivial_tuple_summary']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
