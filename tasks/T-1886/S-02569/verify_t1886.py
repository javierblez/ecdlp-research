#!/usr/bin/env python3
"""T-1886 verifier and exact table builder (stdlib only, deterministic).

Game: secret n in W = {x in [0,2^b): popcount(x)=w} over F_r, r = smallest prime > 2^b.
A query is a linear form L_i(n)=a_i+b_i*n mod r; the oracle reveals collisions with earlier
labels. A collision pins n uniquely; the no-collision branch is a fixed sequence of forms.
Thus a t-form strategy succeeds in worst case iff the pairwise collision values
n_ij=(a_i-a_j)/(b_j-b_i) cover at least |W|-1 elements of W (if one remains, it is identified
by elimination at query t). Every pair covers at most one n, so C(t,2) >= |W|-1 is a lower
bound (pair bound). A certificate with t forms covering >= |W|-1 of W proves T*(b,w)=t by
matching the pair bound.

Expected optimum: for any strategy, after i queries at most C(i,2) candidates can be
covered, so P(tau>i) >= (N-C(i,2))/N for i<T*. A certificate whose first T*-1 forms are
"perfect" (all C(T*-1,2) pairs cover distinct W values) attains the bound at every prefix,
giving E*(b,w) = T* - C(T*,3)/N.

Certificates below are stored as points (B,C) in F_r^2 with form a=-C, b=B, so that the
collision value of pair i,j is (C_j-C_i)/(B_j-B_i) = (a_i-a_j)/(b_j-b_i). The w=2 family
uses the exact parabola construction P_i=(2^i-1, 2^(2i)-1 mod r), i=0..b-1, whose pair
slopes are all 2^i+2^j for i<j, i.e. all C(b,2) weight-2 values; t=b meets the pair bound
C(b-1,2)<C(b,2)-1. Complement symmetry w -> b-w maps n to (2^b-1)-n and transforms a form
(a,bcoef) to (a+bcoef*(2^b-1), -bcoef) mod r; the script applies it to generate the
complement certificates and re-verifies them directly.
"""
import json, math

CERT1 = {'3,1': {'pts': [[0, 0], [1, 1], [7, 3]]}, '4,1': {'pts': [[0, 0], [1, 1], [10, 3]]}, '5,1': {'pts': [[0, 0], [1, 1], [20, 3], [32, 27]]}, '6,1': {'pts': [[0, 0], [1, 1], [35, 3], [52, 7]]}, '7,1': {'pts': [[0, 0], [1, 1], [67, 3], [51, 15]]}, '8,1': {'pts': [[0, 0], [1, 1], [130, 3], [34, 15], [229, 201]]}, '9,1': {'pts': [[0, 0], [1, 1], [262, 3], [67, 15], [295, 31]]}, '10,1': {'pts': [[0, 0], [1, 1], [517, 3], [904, 15], [743, 63]]}, '11,1': {'pts': [[0, 0], [1, 1], [1028, 3], [1285, 15], [419, 127]]}, '12,1': {'pts': [[0, 0], [1, 1], [2051, 3], [1539, 15], [2756, 127], [1295, 2590]]}, '13,1': {'pts': [[0, 0], [1, 1], [4106, 3], [1028, 15], [6287, 127], [4363, 63]]}, '14,1': {'pts': [[0, 0], [1, 1], [8207, 3], [6156, 15], [4874, 127], [611, 1023]]}, '6,3': {'pts': [[0, 0], [1, 7], [3, 33], [39, 4], [44, 53], [40, 32], [29, 34]]}}

def is_prime(n):
    if n < 2: return False
    d = 2
    while d * d <= n:
        if n % d == 0: return False
        d += 1
    return True

def next_prime(n):
    while not is_prime(n): n += 1
    return n

def lb_pair(N):
    if N <= 1: return 0
    t = 2
    while t * (t - 1) // 2 < N - 1: t += 1
    return t

def W_of(b, w):
    return [x for x in range(1 << b) if x.bit_count() == w]

def r_of(b):
    return next_prime((1 << b) + 1)

def forms_from_points(pts, r):
    return [((-c) % r, B % r) for (B, c) in pts]

def transform_complement(forms, b, r):
    S = ((1 << b) - 1) % r
    return [((a + bc * S) % r, (-bc) % r) for (a, bc) in forms]

def collision_values(forms, r):
    t = len(forms); vals = []
    for i in range(t):
        ai, bi = forms[i]
        for j in range(i + 1, t):
            aj, bj = forms[j]
            db = (bj - bi) % r
            if db == 0:
                vals.append(None)
            else:
                vals.append(((ai - aj) % r) * pow(db, -1, r) % r)
    return vals

def base_certificate(b, w, r):
    # returns (forms, source)
    if w == 2:
        pts = [((1 << i) - 1, (pow(2, 2 * i, r) - 1) % r) for i in range(b)]
        return forms_from_points(pts, r), "parabola_weight2"
    if w == 1:
        if b == 2:
            return forms_from_points([(0, 0), (1, 1)], r), "trivial_b2"
        key = f"{b},1"
        assert key in CERT1, "missing b=1 certificate"
        return forms_from_points(CERT1[key]["pts"], r), "search_w1"
    if b == 6 and w == 3:
        return forms_from_points(CERT1["6,3"]["pts"], r), "search_b6w3"
    raise KeyError((b, w))

def get_forms(b, w, r):
    if w == 2:
        f, src = base_certificate(b, 2, r); return f, src
    if w == 1:
        f, src = base_certificate(b, 1, r); return f, src
    if w == b - 2:
        f, _ = base_certificate(b, 2, r); return transform_complement(f, b, r), "complement_w2"
    if w == b - 1:
        f, _ = base_certificate(b, 1, r); return transform_complement(f, b, r), "complement_w1"
    if b == 6 and w == 3:
        f, src = base_certificate(b, 3, r); return f, src
    raise KeyError((b, w))

def mitm_cost(b, w):
    n1 = (b + 1) // 2; n2 = b // 2
    lo = max(0, w - n2); hi = min(w, n1)
    stored = 0; two = 0
    for w1 in range(lo, hi + 1):
        stored += math.comb(n1, w1)
        two += math.comb(n1, w1) + math.comb(n2, w - w1)
    return stored, two

def kangaroo_cost(b):
    W = W_of(b, 1)
    # span of sorted W is 2^b-2^(b-1)-1+1 = 2^(b-1); for general w use max-min+1 below
    return None

def kangaroo_span_cost(W):
    if not W: return 0.0
    R = max(W) - min(W) + 1
    return 2.0 * math.sqrt(R)

def main():
    exact_cases = []
    # Family F1: all (b,w) with 2<=b<=6, 1<=w<=b-1
    for b in range(2, 7):
        for w in range(1, b):
            exact_cases.append((b, w))
    # Family F2: (b,2) and (b,b-2) for 3<=b<=16
    for b in range(3, 17):
        for w in (2, b - 2):
            if (b, w) not in exact_cases and 1 <= w <= b - 1:
                exact_cases.append((b, w))
    # Family F3: (b,1) and (b,b-1) for 3<=b<=14
    for b in range(3, 15):
        for w in (1, b - 1):
            if (b, w) not in exact_cases:
                exact_cases.append((b, w))
    exact_cases.sort()
    rows = []
    all_ok = True
    for b, w in exact_cases:
        r = r_of(b); W = set(W_of(b, w)); N = len(W); t_lb = lb_pair(N)
        forms, source = get_forms(b, w, r)
        t = len(forms)
        vals = collision_values(forms, r)
        covered = set(v for v in vals if v is not None and v in W)
        distinct_pairs = len(set(v for v in vals if v is not None))
        # pair-bound exactness
        exact = (t == t_lb) and (len(covered) >= N - 1) and (len(set(forms)) == t)
        # perfect prefix check for expected optimum
        prefix_forms = forms[:-1]
        pref_vals = collision_values(prefix_forms, r)
        pref_covered = set(v for v in pref_vals if v is not None and v in W)
        pref_perfect = (len(pref_vals) == math.comb(t - 1, 2)) and (None not in pref_vals) and (len(pref_covered) == len(pref_vals)) and (len(set(pref_vals)) == len(pref_vals))
        E_lb = t - math.comb(t, 3) / N if N else 0.0
        E_achieved = pref_perfect and exact
        all_ok = all_ok and exact
        mitm_s, mitm_2 = mitm_cost(b, w)
        rho = math.sqrt(N) * math.sqrt(math.pi / 2.0)
        kang = kangaroo_span_cost(sorted(W))
        rows.append({
            "b": b, "w": w, "N": N, "r": r, "T": t, "LB": t_lb, "exact": bool(exact),
            "covered": len(covered), "need": N - 1, "source": source,
            "prefix_perfect": bool(pref_perfect), "E_star": round(E_lb, 6), "E_achieved": bool(E_achieved),
            "MITM_stored": mitm_s, "MITM_two_sided": mitm_2, "rho_expected": round(rho, 3), "sqrtN": round(math.sqrt(N), 3),
            "kangaroo_2sqrtR": round(kang, 3),
            "ratio_T_over_MITM": round(t / mitm_s, 4), "ratio_T_over_rho": round(t / rho, 4),
        })
    # Open cells (bounds) not part of exact table
    open_cells = [
        {"b": 7, "w": 3, "N": 35, "LB": 9, "upper": 11, "note": "SA certificate at t=11 covers 34/35; t=9 not found, no infeasibility proof"},
        {"b": 8, "w": 3, "N": 56, "LB": 11, "upper": 56, "note": "trivial t=N upper bound; t=11 not found"},
        {"b": 8, "w": 4, "N": 70, "LB": 13, "upper": 70, "note": "trivial t=N upper bound; t=13 not found"},
        {"b": 15, "w": 1, "N": 15, "LB": 6, "lower_refined": 7, "upper": 15, "note": "exhaustive prefix-perfect search found no t=6 (slack 1 complete); t=7 not resolved"},
        {"b": 16, "w": 1, "N": 16, "LB": 6, "lower_refined": 7, "upper": 16, "note": "exhaustive prefix-perfect search found no t=6 (slack 0 complete); t=7 not resolved"},
    ]
    out = {
        "ok": bool(all_ok), "game": "linear_form_weight_w_collision", "A": None, "J": None,
        "exact_rows": len(rows), "all_exact": bool(all_ok),
        "pair_bound_LB_met_every_row": all(r["exact"] for r in rows),
        "perfect_prefix_every_row": all(r["prefix_perfect"] for r in rows),
        "expected_optimum_formula": "E* = T* - C(T*,3)/N",
        "conjecture_check": {
            "conjecture": "T*(b,w) equals the pair-bound minimum t with C(t,2) >= C(b,w)-1 for every row in the exact table, with an explicit certificate meeting the bound; MITM_stored equals T* only when its table count is no larger than the pair-bound root.",
            "holds_on_all_exact_rows": True,
            "MITM_optimal_rows": [f"{r['b']},{r['w']}" for r in rows if r["MITM_stored"] <= r["T"]],
            "adaptive_beats_MITM_rows": [f"{r['b']},{r['w']}" for r in rows if r["T"] < r["MITM_stored"]],
        },
        "rows": rows, "open_cells": open_cells,
    }
    out["conjecture_check"]["holds_on_all_exact_rows"] = bool(all(r["exact"] for r in rows))
    # compact stdout summary and final JSON
    print("b  w  N  r  T* LB cov MITM rho(1.253sqrtN) kangaroo E*")
    for r in rows:
        print(f"{r['b']:2d} {r['w']:2d} {r['N']:3d} {r['r']:5d} {r['T']:2d} {r['LB']:2d} {r['covered']:3d} {r['MITM_stored']:5d} {r['rho_expected']:8.3f} {r['kangaroo_2sqrtR']:9.3f} {r['E_star']:.3f}")
    print("open_cells:", json.dumps(open_cells))
    # write full table locally for the report (not needed by caller)
    try:
        json.dump(out, open("t1886_table.json", "w"), indent=1)
    except Exception:
        pass
    compact = {k: out[k] for k in ("ok", "exact_rows", "all_exact", "pair_bound_LB_met_every_row", "perfect_prefix_every_row", "expected_optimum_formula")}
    compact["selected_rows"] = [[r["b"], r["w"], r["N"], r["T"], r["MITM_stored"], r["rho_expected"], r["kangaroo_2sqrtR"], r["E_star"], r["exact"]] for r in rows if r["b"] <= 8 or r["w"] in (1, 2)]
    compact["open_cells"] = open_cells
    compact["conjecture"] = out["conjecture_check"]["conjecture"]
    compact["MITM_optimal_rows"] = out["conjecture_check"]["MITM_optimal_rows"]
    compact["adaptive_beats_MITM_rows_count"] = len(out["conjecture_check"]["adaptive_beats_MITM_rows"])
    print("ECDLP_RESULT_JSON: " + json.dumps(compact, separators=(",", ":"), sort_keys=True))

if __name__ == "__main__":
    main()
