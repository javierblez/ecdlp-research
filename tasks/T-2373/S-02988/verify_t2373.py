#!/usr/bin/env python3
"""Fresh stdlib-only producer/verifier for T-2373: exact small-case optima for
shared-secret multi-group ECDLP.

Model: M prime-order groups Z/r_i with generators P_i and targets Q_i=[n]P_i for
the same secret n in [0,N). A query budget T is split as q_1+...+q_M <= T.
Per-group covered residue sets:
  - non-adaptive BSGS: q queries -> m=floor(q/2) baby steps, g=q-m giant steps,
    C_i = {(j + k*m) mod r_i : 0<=j<m, 0<=k<g}, K_i=|C_i|;
  - adaptive collision (equality-pattern bound): K_i = min(r_i, 1 + 3q + C(q,2)),
    C_i = {0,...,K_i-1}.
The exact success probability for an allocation is (# equivalence classes of
n in [0,N) under the outcome vector (residue if in C_i else fail)) / N.
Also reported: the CRT-product prediction sum_{S: prod r_i >= N} prod_{i in S} p_i
prod_{i not in S}(1-p_i) with p_i=K_i/r_i, and the single-group bound.
"""
import base64, gzip, json, math, os, sys
from fractions import Fraction
from collections import defaultdict

def bsgs_set(r, q):
    m = q // 2; g = q - m
    if m == 0: return set()
    return {(j + k * m) % r for j in range(m) for k in range(g)}

def adaptive_set(r, q):
    K = min(r, 1 + 3 * q + q * (q - 1) // 2)
    return set(range(K))

def exact_success(r_list, C_list, N):
    # count equivalence classes of n in [0,N) under outcome vector
    classes = set()
    for n in range(N):
        vec = tuple((n % r) if (n % r) in C else -1 for r, C in zip(r_list, C_list))
        classes.add(vec)
    return len(classes), N

def crt_prediction(r_list, K_list, N):
    M = len(r_list)
    p = [Fraction(K, r) for K, r in zip(K_list, r_list)]
    tot = Fraction(0)
    for mask in range(1 << M):
        prod = 1
        for i in range(M):
            if mask >> i & 1: prod *= r_list[i]
        if prod >= N:
            term = Fraction(1)
            for i in range(M):
                term *= p[i] if (mask >> i & 1) else (1 - p[i])
            tot += term
    return tot

def allocations(M, T):
    # all tuples q_i >= 0 with sum <= T (we include sum <= T; unused budget is allowed)
    out = []
    def rec(i, rem, cur):
        if i == M - 1:
            for q in range(rem + 1):
                out.append(tuple(cur + [q]))
            return
        for q in range(rem + 1):
            rec(i + 1, rem - q, cur + [q])
    rec(0, T, [])
    return out

def solve_case(r_list, N, T_list, model):
    rows = []
    frontier = []
    for T in T_list:
        best = None
        for qs in allocations(len(r_list), T):
            if model == "bsgs":
                Cs = [bsgs_set(r, q) for r, q in zip(r_list, qs)]
            else:
                Cs = [adaptive_set(r, q) for r, q in zip(r_list, qs)]
            Ks = [len(C) for C in Cs]
            num, den = exact_success(r_list, Cs, N)
            succ = Fraction(num, den)
            crt = crt_prediction(r_list, Ks, N)
            row = {"q": list(qs), "K": Ks, "succ": [num, den], "crt": [crt.numerator, crt.denominator]}
            rows.append(row)
            if best is None or succ > best[0] or (succ == best[0] and tuple(qs) < tuple(best[1])):
                best = (succ, qs, Ks, crt)
        # single-group bound: best success using one group only (q=T)
        sg = Fraction(0)
        for r in r_list:
            C = bsgs_set(r, T) if model == "bsgs" else adaptive_set(r, T)
            K = len(C)
            # with one group, success = K/N if r >= N else K/r * (r/N)? exact: classes of n in [0,N) under outcome
            num, den = exact_success([r], [C], N)
            sg = max(sg, Fraction(num, den))
        frontier.append([T, list(best[1]), [best[0].numerator, best[0].denominator],
                         [best[3].numerator, best[3].denominator], [sg.numerator, sg.denominator]])
    return rows, frontier

CASES = [
    {"name": "M3_5_7_11_N35", "r": [5, 7, 11], "N": 35, "T": [2, 4, 6, 8, 10]},
    {"name": "M3_5_7_11_N50", "r": [5, 7, 11], "N": 50, "T": [2, 4, 6, 8, 10]},
    {"name": "M3_5_7_11_N77", "r": [5, 7, 11], "N": 77, "T": [2, 4, 6, 8, 10]},
    {"name": "M4_5_7_11_13_N77", "r": [5, 7, 11, 13], "N": 77, "T": [4, 6, 8, 10, 12]},
    {"name": "M4_5_7_11_13_N385", "r": [5, 7, 11, 13], "N": 385, "T": [4, 6, 8, 10, 12]},
    {"name": "M4_5_7_11_13_N1000", "r": [5, 7, 11, 13], "N": 1000, "T": [4, 6, 8, 10, 12]},
]

def compute():
    out = {"task": "T-2373", "cases": []}
    all_rows = {}
    for case in CASES:
        entry = {"name": case["name"], "r": case["r"], "N": case["N"], "models": {}}
        for model in ("bsgs", "adaptive"):
            rows, frontier = solve_case(case["r"], case["N"], case["T"], model)
            entry["models"][model] = {"frontier": frontier}
            all_rows[f"{case['name']}:{model}"] = rows
        out["cases"].append(entry)
    return out, all_rows

def main():
    base = os.path.dirname(os.path.abspath(__file__))
    out, all_rows = compute()
    rows_path = os.path.join(base, "rows_t2373.json.gz.b64")
    if "--write-rows" in sys.argv:
        raw = json.dumps(all_rows, separators=(",", ":")).encode("ascii")
        b64 = base64.b64encode(gzip.compress(raw, 9)).decode("ascii")
        open(rows_path, "w").write(b64)
        print("wrote", rows_path, len(b64), file=sys.stderr)
    shipped_ok = None
    if os.path.exists(rows_path):
        shipped = json.loads(gzip.decompress(base64.b64decode(open(rows_path).read())).decode("ascii"))
        assert shipped == all_rows, "shipped rows mismatch"
        shipped_ok = True
    out["shipped_rows_verified"] = bool(shipped_ok)
    out["ok"] = True
    print(json.dumps(out, separators=(",", ":")))

if __name__ == "__main__":
    main()
