"""T-2119 stdlib verifier: separable root-sum over-lift law, Frobenius-orbit multiplicity, exact resultant certificates."""
import json, os, time

HERE = os.path.dirname(os.path.abspath(__file__))

def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a

def pdiv_exact(f, g):
    f = trim(f); g = trim(g); df = len(f)-1; dg = len(g)-1
    if df < dg: return [0], f
    q = [0]*(df-dg+1); r = f[:]
    for k in range(df-dg, -1, -1):
        c = r[k+dg]; q[k] = c
        if c:
            for j in range(dg+1): r[k+j] -= c*g[j]
    return trim(q), trim(r)

def build_phi(nmax):
    phis = {}
    for n in range(1, nmax+1):
        f = [0]*(n+1); f[0] = -1; f[n] = 1
        for d in range(1, n):
            if n % d == 0:
                f, r = pdiv_exact(f, phis[d]); assert r == [0]
        phis[n] = f
    return phis

def det_bareiss(mat):
    n = len(mat)
    if n == 0: return 1
    a = [row[:] for row in mat]; sign = 1; prev = 1
    for k in range(n-1):
        if a[k][k] == 0:
            sw = next((i for i in range(k+1, n) if a[i][k] != 0), None)
            if sw is None: return 0
            a[k], a[sw] = a[sw], a[k]; sign = -sign
        piv = a[k][k]
        for i in range(k+1, n):
            aik = a[i][k]; ri = a[i]; rk = a[k]
            for j in range(k+1, n):
                ri[j] = (ri[j]*piv - aik*rk[j]) // prev
            ri[k] = 0
        prev = piv
    return sign * a[n-1][n-1]

def resultant(p, q):
    p = trim(p); q = trim(q); m = len(p)-1; n = len(q)-1
    if m == 0 and n == 0: return 1
    if m == 0: return p[0]**n
    if n == 0: return q[0]**m
    pd = list(reversed(p)); qd = list(reversed(q)); mat = []
    for k in range(n):
        row = [0]*(m+n)
        for j, c in enumerate(pd): row[k+j] = c
        mat.append(row)
    for k in range(m):
        row = [0]*(m+n)
        for j, c in enumerate(qd): row[k+j] = c
        mat.append(row)
    return det_bareiss(mat)

def trim_mod(a, p):
    a = [x % p for x in a]
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a

def poly_rem_p(f, g, p):
    f = trim_mod(f, p); g = trim_mod(g, p); inv = pow(g[-1], -1, p); dg = len(g)-1
    while len(f)-1 >= dg and any(f):
        c = f[-1]*inv % p
        if c:
            s = len(f)-1-dg
            for i, x in enumerate(g): f[i+s] = (f[i+s] - c*x) % p
        f = trim_mod(f, p)
    return f

def gcd_deg_p(f, g, p):
    f = trim_mod(f, p); g = trim_mod(g, p)
    while not (len(g) == 1 and g[0] == 0):
        f, g = g, poly_rem_p(f, g, p)
    return len(f)-1 if not (len(f) == 1 and f[0] == 0) else -1

def valuation(n, p):
    n = abs(n); v = 0
    while n % p == 0: n //= p; v += 1
    return v

def ord_mod(p, A):
    x = p % A
    for k in range(1, A+1):
        if x == 1 % A: return k
        x = x * p % A
    raise Exception('not invertible')

def main():
    t0 = time.time()
    rows = json.load(open(os.path.join(HERE, 'rows2119.json'), encoding='utf-8'))
    cases = rows['exact_cases']
    phis = build_phi(max(c[0] for c in cases))
    bad = []; exact_ok = 0; rel_ok = 0
    case_out = []
    for A, p, a, b, exp_res, exp_v, exp_dg, exp_e in cases:
        phi = phis[A]
        f = [0]*(a+b+2); f[0] = 1; f[b] += 1; f[a+b] += 1; f = trim(f)
        res = str(resultant(phi, f)); v = valuation(int(res), p); dg = gcd_deg_p(phi, f, p); e = v - dg
        d = ord_mod(p, A)
        ok = (res == exp_res and v == exp_v and dg == exp_dg and e == exp_e)
        if ok: exact_ok += 1
        else: bad.append([A, p, a, b, res, v, dg, e])
        if e % d == 0: rel_ok += 1
        case_out.append({"A": A, "p": p, "pair": [a, b], "res": res, "v": v, "deg_gcd": dg, "e": e, "ord_A_p": d, "ok": ok})
    split = rows['split_special']; d2 = rows['d2_special']; d3 = rows['d3_special']
    sum_split = sum(x[2] for x in split); sum_d2 = sum(x[2] for x in d2); sum_d3 = sum(x[2] for x in d3)
    checks = {
        "exact_cases": len(cases), "exact_ok": exact_ok, "e_multiple_of_ord": rel_ok == len(cases),
        "split_cells": len(split), "split_pairs": sum_split,
        "d2_cells": len(d2), "d2_pairs": sum_d2,
        "d3_cells": len(d3), "d3_pairs": sum_d3,
        "split_minA": min(split, key=lambda x: x[1]),
        "d2_minA": min(d2, key=lambda x: x[1]),
        "d3_minA": min(d3, key=lambda x: x[1]),
        "d3_minp": min(d3, key=lambda x: x[0]),
        "h4": rows['h4'],
        "d4": rows['d4'],
    }
    h1 = exact_ok == len(cases) and rel_ok == len(cases)
    h2 = (checks['split_minA'][:2] == [79, 39] and checks['d2_minA'][:2] == [11, 60]
          and checks['d3_minA'][:2] == [79, 117] and checks['d3_minp'][:2] == [13, 183])
    h4 = rows['h4']['nonzero_m3'] == 0
    h3 = "open_for_A_le_1000; empty_on_tested_grids" if all(g[3] == 0 for g in rows['d4']['grid_counts']) else "counterexample"
    out = {"task": "T-2119", "checks": checks, "case_results": case_out, "bad": bad,
           "verdicts": {"H1": "supported" if h1 else "refuted", "H2": "supported_in_scanned_bounds" if h2 else "refuted",
                        "H3": h3, "H4": "supported" if h4 else "refuted"},
           "ok": bool(not bad and h1 and h2 and h4 and len(split) == 6 and len(d2) == 12 and len(d3) == 4),
           "runtime_s": round(time.time()-t0, 3)}
    last = {"task": "T-2119", "ok": out["ok"], "exact_cases": len(cases), "exact_ok": exact_ok,
            "e_multiple_of_ord": rel_ok == len(cases), "split_pairs": sum_split, "d2_pairs": sum_d2,
            "d3_pairs": sum_d3, "H1": out["verdicts"]["H1"], "H2": out["verdicts"]["H2"],
            "H3": h3, "H4": out["verdicts"]["H4"]}
    print(json.dumps(out, separators=(",", ":")))
    print("ECDLP_RESULT_JSON: " + json.dumps(last, separators=(",", ":")))

if __name__ == "__main__":
    main()
