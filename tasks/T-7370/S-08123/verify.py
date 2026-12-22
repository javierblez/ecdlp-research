#!/usr/bin/env python3
"""T-7370 pure-stdlib verifier: 2-LP S_4 signed incidence algebra over ZMod p.

Checks explicit finite typed 3-uniform hypergraphs over F_101 and F_1009:
column cancellation M*c=0, support degree>=2, 2|VF|<=|S|, |VL|<=|S|,
3|S|>=2|V|, rank/nullity, and recovery n=-(sum c_t u_t)/(sum c_t v_t)
for nonzero denominators (plus a zero-denominator consistency case).
Prints one final-line JSON object with ok=true.
"""
import json, random

MODS = (101, 1009)
# (name, |VF|, |VL|, edges (f,l1,l2,sf,sl1,sl2), dependency c)
W = [
 ("parallel_min2", 1, 2, [(0,0,1,1,1,1),(0,0,1,1,1,1)], [1,-1]),
 ("parallel_mixed2", 1, 2, [(0,0,1,1,1,-1),(0,0,1,-1,-1,1)], [1,1]),
 ("simple_cycle4", 1, 4, [(0,0,1,1,1,1),(0,1,2,1,1,1),(0,2,3,1,1,1),(0,3,0,1,1,1)], [1,-1,1,-1]),
 ("cycle4_plus_unused", 2, 4, [(0,0,1,1,1,1),(0,1,2,1,1,1),(0,2,3,1,1,1),(0,3,0,1,1,1),(1,0,2,-1,1,-1)], [1,-1,1,-1,0]),
]

def rank_mod(A, p):
    A = [[x % p for x in row] for row in A]; nr, nc, r = len(A), len(A[0]), 0
    for j in range(nc):
        piv = next((i for i in range(r, nr) if A[i][j]), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        iv = pow(A[r][j], p - 2, p); A[r] = [(x * iv) % p for x in A[r]]
        for i in range(nr):
            if i != r and A[i][j]:
                f = A[i][j]; A[i] = [(A[i][k] - f * A[r][k]) % p for k in range(nc)]
        r += 1
    return r

def check(idx, w, p):
    name, VF, VL, E, c0 = w
    n = len(E); c = [x % p for x in c0]
    M = [[0] * n for _ in range(VF + VL)]
    for t, (f, a, b, sf, sa, sb) in enumerate(E):
        assert a != b and 0 <= f < VF and 0 <= a < VL and 0 <= b < VL
        M[f][t] = (M[f][t] + sf) % p
        M[VF + a][t] = (M[VF + a][t] + sa) % p
        M[VF + b][t] = (M[VF + b][t] + sb) % p
    assert all(sum(row[j] * c[j] for j in range(n)) % p == 0 for row in M)
    T = [t for t in range(n) if c[t]]
    assert T
    uf = sorted({E[t][0] for t in T}); ul = sorted({E[t][1] for t in T} | {E[t][2] for t in T})
    df = {i: sum(1 for t in T if E[t][0] == i) for i in uf}
    dl = {j: sum(1 for t in T if E[t][1] == j or E[t][2] == j) for j in ul}
    assert all(v >= 2 for v in df.values()) and all(v >= 2 for v in dl.values())
    assert 2 * len(uf) <= len(T) <= n and len(ul) <= len(T) <= n
    assert 2 * (len(uf) + len(ul)) <= 3 * len(T) <= 3 * n
    assert 2 * len(uf) <= n and len(ul) <= n
    assert sum(df.values()) == len(T) and sum(dl.values()) == 2 * len(T)
    rk = rank_mod(M, p); nullity = n - rk
    assert rk <= n - 1 and nullity >= 1
    rng = random.Random(100000 * p + idx); nz = zr = 0
    for _ in range(20):
        F = [rng.randrange(p) for _ in range(VF)]; L = [rng.randrange(p) for _ in range(VL)]
        secret = rng.randrange(p); v = [rng.randrange(p) for _ in range(n)]
        R = [(sf * F[f] + sa * L[a] + sb * L[b]) % p for (f, a, b, sf, sa, sb) in E]
        u = [(R[t] - v[t] * secret) % p for t in range(n)]
        assert all((u[t] + v[t] * secret - R[t]) % p == 0 for t in range(n))
        D = sum(c[t] * v[t] for t in range(n)) % p
        U = sum(c[t] * u[t] for t in range(n)) % p
        if D == 0:
            assert U == 0; zr += 1; continue
        assert (D * secret) % p == (-U) % p
        assert (-U) * pow(D, p - 2, p) % p == secret % p
        nz += 1
    assert nz >= 10
    # explicit zero-denominator case v=0: D=0 and U=0 by column cancellation
    F = [3] * VF; L = [5] * VL; v0 = [0] * n
    R = [(sf * F[f] + sa * L[a] + sb * L[b]) % p for (f, a, b, sf, sa, sb) in E]
    assert sum(c[t] * v0[t] for t in range(n)) % p == 0
    assert sum(c[t] * R[t] for t in range(n)) % p == 0
    return {"name": name, "mod": p, "VF": VF, "VL": VL, "S": n, "support": len(T),
            "used_F": len(uf), "used_L": len(ul), "deg_F": df, "deg_L": dl,
            "rank": rk, "nullity": nullity, "nonzero_recoveries": nz,
            "zero_denom_consistent": zr, "ok": True}

def main():
    rows = [check(i, w, p) for i, w in enumerate(W) for p in MODS]
    out = {"ok": all(r["ok"] for r in rows), "task": "T-7370", "fields": list(MODS),
           "witness_count": len(W), "checks": len(rows),
           "nonzero_recoveries_total": sum(r["nonzero_recoveries"] for r in rows),
           "zero_denom_consistent_total": sum(r["zero_denom_consistent"] for r in rows),
           "rows": rows}
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))

if __name__ == "__main__":
    main()
