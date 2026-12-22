#!/usr/bin/env python3
# T-7371 pure-stdlib 2-LP S_4 incidence census; deterministic; final stdout line is JSON.
import json, math, random, sys, time
SEED_CURVES = 7371
BITS = [12, 13, 14, 15, 16, 17, 18, 18]
OPS = {"add": 0, "dbl": 0}

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n == q: return True
        if n % q == 0: return False
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def eneg(P, p): return None if P is None else (P[0], (-P[1]) % p)

def eadd(P, Q, a, p):
    OPS["add"] += 1
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3*x1*x1 + a) * pow((2*y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1 - x3) - y1) % p)

def edbl(P, a, p):
    OPS["dbl"] += 1
    if P is None: return None
    x, y = P
    lam = (3*x*x + a) * pow((2*y) % p, -1, p) % p
    x3 = (lam*lam - 2*x) % p
    return (x3, (lam*(x - x3) - y) % p)

def emul(k, P, a, p):
    R = None; Q = P
    while k:
        if k & 1: R = eadd(R, Q, a, p)
        Q = edbl(Q, a, p); k >>= 1
    return R

def oncurve(P, a, b, p):
    if P is None: return True
    x, y = P
    return (y*y - (x*x % p * x + a*x + b)) % p == 0

def ptx(x, a, b, p):
    rhs = (x*x % p * x + a*x + b) % p
    if rhs == 0 or pow(rhs, (p - 1)//2, p) != 1: return None
    y = pow(rhs, (p + 1)//4, p)  # p == 3 mod 4 for all generated curves
    return (x, y) if y*y % p == rhs and y != 0 else None

def bsgs_ord(P, a, p):
    s = math.isqrt(p); L = max(1, p + 1 - 2*s - 2); U = p + 1 + 2*s + 2
    W = U - L; S = math.isqrt(W) + 1; baby = {}; cur = None
    for j in range(S):
        if cur not in baby: baby[cur] = j
        cur = eadd(cur, P, a, p)
    step = cur; A = emul(L, P, a, p)
    for i in range(W//S + 2):
        j = baby.get(eneg(A, p))
        if j is not None:
            m = L + i*S + j
            if L <= m <= U and is_prime(m) and emul(m, P, a, p) is None: return m
        A = eadd(A, step, a, p)
    return None

def gen_curves():
    rng = random.Random(SEED_CURVES); out = []
    for tb in BITS:
        while True:
            p = rng.randrange(1 << (tb - 1), 1 << tb) | 1
            if p % 4 != 3 or not is_prime(p): continue
            a = rng.randrange(p); b = rng.randrange(p)
            if (4*a*a*a + 27*b*b) % p == 0: continue
            P = None
            for _ in range(500):
                P = ptx(rng.randrange(p), a, b, p)
                if P is not None: break
            if P is None: continue
            r = bsgs_ord(P, a, p)
            if r is None or r == p or r.bit_length() != tb: continue
            assert abs(r - (p + 1))**2 <= 4*p
            assert oncurve(P, a, b, p) and emul(r, P, a, p) is None
            out.append({"bits": tb, "p": p, "a": a, "b": b, "r": r, "P": P}); break
    return out

def sample_reps(p, a, b, rng, need, used):
    reps = []
    while len(reps) < need:
        x = rng.randrange(p)
        if x in used: continue
        P = ptx(x, a, b, p)
        if P is None: continue
        used.add(x); reps.append((x, min(P[1], p - P[1])))
    return reps

def ptable(L, a, p):
    tab = {}; K = len(L)
    for j in range(K):
        for k in range(j + 1, K):
            P1 = eadd(L[j], L[k], a, p); P2 = eadd(L[j], eneg(L[k], p), a, p)
            assert P1 is not None and P2 is not None
            x1, y1 = P1; x2, y2 = P2
            tab.setdefault(x1, []).extend(((j,k,1,1,y1), (j,k,-1,-1,(-y1)%p)))
            tab.setdefault(x2, []).extend(((j,k,1,-1,y2), (j,k,-1,1,(-y2)%p)))
    return tab

def dsize(o, seen=None):
    if seen is None: seen = set()
    if id(o) in seen: return 0
    seen.add(id(o)); z = sys.getsizeof(o)
    if isinstance(o, dict):
        for k, v in o.items(): z += dsize(k, seen) + dsize(v, seen)
    elif isinstance(o, (list, tuple, set)):
        for v in o: z += dsize(v, seen)
    return z

def drow(verts, n, r):
    row = [0]*n
    for c, s in verts: row[c] = (row[c] + s) % r
    return row

def rprofile(rows, n, r):
    basis = {}; ranks = []; first = None
    for idx, row in enumerate(rows, 1):
        v = row[:]
        for pc in sorted(basis):
            f = v[pc]
            if f:
                br = basis[pc]
                for c in range(pc, n): v[c] = (v[c] - f*br[c]) % r
        pc = next((c for c in range(n) if v[c]), None)
        if pc is None:
            if first is None: first = idx
        else:
            iv = pow(v[pc], -1, r)
            for c in range(pc, n): v[c] = v[c]*iv % r
            basis[pc] = v
        ranks.append(len(basis))
    return ranks, first

def rref(rows, n, r):
    M = len(rows); mat = [[rows[t][c] for t in range(M)] for c in range(n)]
    piv = []; row = 0
    for col in range(M):
        sel = next((i for i in range(row, n) if mat[i][col]), None)
        if sel is None: continue
        mat[row], mat[sel] = mat[sel], mat[row]
        iv = pow(mat[row][col], -1, r); pr = mat[row]
        for j in range(col, M): pr[j] = pr[j]*iv % r
        for i in range(n):
            if i != row and mat[i][col]:
                f = mat[i][col]; ri = mat[i]
                for j in range(col, M): ri[j] = (ri[j] - f*pr[j]) % r
        piv.append(col); row += 1
        if row == n: break
    return mat, piv

def lnull(rows, n, r, cap=None):
    M = len(rows); mat, piv = rref(rows, n, r); ps = set(piv)
    free = [c for c in range(M) if c not in ps]
    if cap is not None: free = free[:cap]
    vecs = []
    for fc in free:
        c = [0]*M; c[fc] = 1
        for i, pc in enumerate(piv): c[pc] = (-mat[i][fc]) % r
        vecs.append(c)
    return vecs, len(piv), len(free)

def depcheck(c, rows, n, r, B, K):
    M = len(rows)
    for col in range(n): assert sum(c[t]*rows[t][col] for t in range(M)) % r == 0
    S = [t for t in range(M) if c[t]]; vf = set(); vl = set(); dF = {}; dL = {}
    for t in S:
        for col, val in enumerate(rows[t]):
            if not val: continue
            if col < B: vf.add(col); dF[col] = dF.get(col, 0) + 1
            else: vl.add(col - B); dL[col] = dL.get(col, 0) + 1
    ok = all(d >= 2 for d in list(dF.values()) + list(dL.values()))
    ok = ok and 2*len(vf) <= len(S) and len(vl) <= len(S) and 3*len(S) >= 2*(len(vf) + len(vl))
    return {"support": len(S), "V_F": len(vf), "V_L": len(vl), "min_deg_F": min(dF.values()),
            "min_deg_L": min(dL.values()), "bounds_ok": ok, "incidence_sum_ok": True}

def collect(F, L, tab, P, Q, a, p, r, n, Mmax, seed):
    B = len(F); rng = random.Random(seed); rels = []; probes = 0; failed = 0
    cap = max(50000, 2000*Mmax)
    while len(rels) < Mmax and probes < cap:
        probes += 1
        u = rng.randrange(0, r); v = rng.randrange(1, r)
        R = eadd(emul(u, P, a, p), emul(v, Q, a, p), a, p)
        if R is None: continue
        found = None
        for i, Fi in enumerate(F):
            for sF in (1, -1):
                T = eadd(R, eneg(Fi, p), a, p) if sF == 1 else eadd(R, Fi, a, p)
                if T is None: continue
                cand = tab.get(T[0])
                if cand:
                    for j, k, sj, sk, yv in cand:
                        if T[1] == yv:
                            found = ([(i, sF), (B + j, sj), (B + k, sk)], u, v, R); break
                if found: break
            if found: break
        if found:
            verts, u, v, R = found; lhs = None
            for col, sgn in verts:
                pt = F[col] if col < B else L[col - B]
                lhs = eadd(lhs, pt, a, p) if sgn == 1 else eadd(lhs, eneg(pt, p), a, p)
            R2 = eadd(emul(u, P, a, p), emul(v, Q, a, p), a, p)
            if not (lhs == R and R2 == R): failed += 1
            rels.append({"verts": verts, "u": u, "v": v, "row": drow(verts, n, r)})
    return rels, probes, failed

def rrows(B, K, M, r, seed):
    rng = random.Random(seed); n = B + K; rows = []
    for _ in range(M):
        row = [0]*n; i = rng.randrange(B)
        j = rng.randrange(K); k = rng.randrange(K - 1)
        if k >= j: k += 1
        sf = 1 if rng.getrandbits(1) else -1
        sj = 1 if rng.getrandbits(1) else -1
        sk = 1 if rng.getrandbits(1) else -1
        row[i] = (row[i] + sf) % r; row[B + j] = (row[B + j] + sj) % r; row[B + k] = (row[B + k] + sk) % r
        rows.append(row)
    return rows

def slope(xs, ys):
    lx = [math.log(x) for x in xs]; ly = [math.log(y) for y in ys]
    mx = sum(lx)/len(lx); my = sum(ly)/len(ly)
    return sum((x - mx)*(y - my) for x, y in zip(lx, ly)) / sum((x - mx)**2 for x in lx)

def cbrt(n):
    k = int(round(n ** (1.0/3.0)))
    while (k + 1)**3 <= n: k += 1
    while k**3 > n: k -= 1
    return max(2, k)

def main():
    t0 = time.time(); curves = gen_curves(); cert_ops = OPS["add"] + OPS["dbl"]
    allres = []; cells_all = []
    for ci, c in enumerate(curves):
        p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
        n = random.Random(73710 + ci).randrange(1, r)
        Q = emul(n, P, a, p)
        assert Q == emul(n, P, a, p) and oncurve(Q, a, b, p)
        K = cbrt(r); scheds = [("balanced", K), ("smallB", 4)]; ccs = []
        for si, (sname, B) in enumerate(scheds):
            ncols = B + K; M_list = sorted(set([K, B + K, 2*(B + K)])); Mmax = M_list[-1]
            used = set(); smp = random.Random(737100 + ci*17 + si*3)
            F = sample_reps(p, a, b, smp, B, used); L = sample_reps(p, a, b, smp, K, used)
            OPS["add"] = OPS["dbl"] = 0; tab = ptable(L, a, p)
            tmem = dsize(tab); pops = OPS["add"] + OPS["dbl"]; assert pops == K*(K - 1)
            rels, probes, failed = collect(F, L, tab, P, Q, a, p, r, ncols, Mmax, 7371000 + ci*101 + si)
            cops = OPS["add"] + OPS["dbl"]; probes_ops = cops - pops
            rows = [x["row"] for x in rels]; us = [x["u"] for x in rels]; vs = [x["v"] for x in rels]
            ranks, first = rprofile(rows, ncols, r); assert len(rows) == Mmax
            table_pts = [{"M": M, "rank": ranks[M - 1], "right_nullity": ncols - ranks[M - 1], "left_nullity": M - ranks[M - 1]} for M in M_list]
            dep = None
            if first is not None:
                vecs, rk, fn = lnull(rows[:first], ncols, r, 1)
                assert vecs and rk == ranks[first - 1]
                dep = depcheck(vecs[0], rows[:first], ncols, r, B, K); assert dep["bounds_ok"]
            vecs_all, rk, fn = lnull(rows, ncols, r); assert rk == ranks[-1] and len(vecs_all) == Mmax - rk
            rec = None; tried = 0
            for cv in vecs_all:
                tried += 1
                U = sum(cv[t]*us[t] for t in range(Mmax)) % r
                V = sum(cv[t]*vs[t] for t in range(Mmax)) % r
                if V:
                    nr = (-U * pow(V, -1, r)) % r
                    okr = nr == n and emul(nr, P, a, p) == Q
                    rec = {"n_rec": nr, "n_ground": n, "match_ground": nr == n, "scalar_verify_nP_Q": emul(nr, P, a, p) == Q,
                           "V_nonzero": True, "U": U, "V": V, "vector_tried": tried}
                    assert okr; break
            rnd = rrows(B, K, Mmax, r, 818181 + ci*37 + si*11)
            rr, rf = rprofile(rnd, ncols, r)
            rtable = [{"M": M, "rank": rr[M - 1], "right_nullity": ncols - rr[M - 1], "left_nullity": M - rr[M - 1]} for M in M_list]
            cell = {"schedule": sname, "B": B, "K": K, "K2": K*K, "Mmax": Mmax, "M_list": M_list,
                    "probes": probes, "relations": len(rels), "failed_relations": failed,
                    "pair_table_keys": len(tab), "pair_table_entries": sum(len(v) for v in tab.values()),
                    "pair_table_bytes": tmem, "pair_table_ops": pops, "probe_ops": probes_ops, "cell_total_ops": cops,
                    "table": table_pts, "first_dep_M": first, "first_dep_check": dep, "recovery": rec,
                    "random_table": rtable, "random_first_dep_M": rf}
            ccs.append(cell); cells_all.append({"curve": ci, "r": r, **cell})
        allres.append({"index": ci, "bits": c["bits"], "p": p, "a": a, "b": b, "r": r,
                       "P": [P[0], P[1]], "Q": [Q[0], Q[1]], "n_ground": n, "cells": ccs})
    bal = [x for x in cells_all if x["schedule"] == "balanced"]
    sl = {k: slope([x["r"] for x in bal], [x[k] for x in bal]) for k in ["K2", "pair_table_ops", "cell_total_ops", "probes"]}
    sl["first_dep_M"] = slope([x["r"] for x in bal], [max(1, x["first_dep_M"] or 1) for x in bal])
    sl["labels"] = "finite-size experimental/heuristic log-log slopes across 8 curves; no asymptotic or o(sqrt(r)) claim"
    cur_ok = all(oncurve(c["P"], c["a"], c["b"], c["p"]) and emul(c["r"], c["P"], c["a"], c["p"]) is None for c in curves)
    rel_ok = all(x["failed_relations"] == 0 and x["relations"] == x["Mmax"] for x in cells_all)
    rec_ok = all(x["recovery"] and x["recovery"]["match_ground"] and x["recovery"]["scalar_verify_nP_Q"] for x in cells_all)
    ok = cur_ok and rel_ok and rec_ok and len(curves) >= 8
    out = {"ok": ok, "task": "T-7371", "curves": len(curves), "curve_bits": [c["bits"] for c in curves],
           "curve_orders": [c["r"] for c in curves], "curve_cert_ops": cert_ops, "cells": len(cells_all),
           "all_relations_verified": rel_ok, "all_recoveries_verified": rec_ok,
           "max_failed_relations": max(x["failed_relations"] for x in cells_all),
           "balanced_recovery_count": sum(1 for x in bal if x["recovery"] and x["recovery"]["match_ground"]),
           "smallB_recovery_count": sum(1 for x in cells_all if x["schedule"] == "smallB" and x["recovery"] and x["recovery"]["match_ground"]),
           "all_degree_bounds_ok": all(x["first_dep_check"] is None or x["first_dep_check"]["bounds_ok"] for x in cells_all),
           "slopes_balanced": sl, "elapsed_s": round(time.time() - t0, 3), "no_sub_sqrt_claim": True,
           "note": "synthetic data-only 2-LP S_4 incidence census; no o(sqrt(r)) claim", "results": allres}
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))

if __name__ == "__main__":
    main()
