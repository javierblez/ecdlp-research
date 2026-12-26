#!/usr/bin/env python3
"""T-9690: Teske x-mod-s partition saturation, s in {64,128,256}, N=1000/curve.

Own pure-stdlib canonical-negation Teske walk: curves y^2=x^3+x+b over F_p
(prime order verified by brute-force count), smallest-x canonical generator,
offsets M_j=[j+1]P+[2^j]Q, partition x mod s, canonical negation state,
double-on-fruitless-cycle escape. Instances seed-paired across s (same k).
c = steps/sqrt(pi*r/4). Every recovered k verified [k]P==Q.
Prints one JSON line; final line {"ok": true} on success.
"""
import json, math, random, statistics

CURVES = [(4001, 27, 4019), (8009, 77, 7919), (12007, 28, 12043), (16001, 26, 15859)]
S_LIST = [64, 128, 256]
N = 1000
SEED = 9690

def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1 if i == 2 else 2
    return True

def add(Pt, Qt, p):
    if Pt is None: return Qt
    if Qt is None: return Pt
    x1, y1 = Pt; x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + 1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def mul(n, Pt, p):
    n %= 10**18  # caller reduces mod r where relevant; n>=0 here
    R = None; A = Pt
    while n:
        if n & 1: R = add(R, A, p)
        A = add(A, A, p); n >>= 1
    return R

def canon(Pt, p):
    """Return (canonical point, sign) with y = min(y, p-y)."""
    if Pt is None: return None, 1
    x, y = Pt
    if y > p - y: return (x, p - y), -1
    return Pt, 1

def curve_setup(p, b, r):
    # brute-force order count
    cnt = 1  # infinity
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    assert cnt == r and is_prime(r), (p, b, cnt, r)
    # smallest-x canonical generator, nonzero y
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        for y in range(1, p // 2 + 1):
            if y * y % p == rhs:
                P = (x, y)
                assert mul(r, P, p) is None
                return P
    raise AssertionError("no generator")

def offsets(P, Q, p, r, smax):
    """M_j = [j+1]P + [2^j]Q for j<smax, iteratively; O repaired u+1 then v+1."""
    offs = []
    A = None          # [j+1]P built incrementally
    B = Q             # [2^j]Q, j=0 -> Q
    for j in range(smax):
        A = add(A, P, p)
        u, v = j + 1, pow(2, j, r)
        M = add(A, B, p)
        if M is None:
            u += 1; M = add(add(A, P, p), B, p)
            if M is None:
                v += 1; M = add(add(A, P, p), add(B, Q, p), p)
        assert M is not None
        offs.append((M, u % r, v % r))
        B = add(B, B, p)
    return offs

def solve(P, Q, p, r, s, offs):
    """Negation-quotiented Teske walk starting at canonical Q (a=0,b=1).
    Returns (steps, escapes, k) or None on cap. Fruitless cycle -> escape by
    doubling the current canonical point, repeated (each doubling counted)
    until the escaped state is new or yields a usable relation."""
    def try_k(C, a, b, seen):
        if C[0] in seen:
            a1, b1 = seen[C[0]]
            if (b - b1) % r:
                k = (-(a - a1) * pow((b - b1) % r, -1, r)) % r
                if mul(k, P, p) == Q:
                    return k
        return None
    C, sgn = canon(Q, p)
    a, b = 0, sgn % r
    seen = {C[0]: (a, b)}
    steps = escapes = 0
    cap = 200 * r
    while steps <= cap:
        M, u, v = offs[C[0] % s]
        raw = add(C, M, p)
        steps += 1
        if raw is None:
            aa, bb = (a + u) % r, (b + v) % r
            if bb:
                k = (-aa * pow(bb, -1, r)) % r
                if mul(k, P, p) == Q: return steps, escapes, k
            C2, a2, b2 = C, a, b  # escape from previous state below
        else:
            C2, sgn = canon(raw, p)
            a2, b2 = (sgn * (a + u)) % r, (sgn * (b + v)) % r
            k = try_k(C2, a2, b2, seen)
            if k is not None: return steps, escapes, k
            if C2[0] not in seen:
                seen[C2[0]] = (a2, b2)
                C, a, b = C2, a2, b2
                continue
        # fruitless cycle (or O landing): double-on-cycle escape, repeated
        for _ in range(200):
            escapes += 1
            raw = add(C2, C2, p)
            if raw is None: return None
            C2, sgn = canon(raw, p)
            a2, b2 = (sgn * 2 * a2) % r, (sgn * 2 * b2) % r
            k = try_k(C2, a2, b2, seen)
            if k is not None: return steps, escapes, k
            if C2[0] not in seen:
                seen[C2[0]] = (a2, b2)
                break
        else:
            return None
        C, a, b = C2, a2, b2
    return None

def stats(vals):
    m = statistics.fmean(vals)
    se = statistics.stdev(vals) / math.sqrt(len(vals)) if len(vals) > 1 else 0.0
    return {"mean": round(m, 4), "se": round(se, 4),
            "ci95": [round(m - 1.96 * se, 4), round(m + 1.96 * se, 4)]}

def main():
    per_s = {s: {"c": [], "steps": [], "escapes": []} for s in S_LIST}
    paired = {}   # (curve_idx, instance) -> {s: c}
    per_curve = []
    failures = 0; total = 0
    for ci, (p, b, r) in enumerate(CURVES):
        P = curve_setup(p, b, r)
        rng = random.Random(SEED + ci)
        ks = [rng.randrange(1, r) for _ in range(N)]
        curve_rows = {"p": p, "b": b, "r": r, "generator": list(P), "s": {}}
        cvals = {s: [] for s in S_LIST}; stvals = {s: [] for s in S_LIST}; escvals = {s: [] for s in S_LIST}
        norm = math.sqrt(math.pi * r / 4)
        for ii, k in enumerate(ks):
            Q = mul(k, P, p)
            offs = offsets(P, Q, p, r, max(S_LIST))
            paired[(ci, ii)] = {}
            for s in S_LIST:
                total += 1
                res = solve(P, Q, p, r, s, offs)
                if res is None or res[2] != k:
                    failures += 1; continue
                steps, escapes, kk = res
                assert mul(kk, P, p) == Q
                c = steps / norm
                per_s[s]["c"].append(c); per_s[s]["steps"].append(steps); per_s[s]["escapes"].append(escapes)
                cvals[s].append(c); stvals[s].append(steps); escvals[s].append(escapes)
                paired[(ci, ii)][s] = c
        for s in S_LIST:
            curve_rows["s"][str(s)] = {"c": stats(cvals[s]), "mean_steps": round(statistics.fmean(stvals[s]), 2),
                                       "mean_escapes": round(statistics.fmean(escvals[s]), 3)}
        per_curve.append(curve_rows)
    pooled = {str(s): {"c": stats(per_s[s]["c"]), "steps": stats(per_s[s]["steps"]),
                       "escapes": stats(per_s[s]["escapes"]), "n": len(per_s[s]["c"])} for s in S_LIST}
    diffs = {}
    for s1, s2 in [(64,128),(128,256),(64,256)]:
        d = [v[s2] - v[s1] for v in paired.values() if s1 in v and s2 in v]
        st = stats(d)
        st["z"] = round(st["mean"] / st["se"], 2) if st["se"] else None
        st["n_pairs"] = len(d)
        diffs[f"{s2}-{s1}"] = st
    cmeans = [pooled[str(s)]["c"]["mean"] for s in S_LIST]
    out = {"task": "T-9690", "seed": SEED, "N_per_curve": N, "curves": per_curve,
           "pooled": pooled, "paired_diffs_c": diffs,
           "c_monotone_decreasing": all(x > y for x, y in zip(cmeans, cmeans[1:])),
           "crit1_delta_256_128_ci_includes_0": diffs["256-128"]["ci95"][0] <= 0 <= diffs["256-128"]["ci95"][1],
           "crit2_delta_256_64_ci_includes_0_or_positive": diffs["256-64"]["ci95"][0] <= 0 or diffs["256-64"]["mean"] > 0,
           "total_solves": total, "failures": failures}
    print(json.dumps(out))
    print(json.dumps({"ok": failures == 0 and total == len(CURVES) * N * len(S_LIST)}))

if __name__ == "__main__":
    main()
