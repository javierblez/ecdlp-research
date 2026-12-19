#!/usr/bin/env python3
"""T-1872 verifier: re-enumerate N_k; recompute pooled rates and CIs from shipped rows."""
import json, math, os, random
HERE = os.path.dirname(os.path.abspath(__file__))
ML = 16

def matchings(n):
    p = [-1] * (2 * n)
    def rec():
        i = 0
        while i < 2 * n and p[i] != -1: i += 1
        if i == 2 * n:
            yield tuple(p); return
        for j in range(i + 1, 2 * n):
            if p[j] == -1:
                p[i] = j; p[j] = i
                yield from rec()
                p[i] = -1; p[j] = -1
    yield from rec()

def indec(p, n):
    m = 2 * n
    for ln in range(2, m, 2):
        for l in range(m - ln + 1):
            r = l + ln - 1
            if all(l <= p[i] <= r for i in range(l, r + 1)):
                return False
    return True

def enum_N():
    N = {n: sum(1 for p in matchings(n) if indec(p, n)) for n in range(1, 8)}
    rec = [0] * 9; rec[1] = 1
    for n in range(2, 9):
        rec[n] = (n - 1) * sum(rec[k] * rec[n - k] for k in range(1, n))
    assert all(N[n] == rec[n] for n in range(1, 8))
    return rec

def gammap(a, x):
    if x <= 0: return 0.0
    if x < a + 1:
        ap, s = a, 1.0 / a; t = s
        for _ in range(10000):
            ap += 1.0; t *= x / ap; s += t
            if abs(t) < abs(s) * 1e-14: break
        return s * math.exp(-x + a * math.log(x) - math.lgamma(a))
    tiny = 1e-300; b = x + 1.0 - a; c = 1.0 / tiny
    d = 1.0 / b if b else 1.0 / tiny; h = d
    for i in range(1, 10000):
        an = -i * (i - a); b += 2.0
        d = an * d + b
        if abs(d) < tiny: d = tiny
        c = b + an / c
        if abs(c) < tiny: c = tiny
        d = 1.0 / d; de = d * c; h *= de
        if abs(de - 1.0) < 1e-14: break
    return 1.0 - math.exp(-x + a * math.log(x) - math.lgamma(a)) * h

def gquant(a, target):
    lo, hi = 0.0, max(1.0, a)
    while gammap(a, hi) < target: hi *= 2.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if gammap(a, mid) < target: lo = mid
        else: hi = mid
    return 0.5 * (lo + hi)

def pois_ci(k):
    return [0.0, 0.0] if k == 0 else [gquant(k, 0.025), gquant(k + 1, 0.975)]

def analyze(J, runs, N, nboot=2000, seed=424242):
    ev = [0] * 9; el = [0] * 9; tot = 0; odd = 0; t14 = []
    for r in runs:
        tot += r["n"]; odd += r["odd"]
        for i in range(8):
            ev[i + 1] += r["e"][i]; el[i + 1] += r["q"][i]
        t14.extend(r["t14"])
    c = {}; ratio = {}
    for k in range(1, 9):
        pred = N[k] / float(2 ** (k - 1))
        c[k] = 2.0 * (J ** k) * ev[k] / el[k]
        ratio[k] = c[k] / pred
    e14 = ev[7]
    lo, hi = pois_ci(e14); sc = c[7] / e14 if e14 else 0.0
    rng = random.Random(seed + J); boots = []
    for _ in range(nboot):
        se = sl = 0
        for _j in range(len(t14)):
            a, b = t14[rng.randrange(len(t14))]
            se += a; sl += b
        boots.append(2.0 * (J ** 7) * se / sl)
    boots.sort()
    cl = [boots[int(0.025 * len(boots))], boots[int(0.975 * len(boots)) - 1]]
    return {
        "J": J, "total_steps": tot, "events_lag12": ev[6], "events_lag14": e14,
        "events_lag16": ev[8], "odd_lag_events": odd, "elig_lag14": el[7],
        "c5_ratio": round(ratio[5], 4), "c6_ratio": round(ratio[6], 4),
        "c7": round(c[7], 2), "c7_ratio": round(ratio[7], 4),
        "c7_poisson_ci": [round(lo * sc, 1), round(hi * sc, 1)],
        "c7_cluster_ci": [round(cl[0], 1), round(cl[1], 1)],
        "c8": round(c[8], 1), "c8_ratio": round(ratio[8], 4),
        "excludes_322": bool(lo * sc > 322.0 or hi * sc < 322.0),
        "excludes_597": bool(lo * sc > 597.375 or hi * sc < 597.375),
    }

def main():
    N = enum_N()
    data = json.load(open(os.path.join(HERE, "summary_rows.json"), encoding="utf-8"))
    runs = {}
    for r in data["runs"]:
        runs.setdefault(r["J"], []).append(r)
    out = {"N_formula": [N[k] for k in range(1, 8)], "N7_is_38232": N[7] == 38232,
           "N8_recurrence": N[8], "c7_pred": N[7] / 64.0,
           "J32": analyze(32, runs[32], N), "J64": analyze(64, runs[64], N)}
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))

if __name__ == "__main__":
    main()
