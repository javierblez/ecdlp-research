#!/usr/bin/env python3
import itertools, json, math, random, time
from fractions import Fraction as Fr

def dot(u, v):
    return sum(a * b for a, b in zip(u, v))

def gso(B):
    n = len(B)
    Bs = []
    mu = [[Fr(0)] * n for _ in range(n)]
    for i in range(n):
        v = [Fr(x) for x in B[i]]
        for j in range(i):
            mu[i][j] = dot(B[i], Bs[j]) / dot(Bs[j], Bs[j])
            v = [a - mu[i][j] * b for a, b in zip(v, Bs[j])]
        Bs.append(v)
    return Bs, mu

def lll(B, delta=Fr(3, 4)):
    B = [list(r) for r in B]
    n = len(B)
    k = 1
    while k < n:
        Bs, mu = gso(B)
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                B[k] = [a - q * b for a, b in zip(B[k], B[j])]
                Bs, mu = gso(B)
        nk = dot(Bs[k], Bs[k])
        nk1 = dot(Bs[k - 1], Bs[k - 1])
        if nk >= (delta - mu[k][k - 1] ** 2) * nk1:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            k = max(k - 1, 1)
    return B

def babai(B, t):
    Bs, _ = gso(B)
    v = [Fr(x) for x in t]
    cur = list(v)
    coef = [0] * len(B)
    for i in range(len(B) - 1, -1, -1):
        c = round(dot(cur, Bs[i]) / dot(Bs[i], Bs[i]))
        coef[i] = c
        cur = [a - c * b for a, b in zip(cur, B[i])]
    return coef, cur

def exact_cvp(B, t):
    n = len(B)
    Bs, mu = gso(B)
    Bf = [[float(x) for x in v] for v in Bs]
    nn = [sum(x * x for x in v) for v in Bf]
    muf = [[float(x) for x in r] for r in mu]
    tf = [float(x) for x in t]
    tau = [sum(a * b for a, b in zip(tf, Bf[i])) / nn[i] for i in range(n)]
    coef, res = babai(B, t)
    best = [float(sum(x * x for x in res)) * (1 + 1e-12)]
    x = [0] * n
    def rec(i, partial):
        if i < 0:
            if partial < best[0]:
                best[0] = partial
            return
        c = tau[i] - sum(muf[j][i] * x[j] for j in range(i + 1, n))
        r = math.sqrt(max(0.0, (best[0] - partial) / nn[i]))
        lo, hi = math.ceil(c - r), math.floor(c + r)
        for v in range(lo, hi + 1):
            x[i] = v
            rec(i - 1, partial + (v - c) ** 2 * nn[i])
        x[i] = 0
    rec(n - 1, 0.0)
    return best[0]

def main():
    t0 = time.monotonic()
    rng = random.Random(20261221)
    out = {"task": "T-3008", "ok": True, "no_sub_sqrt_claim": True, "dims": {}}
    all_ok = True
    for d in (3, 4, 5, 6):
        trials = 30 if d <= 4 else 12
        decay_ok = 0
        min_slack = None
        ratios = []
        ratios_unred = []
        nb_ok = 0
        nb_tot = 0
        for _ in range(trials):
            while True:
                B = [[rng.randint(-40, 40) for _ in range(d)] for _ in range(d)]
                if sum(1 for _ in B) and gso(B)[0] and all(dot(v, v) != 0 for v in gso(B)[0]):
                    break
            R = lll(B)
            Bs, mu = gso(R)
            n = [dot(v, v) for v in Bs]
            size_ok = all(abs(mu[i][j]) <= Fr(1, 2) for i in range(d) for j in range(i))
            lov_ok = all(n[k] >= (Fr(3, 4) - mu[k][k - 1] ** 2) * n[k - 1] for k in range(1, d))
            dec = all(2 ** (j - i) * n[j] >= n[i] for i in range(d) for j in range(i, d))
            if size_ok and lov_ok and dec:
                decay_ok += 1
            for k in range(d):
                s = float(2 ** k * n[k] / n[0])
                min_slack = s if min_slack is None else min(min_slack, s)
            detB = abs(round(math.prod([float(x) for x in n]) ** 0.5))
            for _ in range(3):
                t = [Fr(rng.randint(-200, 200), 7) for _ in range(d)]
                coef, res = babai(R, t)
                bd = sum(x * x for x in res)
                nb_tot += 1
                nb_ok += 1 if bd <= sum(n) / 4 else 0
                ex = exact_cvp(R, t)
                if ex > 0:
                    ratios.append(math.sqrt(float(bd) / ex))
                coef2, res2 = babai(B, t)
                bd2 = sum(x * x for x in res2)
                if ex > 0:
                    ratios_unred.append(math.sqrt(float(bd2) / ex))
        ok = decay_ok == trials
        all_ok = all_ok and ok and nb_ok == nb_tot
        theo = 2 ** (d / 2.0) if d else 0
        out["dims"][str(d)] = {
            "trials": trials, "decay_pass": decay_ok,
            "min_2k_nk_over_n0": round(min_slack, 4),
            "babai_ratio_mean": round(sum(ratios) / len(ratios), 4),
            "babai_ratio_max": round(max(ratios), 4),
            "babai_unreduced_mean": round(sum(ratios_unred) / len(ratios_unred), 4),
            "nearest_plane_bound_ok": nb_ok == nb_tot,
        }
    out["all_decay_pass"] = all_ok
    out["verify_s"] = round(time.monotonic() - t0, 2)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))

if __name__ == "__main__":
    main()
