"""Diagnostic (not part of the scorecard): how sensitive are the containment counts to the
bootstrap resampling seed? Re-runs the cluster bootstrap of verify.py with 16 seeds, B=1000 each."""
import json, math, os, random, sys, collections
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import verify as V

digest, curves, C, n = V.decode_blob(os.path.join(here, "rows1941.b64"))
cells = collections.defaultdict(list)
for i in range(n):
    cells[(C["bits"][i], C["J"][i], C["m"][i], C["esc"][i])].append(i)
sums = {}
for bits in V.BITS:
    ids = sorted({C["cidx"][i] for i in range(n) if C["bits"][i] == bits})
    pos = {cu: k for k, cu in enumerate(ids)}
    for J in V.JS:
        for m in V.MS:
            for esc in (0, 1):
                ss = [0] * 10
                for i in cells[(bits, J, m, esc)]:
                    ss[pos[C["cidx"][i]]] += C["adds"][i]
                sums[(bits, J, m, esc)] = ss
# point values
pt = {}
for bits in V.BITS:
    for J in V.JS:
        x = (1 << V.DB) / float(V.A * J)
        R0 = math.sqrt(1.0 + x)
        for m in V.MS:
            s0 = sums[(bits, J, m, 0)]; s1 = sums[(bits, J, m, 1)]
            meas = sum(s0) / float(sum(s1)); dmean = sum(s1) / float(15 * 10)
            f_lo = V.KLO * V.W * (1 << V.DB) / dmean; f_hi = V.KHI * V.W * (1 << V.DB) / dmean
            b_hi = R0 - (R0 - 1) * f_lo; b_lo = R0 - (R0 - 1) * f_hi
            pt[(bits, J, m)] = (meas, R0, b_lo, b_hi, 0.5 * (b_lo + b_hi))
for key in [(40, 256, 4), (36, 64, 2), (40, 1024, 16), (36, 256, 8), (36, 256, 4)]:
    print("point", key, "meas %.4f R0 %.4f band [%.4f, %.4f]" % (pt[key][0], pt[key][1], pt[key][2], pt[key][3]))
counts = collections.Counter()
flipsets = collections.Counter()
seeds = [101, 202, 303, 404, 505, 606, 707, 808, 909, 1001, 1102, 1203, 1304, 1405, 1506, 1607]
B = 1000
for seed in seeds:
    rng = random.Random(seed)
    br = {k: [] for k in pt}
    for _ in range(B):
        for bits in V.BITS:
            pick = [rng.randrange(10) for _ in range(10)]
            for J in V.JS:
                for m in V.MS:
                    a = sums[(bits, J, m, 0)]; b = sums[(bits, J, m, 1)]
                    t0 = t1 = 0
                    for i in pick:
                        t0 += a[i]; t1 += b[i]
                    br[(bits, J, m)].append(t0 / float(t1))
    c = collections.Counter()
    fl = []
    for key, (meas, R0, b_lo, b_hi, midc) in pt.items():
        if key[1] == 16:
            continue
        v = sorted(br[key]); lo = v[int(0.025 * B)]; hi = v[int(0.975 * B) - 1]
        bare = lo <= R0 <= hi
        ov = not (b_hi < lo or b_lo > hi)
        mp = lo <= midc <= hi
        st = lo <= b_lo and b_hi <= hi
        c["bare"] += bare; c["overlap"] += ov; c["midpoint"] += mp; c["strict"] += st
        if ov and not bare:
            fl.append("%d/%d/m%d" % key)
    counts[(c["overlap"], c["midpoint"], c["strict"], c["bare"])] += 1
    flipsets[(c["overlap"], tuple(sorted(fl)))] += 1
print("distribution over 16 seeds of (overlap, midpoint, strict, bare) non-J16 counts:")
for k, v in sorted(counts.items()):
    print("  ", k, "x", v)
print("overlap flip sets:")
for k, v in sorted(flipsets.items()):
    print("  n=%d x%d : %s" % (k[0], v, ", ".join(k[1])))
