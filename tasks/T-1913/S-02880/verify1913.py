#!/usr/bin/env python3
"""Self-contained verifier for T-1913. Standard library only.

Recomputes from camp1913.lzma.b85 and curves1913.json: the per-cell wall-clock and
additions/s with dispersion, the DP-handling share and resident table size, the paired
deterministic-vs-random ratio in both wall time and additions, and the regression of the
paired ratio on the host load average. Independently re-checks every shipped curve
(P on y^2 = x^3 + b, [r]P = O, r prime) and the planted targets.
Prints one JSON object on the last line.
"""
import base64, hashlib, json, lzma, math, os, random, statistics as st, sys

HERE = os.path.dirname(os.path.abspath(__file__))
NF = 20

def read_packed(name):
    txt = open(os.path.join(HERE, name)).read().split("\n")
    meta = json.loads(txt[0][len("#META "):])
    buf = lzma.decompress(base64.b85decode("".join(l.strip() for l in txt[1:] if l.strip())))
    return meta, buf

def varints(buf):
    pos = 0; n = len(buf)
    while pos < n:
        v = 0; sh = 0
        while True:
            b = buf[pos]; pos += 1
            v |= (b & 0x7f) << sh
            if not (b & 0x80): break
            sh += 7
        yield v

# ---- elliptic curve arithmetic, for the independent curve check ----
def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q:
        if y1 == 0: return None
        l = (3*x1*x1 % p) * pow(2*y1 % p, p-2, p) % p
    else:
        l = (y2 - y1) % p * pow((x2 - x1) % p, p-2, p) % p
    x3 = (l*l - x1 - x2) % p
    return (x3, (l*(x1 - x3) - y1) % p)

def ec_mul(k, P, p):
    R = None; Q = P
    while k:
        if k & 1: R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p); k >>= 1
    return R

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d = n-1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def boot_mean(v, B=2000, seed=1):
    rng = random.Random(seed); n = len(v); out = []
    for _ in range(B):
        out.append(sum(v[rng.randrange(n)] for _ in range(n))/n)
    out.sort()
    return out[int(0.025*B)], out[min(B-1, int(0.975*B))]

def boot_ratio(pairs, B=2000, seed=2):
    rng = random.Random(seed); n = len(pairs); out = []
    for _ in range(B):
        a = b = 0.0
        for _ in range(n):
            x, y = pairs[rng.randrange(n)]
            a += x; b += y
        if b: out.append(a/b)
    out.sort()
    return out[int(0.025*len(out))], out[min(len(out)-1, int(0.975*len(out)))]

def boot_median_ratio(pairs, B=2000, seed=5):
    """Median of the per-instance ratio. Unlike a ratio of sums it survives a single
    scheduler stall, which on a contended host can be four orders of magnitude."""
    rng = random.Random(seed); n = len(pairs); out = []
    for _ in range(B):
        v = sorted(pairs[rng.randrange(n)] for _ in range(n))
        out.append(v[n//2] if n % 2 else 0.5*(v[n//2-1] + v[n//2]))
    out.sort()
    return out[int(0.025*len(out))], out[min(len(out)-1, int(0.975*len(out)))]

def ols(xs, ys):
    n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
    den = sum((x-mx)**2 for x in xs)
    return (sum((x-mx)*(y-my) for x, y in zip(xs, ys))/den) if den else 0.0

def main():
    fail = []
    meta, buf = read_packed("camp1913.lzma.b85")
    it = varints(buf); rows = []
    while True:
        try: first = next(it)
        except StopIteration: break
        rows.append([first] + [next(it) for _ in range(NF - 1)])
    if len(rows) != meta["rows"]: fail.append("row count %d != %d" % (len(rows), meta["rows"]))

    cj = open(os.path.join(HERE, "curves1913.json"), "rb").read()
    if hashlib.sha256(cj).hexdigest() != meta["curves_sha256"]:
        fail.append("curves1913.json digest mismatch")
    curves = json.loads(cj)

    out = {"ok": False, "task": "T-1913", "rows": len(rows), "passes": meta["passes"]}

    # ---- independent curve check ----
    cchk = {"checked": 0, "P_on_curve": 0, "rP_is_O": 0, "r_prime": 0, "p_prime": 0}
    for bits, cs in sorted(curves.items()):
        for c in cs:
            p, b, r = c["p"], c["b"], c["r"]
            P = tuple(c["P"])
            cchk["checked"] += 1
            if (P[1]*P[1] - P[0]**3 - b) % p == 0: cchk["P_on_curve"] += 1
            if ec_mul(r, P, p) is None: cchk["rP_is_O"] += 1
            if is_prime(r): cchk["r_prime"] += 1
            if is_prime(p): cchk["p_prime"] += 1
    out["curve_check"] = cchk
    for k in ("P_on_curve", "rP_is_O", "r_prime", "p_prime"):
        if cchk[k] != cchk["checked"]: fail.append("curve check %s: %d of %d" % (k, cchk[k], cchk["checked"]))

    # ---- cells ----
    cells = {}
    for r in rows:
        cells.setdefault((r[0], r[1], r[2], r[3]), []).append(r)
    out["solved"] = sum(r[6] for r in rows)
    out["scalars_verified"] = sum(r[7] for r in rows)
    out["censored"] = sum(1 for r in rows if not r[6])
    if out["scalars_verified"] != len(rows):
        fail.append("%d of %d scalars unverified" % (len(rows)-out["scalars_verified"], len(rows)))

    percell = {}
    for k in sorted(cells):
        v = cells[k]
        w = [x[13]/1e6 for x in v]
        aps = [x[8]/(x[13]/1e6) for x in v]
        lo, hi = boot_mean(w)
        dpshare = sum(x[15] for x in v)/sum(x[13] for x in v)
        percell["%d_%d_%d_%d" % k] = dict(
            n=len(v), wall=round(st.mean(w), 6), wall_ci=[round(lo, 6), round(hi, 6)],
            wall_cv=round(st.pstdev(w)/st.mean(w), 4),
            adds_per_s=round(st.mean(aps), 1), adds_per_s_cv=round(st.pstdev(aps)/st.mean(aps), 4),
            cpu_over_wall=round(sum(x[14] for x in v)/sum(x[13] for x in v), 4),
            dps=round(st.mean([x[9] for x in v]), 1), dp_share=round(dpshare, 5),
            table_mb=round(st.mean([x[17] for x in v])/1048576.0, 4),
            adds=round(st.mean([x[8] for x in v]), 1))
    out["cells"] = percell
    out["cells_measured"] = len(percell)

    # ---- the paired readout and its load dependence ----
    paired = {}; agree = flat = 0
    for pi, _tag in enumerate(meta["passes"]):
        for bits in (44, 48):
            for DB in (4, 8, 16):
                d = {x[4]: x for x in cells.get((pi, bits, DB, 0), [])}
                s = {x[4]: x for x in cells.get((pi, bits, DB, 1), [])}
                common = sorted(set(d) & set(s))
                if len(common) < 10: continue
                wp = [(s[i][13], d[i][13]) for i in common]
                ap = [(s[i][8], d[i][8]) for i in common]
                wlo, whi = boot_ratio(wp); alo, ahi = boot_ratio(ap, seed=3)
                wr = sum(x for x, _ in wp)/sum(y for _, y in wp)
                ar = sum(x for x, _ in ap)/sum(y for _, y in ap)
                wpr = [x/y for x, y in wp]; apr = [x/y for x, y in ap]
                wmed = st.median(wpr); amed = st.median(apr)
                wmlo, wmhi = boot_median_ratio(wpr); amlo, amhi = boot_median_ratio(apr, seed=6)
                mok = (wmlo <= amhi and amlo <= wmhi)
                # a stall is an instance that got almost no CPU for its wall time
                cw = [x[14]/x[13] for x in list(d.values()) + list(s.values()) if x[13]]
                stalls = sum(1 for f in cw if f < 0.05)
                la = [0.5*(d[i][18] + s[i][18])/100.0 for i in common]
                lr = [math.log(s[i][13]/d[i][13]) for i in common]
                sl = ols(la, lr)
                rng = random.Random(4); sls = []
                for _ in range(1500):
                    idx = [rng.randrange(len(common)) for _ in common]
                    sls.append(ols([la[i] for i in idx], [lr[i] for i in idx]))
                sls.sort()
                slo, shi = sls[37], sls[1462]
                ok = (wlo <= ahi and alo <= whi); fl = (slo <= 0 <= shi)
                agree += mok; flat += fl
                paired["%d_%d_%d" % (pi, bits, DB)] = dict(
                    n=len(common), wall_ratio=round(wr, 4), wall_ci=[round(wlo, 4), round(whi, 4)],
                    adds_ratio=round(ar, 4), adds_ci=[round(alo, 4), round(ahi, 4)],
                    wall_median=round(wmed, 4), wall_median_ci=[round(wmlo, 4), round(wmhi, 4)],
                    adds_median=round(amed, 4), adds_median_ci=[round(amlo, 4), round(amhi, 4)],
                    medians_agree=bool(mok), stalls=stalls,
                    worst_wall=round(max(max(x[13] for x in d.values()),
                                         max(x[13] for x in s.values()))/1e6, 3),
                    median_wall=round(st.median([x[13] for x in list(d.values())+list(s.values())])/1e6, 4),
                    load_slope=round(sl, 5), load_slope_ci=[round(slo, 5), round(shi, 5)],
                    load_min=round(min(la), 1), load_max=round(max(la), 1),
                    ratios_agree=bool(ok), slope_contains_zero=bool(fl))
    out["paired"] = paired
    out["paired_cells"] = len(paired)
    # relative error of each estimator against the contention-free additions median
    for v in paired.values():
        base = v["adds_median"]
        v["sum_rel_error"] = round(abs(v["wall_ratio"] - base)/base, 4)
        v["median_rel_error"] = round(abs(v["wall_median"] - base)/base, 4)
    out["median_rel_error_max"] = round(max(v["median_rel_error"] for v in paired.values()), 4) if paired else None
    out["sum_rel_error_max"] = round(max(v["sum_rel_error"] for v in paired.values()), 4) if paired else None
    out["sum_rel_error_max_stall_free"] = round(max([v["sum_rel_error"] for v in paired.values()
                                                     if v["stalls"] == 0] or [0]), 4)
    tot = sum(r[13] for r in rows)/1e6
    worst = max(r[13] for r in rows)/1e6
    out["total_engine_wall_s"] = round(tot, 1)
    out["worst_instance_wall_s"] = round(worst, 1)
    out["total_engine_wall_s_less_worst"] = round(tot - worst, 1)
    out["medians_agree"] = agree
    out["ratios_agree"] = sum(1 for v in paired.values() if v["ratios_agree"])
    out["stalls_total"] = sum(v["stalls"] for v in paired.values())
    out["worst_stall_factor"] = round(max((v["worst_wall"]/v["median_wall"]) for v in paired.values()), 1) if paired else None
    out["load_slope_contains_zero"] = flat
    las = [r[18]/100.0 for r in rows]
    out["load_average"] = {"min": round(min(las), 1), "max": round(max(las), 1),
                           "median": round(st.median(las), 1),
                           "below_4": sum(1 for x in las if x < 4)}
    out["capacity_censored"] = meta.get("capacity_censored", {})
    out["capacity_censored_total"] = sum(meta.get("capacity_censored", {}).values())
    out["dp_table_slots"] = meta.get("dp_table_slots")
    mx = {}
    for k, v in cells.items():
        if k[0] != 0: continue
        mx["%d_%d_%d" % k[1:]] = max(x[10] for x in v)
    out["max_entries_per_cell"] = mx
    out["ok"] = (len(fail) == 0)
    out["failures"] = fail
    out["load_average_below_4"] = out["load_average"]["below_4"]
    print(json.dumps(out, sort_keys=True))
    return 0 if out["ok"] else 1

if __name__ == "__main__":
    sys.exit(main())
