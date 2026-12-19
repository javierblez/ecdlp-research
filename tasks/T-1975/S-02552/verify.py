#!/usr/bin/env python3
# T-1975 verifier, stdlib only: reads rows.b64 (zlib+base64 per-curve sums), re-certifies curves,
# recomputes predictions, bootstrap intervals, coverage, paired ratios and refits.
import os, json, math, random, hashlib, zlib, base64

BITS, NC, NT, W = 42, 20, 20, 96
CELLS = [(2048, 11, "det"), (2048, 11, "rand"), (4096, 13, "det"), (4096, 13, "rand"),
         (2048, 14, "det"), (2048, 14, "rand"), (4096, 15, "det"), (4096, 15, "rand")]
V2R, BOOT_B, SEED = 1.082571, 4000, 20261219


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def eadd(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def emul(k, P, p):
    R, A = None, P
    while k:
        if k & 1:
            R = eadd(R, A, p)
        k >>= 1
        if k:
            A = eadd(A, A, p)
    return R


def sqrtm(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * (b * b % p) % p, r * b % p
    return r


def certify():
    out, c = [], 1
    while len(out) < NC:
        p = (1 << BITS) - c
        c += 1
        if p.bit_length() != BITS or p % 12 != 5 or not is_prime(p):
            continue
        r = (p + 1) // 6
        if not is_prime(r):
            continue
        idx = len(out)
        b = 2 + idx
        for att in range(200):
            seed = int(hashlib.sha256(("T1975|curve|%d|%d|%d" % (BITS, idx, att)).encode()).hexdigest()[:16], 16)
            x = random.Random(seed).randrange(p)
            y = sqrtm((x * x % p * x + b) % p, p)
            if y is None:
                continue
            P = emul(6, (x, y), p)
            if P is None or emul(r, P, p) is not None:
                continue
            assert p % 3 == 2 and 6 * r == p + 1 and r > 4 * math.isqrt(p)
            assert (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0
            out.append({"p": p, "b": b, "r": r, "P": P})
            break
        else:
            raise RuntimeError("curve generation failed")
    return out


GLX = [-0.9894009349916499, -0.9445750230732326, -0.8656312023878318, -0.7554044083550030,
       -0.6178762444026438, -0.4580167776572274, -0.2816035507792589, -0.0950125098376374,
       0.0950125098376374, 0.2816035507792589, 0.4580167776572274, 0.6178762444026438,
       0.7554044083550030, 0.8656312023878318, 0.9445750230732326, 0.9894009349916499]
GLW = [0.0271524594117541, 0.0622535239386479, 0.0951585116824928, 0.1246289712555339,
       0.1495959888165767, 0.1691565193950025, 0.1826034150449236, 0.1894506104550685,
       0.1894506104550685, 0.1826034150449236, 0.1691565193950025, 0.1495959888165767,
       0.1246289712555339, 0.0951585116824928, 0.0622535239386479, 0.0271524594117541]


def Fint(th):
    # S-02315 min-over-merges integral, composite 16-point Gauss-Legendre
    if th <= 1e-12:
        return 1.0
    k, th2 = math.pi / 2.0, th * th

    def f(u):
        br = 0.5 * u * u - th * u - th2 * math.expm1(-u / th)
        if br < 0.0:
            br = 0.0
        e = -k * br
        return 0.0 if e < -745.0 else math.exp(e)

    U, edges, u = th + 16.0, [0.0], 0.0
    while u < U:
        u = min(U, u + (0.125 if u < th + 3.0 else 0.5))
        edges.append(u)
    tot = 0.0
    for a, b in zip(edges[:-1], edges[1:]):
        mid, half = 0.5 * (a + b), 0.5 * (b - a)
        tot += half * sum(wi * f(mid + half * xi) for xi, wi in zip(GLX, GLW))
    return tot


def predict(cs, J, DB, esc, variant):
    c = math.sqrt(math.pi / 4.0)
    x = (1 << DB) / float(2 * J)
    g = 1.0 if esc == "det" else math.sqrt(1.0 + x)
    pref = c if variant == 1 else c * V2R
    ps, ths = [], []
    for cv in cs:
        th = W * (1 << DB) / (c * math.sqrt(cv["r"]))
        ths.append(th)
        ps.append(pref * math.sqrt(cv["r"]) * Fint(th) * g)
    return sum(ps) / len(ps), sum(ths) / len(ths)


def pct(v, q):
    pos = q * (len(v) - 1)
    lo = int(math.floor(pos))
    hi = min(len(v) - 1, lo + 1)
    fr = pos - lo
    return v[lo] * (1.0 - fr) + v[hi] * fr


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, "rows.b64")
    txt = zlib.decompress(base64.b64decode(open(path, "r", encoding="ascii").read())).decode("utf-8")
    cs = certify()
    agg, bad = {}, 0
    lines = [l for l in txt.splitlines() if l.strip()]
    if not lines or lines[0] != "cell,curve,cnt,sum_adds,sum_escapes,sum_dps,capped":
        bad += 1
    for l in lines[1:]:
        p = l.split(",")
        if len(p) != 7:
            bad += 1
            continue
        c, u, cnt, sa, se, sd, cap = [int(x) for x in p]
        if not (0 <= c < 8 and 0 <= u < NC and cnt > 0 and sa > 0 and cap >= 0) or (c, u) in agg:
            bad += 1
            continue
        agg[(c, u)] = (cnt, sa, se, sd, cap)
    n_solves = sum(v[0] for v in agg.values())
    cell_rep, v1c, v2c, w10, ncomp = [], 0, 0, 0, 0
    sm = sv1 = sv2 = smd = sv1d = smr = sv1r = 0.0
    pdig = {}
    for ci, (J, DB, esc) in enumerate(CELLS):
        p1, th = predict(cs, J, DB, esc, 1)
        p2, _ = predict(cs, J, DB, esc, 2)
        rec = {"cell": ci, "J": J, "DB": DB, "escape": esc, "x": (1 << DB) / float(2 * J),
               "theta_mean": th, "pred_v1": p1, "pred_v2": p2, "complete": False}
        rows = [agg.get((ci, u)) for u in range(NC)]
        if all(r is not None and r[0] == NT for r in rows) and len([k for k in agg if k[0] == ci]) == NC:
            ncomp += 1
            meas = sum(r[1] for r in rows) / float(NC * NT)
            cmean = [r[1] / float(NT) for r in rows]
            rng = random.Random(SEED + ci)
            boots = []
            for _ in range(BOOT_B):
                s = 0.0
                for _k in range(NC):
                    s += cmean[rng.randrange(NC)]
                boots.append(s / NC)
            boots.sort()
            lo, hi = pct(boots, 0.025), pct(boots, 0.975)
            c1, c2 = (lo <= p1 <= hi), (lo <= p2 <= hi)
            r1, r2 = (meas - p1) / p1, (meas - p2) / p2
            v1c += 1 if c1 else 0
            v2c += 1 if c2 else 0
            w10 += 1 if abs(r1) <= 0.10 else 0
            sm += meas
            sv1 += p1
            sv2 += p2
            if esc == "det":
                smd += meas
                sv1d += p1
            else:
                smr += meas
                sv1r += p1
            pdig[ci] = [r[1] for r in rows]
            rec.update({"measured_mean": meas, "ci_low": lo, "ci_high": hi, "rel_err_v1": r1,
                        "rel_err_v2": r2, "covered_v1": c1, "covered_v2": c2, "complete": True})
        cell_rep.append(rec)
    paired = []
    for pi, (di, ri) in enumerate(((0, 1), (2, 3), (4, 5), (6, 7))):
        J, DB, _ = CELLS[di]
        x = (1 << DB) / float(2 * J)
        pr = {"J": J, "DB": DB, "x": x, "sqrt_1_plus_x": math.sqrt(1.0 + x), "complete": False}
        if di in pdig and ri in pdig:
            ds, rs = pdig[di], pdig[ri]
            rng = random.Random(SEED + 100 + pi)
            boots = []
            for _ in range(BOOT_B):
                sd = sr = 0
                for _k in range(NC):
                    idx = rng.randrange(NC)
                    sd += ds[idx]
                    sr += rs[idx]
                boots.append(sr / float(sd))
            boots.sort()
            ratio = sum(rs) / float(sum(ds))
            lo, hi = pct(boots, 0.025), pct(boots, 0.975)
            pr.update({"complete": True, "ratio_rand_over_det": ratio, "ci_low": lo, "ci_high": hi,
                       "contains_sqrt_1_plus_x": (lo <= pr["sqrt_1_plus_x"] <= hi)})
        paired.append(pr)
    out = {"ok": bad == 0 and ncomp == 8, "n_rows_aggregate": len(agg), "n_solves_valid": n_solves,
           "bad_rows": bad, "cells_completed": ncomp, "v1_covered": v1c, "v2_covered": v2c,
           "v1_within_10pct": w10,
           "refit_alpha_v1_all": (sm / sv1) if sv1 else None, "refit_alpha_v2_all": (sm / sv2) if sv2 else None,
           "refit_alpha_v1_det": (smd / sv1d) if sv1d else None, "refit_alpha_v1_rand": (smr / sv1r) if sv1r else None,
           "measured_escapes_per_dp": sum(v[2] for v in agg.values()) / float(sum(v[3] for v in agg.values())),
           "cap_restarts_total": sum(v[4] for v in agg.values()),
           "paired_ratios": paired, "cells": cell_rep}
    print(json.dumps(out, indent=1))
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": out["ok"], "n_solves_valid": n_solves, "cells_completed": ncomp,
                                              "v1_covered": v1c, "v2_covered": v2c, "v1_within_10pct": w10}, separators=(",", ":")))
    return 0 if out["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
