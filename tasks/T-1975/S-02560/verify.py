#!/usr/bin/env python3
"""T-1975 (R4.1) revised verifier. Stdlib only, deterministic, well under 120 s.

Inputs (same directory):
  curves.csv : header idx,p,b,r,Px,Py ; the 20 certified 42-bit curves used by the grid.
  rows.csv   : header cell,curve,target,adds,escapes,dps,capped,k ; 3200 per-solve rows,
               one per (cell, curve, target), k = recovered scalar of that solve.

What this verifier does:
  1. Re-certifies every curve from its explicit shipped parameters: p is a 42-bit prime,
     p = 2 mod 3, r = (p+1)/6 is prime with r > 4*sqrt(p), P is on y^2 = x^3 + b mod p and
     [r]P = O. It also regenerates the deterministic curve set from the published rule
     (sha256-seeded points, P = [6]R) and requires curves.csv to match it entry by entry.
  2. Re-derives every target from the published rule: k_t = 1 + sha256("T1975|target|ci|ti")[:16]
     mod (r-1), Q = [k_t]P, cached per (curve, target).
  3. Re-checks every one of the 3200 rows: valid indices, no duplicates, adds > 0, escapes and
     dps non-negative, capped == 0, 1 <= k < r, and [k]P == Q by explicit affine scalar
     multiplication. Rows with capped != 0, mismatched scalars, malformed fields or duplicate
     keys are rejected and counted; they never enter the scorecard. A cell is complete only if
     it has exactly 400 verified rows, so a missing or censored row fails the run.
  4. Recomputes from the verified per-solve rows: cell means of additions, percentile cluster
     bootstrap 95% intervals over the 20 curves (B = 4000, seed 20261219), predictions of the
     pre-registered primary model V1 and calibrated V2, coverage, relative errors, paired
     random/det ratios of sums, measured escapes per distinguished point, cap restarts and the
     refit constants alpha = sum(measured)/sum(predicted).
Prints the full result JSON, then a final compact line prefixed ECDLP_RESULT_JSON: matching
reproduce.expected. Exit code 0 iff ok is true.
"""
import os, sys, json, math, random, hashlib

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


def curve_rule():
    """Deterministic curve set rule published with the grid / engine_grid42.find_curves."""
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
            out.append({"idx": idx, "p": p, "b": b, "r": r, "P": P})
            break
        else:
            raise RuntimeError("curve rule generation failed")
    return out


def load_and_certify_curves(path):
    """Certify curves from the explicit shipped parameters and bind them to the rule."""
    rule = curve_rule()
    rows = []
    with open(path, "r", encoding="utf-8") as f:
        header = f.readline().strip()
        for line in f:
            line = line.strip()
            if line:
                rows.append(line.split(","))
    ok_hdr = (header == "idx,p,b,r,Px,Py")
    cert = 0
    match_rule = 0
    out = []
    seen_idx = set()
    for i, parts in enumerate(rows):
        if len(parts) != 6:
            continue
        try:
            idx, p, b, r, px, py = [int(x) for x in parts]
        except ValueError:
            continue
        if not (0 <= idx < NC) or idx in seen_idx or not (px < p and py < p and 0 <= px and 0 <= py):
            continue
        seen_idx.add(idx)
        P = (px, py)
        try:
            good = (p.bit_length() == BITS and p % 3 == 2 and is_prime(p) and is_prime(r) and
                    6 * r == p + 1 and r > 4 * math.isqrt(p) and b % p != 0 and
                    (py * py - (px * px % p * px + b)) % p == 0 and
                    emul(1, P, p) == P and emul(r, P, p) is None)
        except Exception:
            good = False
        if good:
            cert += 1
        rr = rule[idx]
        same = bool(good and rr["p"] == p and rr["b"] == b and rr["r"] == r and rr["P"] == P)
        if same:
            match_rule += 1
        out.append({"idx": idx, "p": p, "b": b, "r": r, "P": P, "certified": good, "matches_rule": same})
    out.sort(key=lambda c: c["idx"])
    curves_ok = ok_hdr and len(out) == NC and [c["idx"] for c in out] == list(range(NC)) and cert == NC and match_rule == NC
    return out, data_ok_dict(ok_hdr, len(out), cert, match_rule, curves_ok)


def data_ok_dict(ok_hdr, n, cert, match_rule, curves_ok):
    return {"header_ok": ok_hdr, "n_rows": n, "curves_certified": cert, "curves_match_rule": match_rule, "ok": curves_ok}


GLX = [-0.9894009349916499, -0.9445750230732326, -0.8656312023878318, -0.7554044083550030,
       -0.6178762444026438, -0.4580167776572274, -0.2816035507792589, -0.0950125098376374,
       0.0950125098376374, 0.2816035507792589, 0.4580167776572274, 0.6178762444026438,
       0.7554044083550030, 0.8656312023878318, 0.9445750230732326, 0.9894009349916499]
GLW = [0.0271524594117541, 0.0622535239386479, 0.0951585116824928, 0.1246289712555339,
       0.1495959888165767, 0.1691565193950025, 0.1826034150449236, 0.1894506104550685,
       0.1894506104550685, 0.1826034150449236, 0.1691565193950025, 0.1495959888165767,
       0.1246289712555339, 0.0951585116824928, 0.0622535239386479, 0.0271524594117541]


def Fint(th):
    """Min-over-merges integral of S-02315 by composite 16-point Gauss-Legendre quadrature."""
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


def target_scalar(cv, ti):
    seed = int(hashlib.sha256(("T1975|target|%d|%d" % (cv["idx"], ti)).encode()).hexdigest()[:16], 16)
    return 1 + seed % (cv["r"] - 1)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    curves_arg = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "curves.csv")
    rows_arg = sys.argv[2] if len(sys.argv) > 2 else os.path.join(here, "rows.csv")
    cs, cmeta = load_and_certify_curves(curves_arg)

    n_rows = 0
    verified = 0
    scalar_mismatches = 0
    capped_rejected = 0
    invalid = 0
    seen = set()
    qcache = {}
    per_cell = {}   # cell -> list of verified row dicts
    for ci in range(len(CELLS)):
        per_cell[ci] = []
    with open(rows_arg, "r", encoding="utf-8") as f:
        header = f.readline().strip()
        if header != "cell,curve,target,adds,escapes,dps,capped,k":
            invalid += 1
        for line in f:
            line = line.strip()
            if not line:
                continue
            n_rows += 1
            parts = line.split(",")
            if len(parts) != 8:
                invalid += 1
                continue
            try:
                cell, cur, tar, adds, esc, dps, capped, k = [int(x) for x in parts]
            except ValueError:
                invalid += 1
                continue
            if not (0 <= cell < len(CELLS) and 0 <= cur < NC and 0 <= tar < NT and adds > 0 and esc >= 0 and dps >= 0 and capped >= 0 and 0 <= k < (1 << 64)):
                invalid += 1
                continue
            key = (cell, cur, tar)
            if key in seen:
                invalid += 1
                continue
            seen.add(key)
            if capped != 0:
                capped_rejected += 1
                continue
            cv = cs[cur]
            if not (cv.get("certified") and cv.get("matches_rule")):
                invalid += 1
                continue
            r, p, P = cv["r"], cv["p"], cv["P"]
            if not (1 <= k < r):
                scalar_mismatches += 1
                continue
            try:
                if (cur, tar) not in qcache:
                    kt = target_scalar(cv, tar)
                    qcache[(cur, tar)] = emul(kt, P, p)
                Q = qcache[(cur, tar)]
                # explicit scalar-multiplication check of the recovered scalar against the target
                ok_row = (emul(k, P, p) == Q)
            except Exception:
                ok_row = False
            if not ok_row:
                scalar_mismatches += 1
                continue
            verified += 1
            per_cell[cell].append({"curve": cur, "target": tar, "adds": adds, "escapes": esc, "dps": dps, "k": k})
    missing = NC * NT * len(CELLS) - len(seen)

    cell_rep, v1c, v2c, w10, ncomp = [], 0, 0, 0, 0
    sm = sv1 = sv2 = smd = sv1d = smr = sv1r = 0.0
    pdig = {}
    tot_esc = tot_dps = tot_adds = 0
    for ci, (J, DB, esc) in enumerate(CELLS):
        p1, th = predict(cs, J, DB, esc, 1)
        p2, _ = predict(cs, J, DB, esc, 2)
        rec = {"cell": ci, "J": J, "DB": DB, "escape": esc, "x": (1 << DB) / float(2 * J),
               "theta_mean": th, "pred_v1": p1, "pred_v2": p2, "complete": False}
        rows = per_cell[ci]
        # require exactly one verified row for every (curve,target) of this cell
        keys = {(row["curve"], row["target"]) for row in rows}
        if len(rows) == NC * NT and len(keys) == NC * NT:
            ncomp += 1
            adds = sum(row["adds"] for row in rows)
            meas = adds / float(NC * NT)
            csum = [0] * NC
            for row in rows:
                csum[row["curve"]] += row["adds"]
            cmean = [csum[u] / float(NT) for u in range(NC)]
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
            pdig[ci] = csum
            tot_adds += adds
            tot_esc += sum(row["escapes"] for row in rows)
            tot_dps += sum(row["dps"] for row in rows)
            rec.update({"verified_rows": len(rows), "measured_mean": meas, "ci_low": lo, "ci_high": hi,
                        "rel_err_v1": r1, "rel_err_v2": r2, "covered_v1": c1, "covered_v2": c2, "complete": True})
        else:
            rec.update({"verified_rows": len(rows)})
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

    ok = bool(cmeta["ok"] and verified == NC * NT * len(CELLS) and ncomp == len(CELLS) and
              scalar_mismatches == 0 and capped_rejected == 0 and invalid == 0 and missing == 0 and n_rows == NC * NT * len(CELLS))
    out = {"ok": ok,
           "curves": cmeta,
           "rows": {"n_rows_read": n_rows, "n_solves_verified": verified, "scalar_mismatches": scalar_mismatches,
                    "capped_rejected": capped_rejected, "malformed_or_duplicate": invalid, "missing_rows": missing},
           "cells_completed": ncomp, "v1_covered": v1c, "v2_covered": v2c, "v1_within_10pct": w10,
           "refit_alpha_v1_all": (sm / sv1) if sv1 else None, "refit_alpha_v2_all": (sm / sv2) if sv2 else None,
           "refit_alpha_v1_det": (smd / sv1d) if sv1d else None, "refit_alpha_v1_rand": (smr / sv1r) if sv1r else None,
           "total_verified_additions": tot_adds, "measured_escapes_per_dp": (tot_esc / float(tot_dps)) if tot_dps else None,
           "paired_ratios": paired, "cells": cell_rep}
    print(json.dumps(out, indent=1))
    compact = {"ok": ok, "curves_certified": cmeta["curves_certified"], "n_solves_verified": verified,
               "scalar_mismatches": scalar_mismatches, "capped_or_invalid": capped_rejected + invalid,
               "cells_completed": ncomp, "v1_covered": v1c, "v2_covered": v2c, "v1_within_10pct": w10}
    print("ECDLP_RESULT_JSON: " + json.dumps(compact, separators=(",", ":")))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
