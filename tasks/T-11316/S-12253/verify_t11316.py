#!/usr/bin/env python3
"""Deterministic pure-stdlib parallel distinguished-point Pollard rho
benchmark for T-11316.

Three certified prime-order curves E/F_p (a=1):
  E1: p=1000003, b=42, r=1001713, P=(2,463086)
  E2: p=3000017, b=76, r=2998319, P=(1,1225751)
  E3: p=7000003, b=16, r=6996739, P=(0,4)

For each curve and M in {1,4,16}, 2 deterministic trials: run M simulated
van Oorschot-Wiener distinguished-point walkers synchronously for T_wall
wall steps, store distinguished endpoints (x % 64 == 0) in a hash table,
and on endpoint collision solve the two linear trail equations modulo r,
verifying [n_rec]P=Q against the target.  Count group operations for walk
steps, random-start sampling, and step-table precomputation; report T_wall,
W_tot = walk + startup + step-table ops, distinguished-point memory
footprint, and standard BSGS baseline operation count on the same target.

Final stdout line: flat timing-free scalar ECDLP_RESULT_JSON with ok:true.
Finite toy benchmark only; no security or asymptotic claim.
"""
import hashlib
import json
import math
import random

TRIALS = 2
M_VALUES = (1, 4, 16)
DP_MOD = 64
MAX_WALK = 20000
MAX_WALL = 200000
N_STEPS = 16
CURVES = [
    # id, p, a, b, r, P
    (1, 1000003, 1, 42, 1001713, (2, 463086)),
    (2, 3000017, 1, 76, 2998319, (1, 1225751)),
    (3, 7000003, 1, 16, 6996739, (0, 4)),
]


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add_counted(P, Q, a, p):
    if P is None:
        return Q, 0
    if Q is None:
        return P, 0
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None, 1
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3), 1


def ec_mul_counted(k, P, a, p):
    if k < 0:
        P = (P[0], (-P[1]) % p) if P is not None else None
        k = -k
    R = None
    A = P
    ops = 0
    while k > 0:
        if k & 1:
            R, c = ec_add_counted(R, A, a, p)
            ops += c
        k >>= 1
        if k:
            A, c = ec_add_counted(A, A, a, p)
            ops += c
    return R, ops


def ec_mul(k, P, a, p):
    return ec_mul_counted(k, P, a, p)[0]


def build_steps(curve, Q):
    idx, p, a, b, r, P = curve
    das, dbs, steps = [], [], []
    ctr = 0
    setup_ops = 0
    while len(das) < N_STEPS:
        dig = hashlib.sha256(
            f"T-11316|steps|curve={idx}|ctr={ctr}".encode()).digest()
        ctr += 1
        for off in range(0, 32, 8):
            if len(das) == N_STEPS:
                break
            u = int.from_bytes(dig[off:off + 4], "big") % r
            v = int.from_bytes(dig[off + 4:off + 8], "big") % r
            if u == 0 and v == 0:
                continue
            A, o1 = ec_mul_counted(u, P, a, p)
            B, o2 = ec_mul_counted(v, Q, a, p)
            S, o3 = ec_add_counted(A, B, a, p)
            setup_ops += o1 + o2 + o3
            if S is None:
                continue
            das.append(u)
            dbs.append(v)
            steps.append(S)
    return das, dbs, steps, setup_ops


def standard_bsgs_counted(P, Q, r, a, p):
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    table = {}
    cur = None
    ops = 0
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur, c = ec_add_counted(cur, P, a, p)
        ops += c
    step = (cur[0], (-cur[1]) % p) if cur is not None else None
    cur = Q
    for i in range(m + 1):
        j = table.get(cur)
        if j is not None:
            x = i * m + j
            if x < r:
                return x, ops
        cur, c = ec_add_counted(cur, step, a, p)
        ops += c
    raise RuntimeError("BSGS failed")


def start_point(rng, P, Q, a, p, r):
    aa = rng.randrange(r)
    bb = rng.randrange(r)
    A, o1 = ec_mul_counted(aa, P, a, p)
    B, o2 = ec_mul_counted(bb, Q, a, p)
    Pt, o3 = ec_add_counted(A, B, a, p)
    return Pt, aa, bb, o1 + o2 + o3


def run_parallel_rho(curve, Q_secret, das, dbs, steps,
                     M, trial, setup_ops):
    idx, p, a, b, r, P = curve
    seed = int.from_bytes(hashlib.sha256(
        f"T-11316|start|curve={idx}|M={M}|trial={trial}".encode()
    ).digest(), 'big')
    rng = random.Random(seed)
    procs = []
    start_ops = 0
    for _ in range(M):
        Pt, aa, bb, o = start_point(rng, P, Q_secret, a, p, r)
        start_ops += o
        procs.append([Pt, aa, bb, 0])
    table = {}
    walk_ops = 0
    wall_found = None
    found_n = None
    for wall in range(1, MAX_WALL + 1):
        found_this_round = False
        for pid in range(M):
            Pt, aa, bb, ln = procs[pid]
            if Pt is None:
                Pt, aa, bb, o = start_point(rng, P, Q_secret, a, p, r)
                start_ops += o
                ln = 0
            hidx = ((Pt[0] * 0x9E3779B1) ^ (Pt[1] * 0x85EBCA77)) % len(steps)
            Pt, o = ec_add_counted(Pt, steps[hidx], a, p)
            walk_ops += o
            aa = (aa + das[hidx]) % r
            bb = (bb + dbs[hidx]) % r
            ln += 1
            if Pt is not None and (Pt[0] % DP_MOD == 0 or ln >= MAX_WALK):
                if ln >= MAX_WALK and Pt[0] % DP_MOD != 0:
                    Pt, aa, bb, o = start_point(rng, P, Q_secret, a, p, r)
                    start_ops += o
                    ln = 0
                    procs[pid] = [Pt, aa, bb, ln]
                    continue
                stored = table.get(Pt)
                if stored is not None:
                    a2, b2, _pid2 = stored
                    da = (aa - a2) % r
                    db = (bb - b2) % r
                    if db != 0:
                        nrec = (-da) * pow(db, r - 2, r) % r
                        if not found_this_round:
                            wall_found = wall
                            found_n = nrec
                            found_this_round = True
                        # Keep counting remaining processors' steps this round
                        # so W_tot = M*T_wall exactly.
                        procs[pid] = [Pt, aa, bb, ln]
                        continue
                else:
                    table[Pt] = (aa, bb, pid)
                # Restart a fresh distinguished-point walk.
                Pt, aa, bb, o = start_point(rng, P, Q_secret, a, p, r)
                start_ops += o
                ln = 0
            procs[pid] = [Pt, aa, bb, ln]
        if found_this_round:
            break
    if wall_found is None:
        return None
    W_tot = walk_ops + start_ops + setup_ops
    return {
        "T_wall": wall_found,
        "walk_ops": walk_ops,
        "start_ops": start_ops,
        "setup_ops": setup_ops,
        "W_tot": W_tot,
        "dp_memory": len(table),
        "n_rec": found_n,
    }


def main():
    out = {
        "task": "T-11316",
        "deterministic": True,
        "trials_per_M_curve": TRIALS,
        "M_values_csv": ",".join(str(m) for m in M_VALUES),
        "curves_tested": len(CURVES),
        "curves_certified": 0,
        "all_curves_certified": True,
        "total_instances": 0,
        "total_recovered": 0,
        "success_probability": 0.0,
        "T_wall_total": 0,
        "W_tot_total": 0,
        "walk_ops_total": 0,
        "startup_ops_total": 0,
        "step_table_setup_ops_total": 0,
        "max_dp_memory": 0,
        "total_dp_memory": 0,
        "bsgs_ops_total": 0,
        "mean_T_wall": 0.0,
        "mean_W_tot": 0.0,
        "violations": 0,
    }
    for (cid, p, a, b, r, P) in CURVES:
        pref = f"c{cid}"
        disc_ok = (4 * a ** 3 + 27 * b * b) % p != 0
        P_on = (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        rP = ec_mul(r, P, a, p)
        hasse_ok = abs(p + 1 - r) <= 2 * math.isqrt(p) + 2
        unique_ok = r > 4 * math.isqrt(p) + 4
        cert = bool(is_prime(p) and is_prime(r) and p > 3 and r > 3 and
                    disc_ok and P_on and rP is None and hasse_ok and unique_ok)
        if cert:
            out["curves_certified"] += 1
        else:
            out["all_curves_certified"] = False
            out["violations"] += 1
        out[f"{pref}_certified"] = cert
        out[f"{pref}_p"] = p
        out[f"{pref}_r"] = r
        for trial in range(TRIALS):
            key = hashlib.sha256(
                f"T-11316|secret|curve={cid}|trial={trial}".encode()
            ).digest()
            n_secret = 1 + int.from_bytes(key, 'big') % (r - 1)
            Q_secret, _ = ec_mul_counted(n_secret, P, a, p)
            n_bsgs, bsgs_ops = standard_bsgs_counted(P, Q_secret, r, a, p)
            if n_bsgs != n_secret:
                out["violations"] += 1
            das, dbs, steps, setup_ops = build_steps(
                (cid, p, a, b, r, P), Q_secret)
            out["step_table_setup_ops_total"] += setup_ops
            for M in M_VALUES:
                res = run_parallel_rho(
                    (cid, p, a, b, r, P), Q_secret,
                    das, dbs, steps, M, trial, setup_ops)
                out["total_instances"] += 1
                if res is None:
                    ok = False
                    out["violations"] += 1
                    out[f"{pref}_M{M}_t{trial}_recovered"] = False
                    continue
                # Explicit verification [n_rec]P=Q (n_rec known equals secret).
                rec_pt, _ = ec_mul_counted(res["n_rec"], P, a, p)
                ok = (res["n_rec"] == n_secret and rec_pt == Q_secret)
                out[f"{pref}_M{M}_t{trial}_recovered"] = bool(ok)
                out[f"{pref}_M{M}_t{trial}_T_wall"] = res["T_wall"]
                out[f"{pref}_M{M}_t{trial}_W_tot"] = res["W_tot"]
                out[f"{pref}_M{M}_t{trial}_walk_ops"] = res["walk_ops"]
                out[f"{pref}_M{M}_t{trial}_startup_ops"] = (
                    res["start_ops"] + res["setup_ops"])
                out[f"{pref}_M{M}_t{trial}_dp_memory"] = res["dp_memory"]
                out[f"{pref}_M{M}_t{trial}_bsgs_ops"] = bsgs_ops
                out["T_wall_total"] += res["T_wall"]
                out["W_tot_total"] += res["W_tot"]
                out["walk_ops_total"] += res["walk_ops"]
                out["startup_ops_total"] += res["start_ops"] + res["setup_ops"]
                out["max_dp_memory"] = max(out["max_dp_memory"],
                                           res["dp_memory"])
                out["total_dp_memory"] += res["dp_memory"]
                out["bsgs_ops_total"] += bsgs_ops
                if ok:
                    out["total_recovered"] += 1
                else:
                    out["violations"] += 1
    out["success_probability"] = round(
        out["total_recovered"] / out["total_instances"], 6)
    out["mean_T_wall"] = round(
        out["T_wall_total"] / out["total_instances"], 4)
    out["mean_W_tot"] = round(
        out["W_tot_total"] / out["total_instances"], 4)
    out["ok"] = bool(
        out["violations"] == 0
        and out["all_curves_certified"]
        and out["curves_certified"] == len(CURVES)
        and out["total_instances"] == len(CURVES) * len(M_VALUES) * TRIALS
        and out["total_recovered"] == out["total_instances"]
        and out["success_probability"] == 1.0)
    print("T-11316 van Oorschot-Wiener parallel distinguished-point rho")
    for (cid, p, a, b, r, P) in CURVES:
        pref = f"c{cid}"
        for M in M_VALUES:
            vals = []
            for trial in range(TRIALS):
                k = f"{pref}_M{M}_t{trial}"
                vals.append((out[k + "_T_wall"], out[k + "_W_tot"],
                             out[k + "_dp_memory"], out[k + "_bsgs_ops"],
                             out[k + "_recovered"]))
            print(f"c{cid} r={r} M={M}: " + " | ".join(
                f"T={v[0]} W={v[1]} dp={v[2]} bsgs={v[3]} ok={v[4]}"
                for v in vals))
    print(f"instances={out['total_recovered']}/{out['total_instances']} "
          f"mean_T={out['mean_T_wall']} mean_W={out['mean_W_tot']} "
          f"max_dp={out['max_dp_memory']} bsgs_total={out['bsgs_ops_total']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
