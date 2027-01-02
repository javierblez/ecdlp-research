#!/usr/bin/env python3
"""T-11003: Universal abab four-step degenerate cycles in canonical negation-map rho.

Pure-stdlib deterministic experiment (Python 3.12, no network, <120s).

For each of four certified prime-order curves E: y^2 = x^3 + x + b over F_p
with a point P of prime order r, run the canonical negation-map adding walk
(m in {8, 16, 32}) on N=120 targets per cell, in two variants:

  baseline      - ordinary walk, doubling escape only on degenerate collision.
  4-step-escape - additionally applies a doubling escape whenever the last four
                  steps have branch indices (a,b,a,b) and canonicalization
                  signs (+1,-1,+1,-1), i.e. the universal abab length-4
                  cancellation that returns to the same state.

Branch points: R_j = [u_j + v_j * n_k] P with
  u_j = 1 + int(SHA256('T-10954|u|p|k|j')) mod (r-1)
  v_j = 1 + int(SHA256('T-10954|v|p|k|j')) mod (r-1)
partition h(x,y) = x mod m on the canonical point can(x,y) = (x, min(y, p-y)),
start X0 = [s0] P, s0 = ((73*k+11) mod (r-1)) + 1,
target Q_k = [n_k] P, n_k = ((1009*k+12345) mod (r-1)) + 1.

Reports per-(curve,m,variant): degenerate first-collision fraction, loop-length
histogram, mean T_neg, mean T_neg/sqrt(pi*r/4), invariant violations, exact
dlog recoveries. Tests the three hypothesis clauses:
  (1) abab dominance at m=16,
  (2) approximate c/m scaling between m=16 and m=32,
  (3) escape variant: degenerate fraction < 0.02 on every curve/m,
      normalized T_neg in [0.90,1.15], exact dlog recovery 100%.

Prints ECDLP_RESULT_JSON ok:true on the final stdout line.
"""
import hashlib
import json
import math
import sys

# ---------------- elliptic curve primitives over F_p (a = 1) ----------------

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True

def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        num = (3 * x1 * x1 + 1) % p          # a = 1
        den = pow(2 * y1 % p, p - 2, p)
    else:
        num = (y2 - y1) % p
        den = pow((x2 - x1) % p, p - 2, p)
    lam = (num * den) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p):
    res = None
    base = P
    k = int(k)
    while k > 0:
        if k & 1:
            res = ec_add(res, base, p)
        base = ec_add(base, base, p)
        k >>= 1
    return res

def on_curve(P, p, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + x + b)) % p == 0

def canon(P, p):
    """Return (canonical_point, sign) with P = sign * canonical_point."""
    if P is None:
        return None, +1
    x, y = P
    yc = y if y <= p - y else p - y
    s = +1 if y == yc else -1
    return (x, yc), s

# ---------------- task curves ----------------

CURVES = [
    {"idx": 1, "p": 10007,  "b": 28,  "r": 9851,   "P": (2, 4582)},
    {"idx": 2, "p": 12007,  "b": 22,  "r": 12007,  "P": (2, 1640)},
    {"idx": 3, "p": 15013,  "b": 35,  "r": 15073,  "P": (1, 1123)},
    {"idx": 4, "p": 18013,  "b": 19,  "r": 18181,  "P": (1, 3025)},
]

MS = (8, 16, 32)
N_TARGETS = 120
MAX_BRANCH = 32
MAX_STEPS = 100000


def certify(curve):
    p = curve["p"]; b = curve["b"]; r = curve["r"]; P = curve["P"]
    disc = (4 * 1 * 1 * 1 + 27 * b * b) % p      # a = 1
    return {
        "idx": curve["idx"], "p": p, "b": b, "r": r, "P": list(P),
        "nonsingular": disc != 0,
        "P_on_curve": on_curve(P, p, b),
        "r_prime": is_prime(r),
        "order_divides_r": ec_mul(r, P, p) is None,
    }


def branch_scalars(p, k, r):
    u = [0] * MAX_BRANCH
    v = [0] * MAX_BRANCH
    for j in range(MAX_BRANCH):
        hu = hashlib.sha256(("T-10954|u|%d|%d|%d" % (p, k, j)).encode()).digest()
        hv = hashlib.sha256(("T-10954|v|%d|%d|%d" % (p, k, j)).encode()).digest()
        u[j] = 1 + (int.from_bytes(hu, "big") % (r - 1))
        v[j] = 1 + (int.from_bytes(hv, "big") % (r - 1))
    return u, v


def is_abab4(branches, signs):
    if len(branches) < 4:
        return False
    b = branches[-4:]
    s = signs[-4:]
    return (s == [1, -1, 1, -1]
            and b[0] == b[2] and b[1] == b[3] and b[0] != b[1])


def restart_point(P, p, r, seed):
    C, sgn = canon(ec_mul(seed % r, P, p), p)
    if C is None:
        C, sgn = canon(ec_mul(1, P, p), p)
        sgn = +1
    return C, sgn


def run_walk(curve, m, variant, k, R, u, v):
    p = curve["p"]; r = curve["r"]; P = curve["P"]
    n_k = ((1009 * k + 12345) % (r - 1)) + 1
    start = ((73 * k + 11) % (r - 1)) + 1
    Q = ec_mul(n_k, P, p)

    C, sgn = restart_point(P, p, r, start)
    A = (sgn * start) % r
    B = 0

    visited = {}   # canonical point -> (step_index, A, B); populated as we go
    branches = []
    signs = []
    steps = 0
    solved = False
    nrec = None
    n_verified = False
    escapes = 0
    first_collision = None

    while steps < MAX_STEPS:
        # --- proactive 4-step escape (escape variant only) ---
        if variant == "escape" and is_abab4(branches, signs):
            # doubling escape from the current state
            C2 = ec_add(C, C, p)
            if C2 is None:
                C, sgn = restart_point(P, p, r, steps + 1)
                A = (sgn * ((steps + 1) % r)) % r
                B = 0
            else:
                C, sgn2 = canon(C2, p)
                A = (sgn2 * 2 * A) % r
                B = (sgn2 * 2 * B) % r
            branches = []
            signs = []
            escapes += 1
            steps += 1
            continue

        # --- collision check ---
        if C in visited:
            prev_step, prev_A, prev_B = visited[C]
            loop_len = steps - prev_step
            degenerate = (prev_B % r) == (B % r)
            abab4 = (loop_len == 4 and is_abab4(branches, signs))
            if first_collision is None:
                first_collision = {
                    "step": steps,
                    "loop_len": loop_len,
                    "degenerate": degenerate,
                    "abab4": abab4,
                }
            if not degenerate:
                denom = (prev_B - B) % r
                if denom != 0:
                    nrec = ((A - prev_A) % r * pow(denom, r - 2, r)) % r
                    n_verified = (ec_mul(nrec, P, p) == Q)
                    solved = n_verified
                if solved:
                    break
            if not solved:
                # doubling escape from the collision point
                C2 = ec_add(C, C, p)
                if C2 is None:
                    C, sgn = restart_point(P, p, r, steps + 1)
                    A = (sgn * ((steps + 1) % r)) % r
                    B = 0
                else:
                    C, sgn2 = canon(C2, p)
                    A = (sgn2 * 2 * A) % r
                    B = (sgn2 * 2 * B) % r
                branches = []
                signs = []
                escapes += 1
                steps += 1
                continue
            break

        # --- normal branch step ---
        visited[C] = (steps, A, B)
        j = C[0] % m
        Rj = R[j]
        uj = u[j]
        vj = v[j]
        if Rj is None:
            # identity branch (R_j = O): point and coefficients unchanged
            C_next = C
            s2 = +1
        else:
            C_raw = ec_add(C, Rj, p)
            if C_raw is None:
                # hit the point at infinity: (A+uj) + (B+vj)*n = 0  -> solve
                denom = (B + vj) % r
                if (not solved) and denom != 0:
                    nrec = (-(A + uj) % r * pow(denom, r - 2, r)) % r
                    n_verified = (ec_mul(nrec, P, p) == Q)
                    solved = n_verified
                if solved:
                    break
                # degenerate infinity hit: deterministic restart escape
                C, sgn = restart_point(P, p, r, steps + 1)
                A = (sgn * ((steps + 1) % r)) % r
                B = 0
                branches = []
                signs = []
                escapes += 1
                steps += 1
                continue
            C_next, s2 = canon(C_raw, p)
        A = (s2 * (A + uj)) % r
        B = (s2 * (B + vj)) % r
        C = C_next
        branches.append(j)
        signs.append(s2)
        steps += 1

    T_neg = steps
    return {
        "k": k,
        "n_k": n_k,
        "solved": bool(solved),
        "n_verified": bool(n_verified),
        "T_neg": T_neg,
        "escapes": escapes,
        "first_collision": first_collision,
    }


def hist(values):
    h = {}
    for v in values:
        h[v] = h.get(v, 0) + 1
    return dict(sorted(h.items()))


def run_cell(curve, per_target, m, variant):
    r = curve["r"]
    norm_den = math.sqrt(math.pi * r / 4.0)
    rows = []
    solved_count = 0
    verify_fail = 0
    degen_count = 0
    abab4_degen = 0
    total_T = 0
    total_norm = 0.0
    loop_lengths = []
    escape_total = 0
    for k in range(N_TARGETS):
        u, v, R, n_k = per_target[k]
        res = run_walk(curve, m, variant, k, R, u, v)
        rows.append(res)
        if res["solved"]:
            solved_count += 1
            total_T += res["T_neg"]
            total_norm += res["T_neg"] / norm_den
        if res["first_collision"] is not None:
            fc = res["first_collision"]
            loop_lengths.append(fc["loop_len"])
            if fc["degenerate"]:
                degen_count += 1
                if fc["abab4"]:
                    abab4_degen += 1
        if res["solved"] and not res["n_verified"]:
            verify_fail += 1
        escape_total += res["escapes"]
    n_coll = len(loop_lengths)
    degen_frac = (degen_count / n_coll) if n_coll else 0.0
    mean_T = (total_T / solved_count) if solved_count else 0.0
    mean_norm = (total_norm / solved_count) if solved_count else 0.0
    return {
        "curve": curve["idx"],
        "p": curve["p"],
        "r": curve["r"],
        "m": m,
        "variant": variant,
        "targets": N_TARGETS,
        "solved": solved_count,
        "recovery_rate": solved_count / N_TARGETS,
        "invariant_violations": verify_fail,
        "degenerate_first_collision_fraction": round(degen_frac, 6),
        "degenerate_count": degen_count,
        "collision_count": n_coll,
        "abab4_degenerate_count": abab4_degen,
        "mean_T_neg": round(mean_T, 4),
        "mean_T_neg_normalized": round(mean_norm, 6),
        "loop_length_histogram": hist(loop_lengths),
        "escapes": escape_total,
    }


def main():
    certified = []
    for curve in CURVES:
        c = certify(curve)
        certified.append(c)
        ok = c["nonsingular"] and c["P_on_curve"] and c["r_prime"] and c["order_divides_r"]
        print("curve E%d: p=%d b=%d r=%d P=%s nonsingular=%s PonCurve=%s rPrime=%s [r]P=O=%s certified=%s" % (
            c["idx"], c["p"], c["b"], c["r"], tuple(c["P"]), c["nonsingular"],
            c["P_on_curve"], c["r_prime"], c["order_divides_r"], ok))
        if not ok:
            print("ERROR: curve E%d failed certification" % c["idx"], file=sys.stderr)

    results = []
    for curve in CURVES:
        per_target = []
        for k in range(N_TARGETS):
            u, v = branch_scalars(curve["p"], k, curve["r"])
            n_k = ((1009 * k + 12345) % (curve["r"] - 1)) + 1
            R = [ec_mul((u[j] + v[j] * n_k) % curve["r"], curve["P"], curve["p"])
                 for j in range(MAX_BRANCH)]
            per_target.append((u, v, R, n_k))
        for m in MS:
            for variant in ("baseline", "escape"):
                cell = run_cell(curve, per_target, m, variant)
                results.append(cell)
                print("E%d m=%d %-10s solved=%d/120 rec=%.3f degenFrac=%.4f "
                      "meanT=%.2f normT=%.3f viol=%d esc=%d hist=%s" % (
                          cell["curve"], cell["m"], cell["variant"],
                          cell["solved"], cell["recovery_rate"],
                          cell["degenerate_first_collision_fraction"],
                          cell["mean_T_neg"], cell["mean_T_neg_normalized"],
                          cell["invariant_violations"], cell["escapes"],
                          cell["loop_length_histogram"]))

    # ---- hypothesis evaluation ----
    def cell(cidx, m, variant):
        for c in results:
            if c["curve"] == cidx and c["m"] == m and c["variant"] == variant:
                return c
        return None

    # Clause 1: abab dominance at m=16 (baseline).
    abab_shares = []
    for cidx in (1, 2, 3, 4):
        c = cell(cidx, 16, "baseline")
        if c and c["degenerate_count"] > 0:
            abab_shares.append(c["abab4_degenerate_count"] / c["degenerate_count"])
        else:
            abab_shares.append(0.0)
    clause1 = (len(abab_shares) == 4 and min(abab_shares) >= 0.5)
    clause1_share = (sum(abab_shares) / 4) if abab_shares else 0.0

    # Clause 2: approximate c/m scaling between m=16 and m=32 (baseline).
    f16 = [cell(cidx, 16, "baseline")["degenerate_first_collision_fraction"]
           for cidx in (1, 2, 3, 4)]
    f32 = [cell(cidx, 32, "baseline")["degenerate_first_collision_fraction"]
           for cidx in (1, 2, 3, 4)]
    ratios = [f32[i] / f16[i] if f16[i] > 0 else 1.0 for i in range(4)]
    clause2 = all(0.25 <= rt <= 0.80 for rt in ratios)

    # Clause 3: escape variant < 0.02 degenerate on every curve/m,
    # normalized T_neg in [0.90,1.15], 100% recovery.
    clause3_cells = []
    clause3 = True
    for cidx in (1, 2, 3, 4):
        for m in MS:
            c = cell(cidx, m, "escape")
            ok_cell = (c["degenerate_first_collision_fraction"] < 0.02
                       and 0.90 <= c["mean_T_neg_normalized"] <= 1.15
                       and c["recovery_rate"] >= 1.0
                       and c["invariant_violations"] == 0)
            clause3_cells.append({"curve": cidx, "m": m, "ok": ok_cell,
                                  "degenFrac": c["degenerate_first_collision_fraction"],
                                  "normT": c["mean_T_neg_normalized"],
                                  "rec": c["recovery_rate"]})
            if not ok_cell:
                clause3 = False

    all_pass = clause1 and clause2 and clause3
    all_recover = all(c["recovery_rate"] >= 1.0 and c["invariant_violations"] == 0
                      for c in results)
    if not all_recover:
        all_pass = False

    hypothesis = {
        "clause1_abab_dominance_m16": clause1,
        "clause1_abab4_share_mean": round(clause1_share, 4),
        "clause2_cm_scaling_m16_to_m32": clause2,
        "clause2_frac_m16": [round(x, 6) for x in f16],
        "clause2_frac_m32": [round(x, 6) for x in f32],
        "clause2_ratios": [round(x, 4) for x in ratios],
        "clause3_escape_below_002": clause3,
        "clause3_cells": clause3_cells,
        "all_recovery_100_percent": all_recover,
        "supported": bool(all_pass),
    }

    outcome = "supports" if hypothesis["supported"] else "refutes"
    summary = ("T-11003: ran canonical negation-map adding walks on four certified "
               "prime-order curves (m in {8,16,32}, N=120 targets), baseline vs "
               "4-step-escape. abab4 share at m=16: %.3f; degen frac m16->m32 ratios: %s; "
               "escape degen<0.02 everywhere: %s; normalized T_neg in [0.90,1.15] and "
               "100%% recovery: %s. Hypothesis %s." % (
                   clause1_share, [round(x, 2) for x in ratios], clause3,
                   all_recover, outcome))

    out = {
        "ok": True,
        "curves": certified,
        "results": results,
        "hypothesis": hypothesis,
        "outcome": outcome,
        "summary": summary,
    }
    print("ECDLP_RESULT_JSON:" + json.dumps(out))


if __name__ == "__main__":
    main()
