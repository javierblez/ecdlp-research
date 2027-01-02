#!/usr/bin/env python3
"""
T-10955: Census of exact degenerate cycles in canonical negation-map walks
with affine versus SHA-256 independent branch tables.

Pure Python 3 stdlib, deterministic.  For the four certified prime-order
curves used by T-10924/T-10954 (p in {10007, 12007, 15013, 18013}), and for
m in {4, 8, 16, 32}, run N=200 canonical negation-map walks per curve, per
branch table, per m.  Branch tables:
  affine:      u_j = 17*j + 4, v_j = 31*j + 8   (j = 0..m-1);
  independent: u_j, v_j derived from SHA-256 with domain "T-10955".
The canonical walk includes the T-10924/T-10954 doubling escape for
prospective fruitless 2-cycles (Y == X_{t-1}).  For every walk we record:
  - the first canonical collision time T and loop length T - s;
  - whether the first collision is degenerate (b_T == b_s mod r, hence also
    a_T == a_s mod r, so the exact coefficient pair repeats);
  - for each degenerate exact cycle, the signed zero-sum relation over the
    cycle transitions: suffix signs s_t and direct sums
       sum s_t, sum s_t * j_t, sum s_t * u_{j_t}, sum s_t * v_{j_t}  (mod r);
  - whether the cycle is pure (contains no doubling-escape transition);
  - exact dlog recovery of every target (first collision when non-degenerate,
    deterministic doubling-escape continuation when the first collision is
    degenerate), checked as n_rec == n_k and [n_rec]P == Q_k;
  - the linear invariant X_t = [a_t]P + [b_t]Q_k at every visited state.

Final stdout line: ECDLP_RESULT_JSON: {...}
"""
import hashlib
import json
import math
import time

MAX_M = 32
N_TARGETS = 200
MS = (4, 8, 16, 32)
CURVE_DATA = [
    (10007, 28, 9851, (2, 4582)),
    (12007, 22, 12007, (2, 1640)),
    (15013, 35, 15073, (1, 1123)),
    (18013, 19, 18181, (1, 3025)),
]


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def count_points(p, a, b):
    total = p + 1
    for x in range(p):
        f = (x * x % p * x + a * x + b) % p
        total += legendre(f, p)
    return total


class Curve:
    def __init__(self, p, b, r, P):
        self.p = p
        self.a = 1
        self.b = b
        self.r = r
        self.P = P
        self.half = (p - 1) // 2
        self.pow2 = [P]
        cur = P
        for _ in range(1, r.bit_length() + 2):
            cur = self.add(cur, cur)
            self.pow2.append(cur)

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        p = self.p
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1 % p, p - 2, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def can(self, P):
        if P is None:
            return None, 1
        x, y = P
        if y > self.half:
            return (x, self.p - y), -1
        return P, 1

    def mul_fast(self, k):
        k %= self.r
        res = None
        i = 0
        while k:
            if k & 1:
                res = self.add(res, self.pow2[i])
            k >>= 1
            i += 1
        return res

    def on_curve(self, P):
        if P is None:
            return True
        x, y = P
        return (y * y - (x * x % self.p * x + self.a * x + self.b)) % self.p == 0


def derive_uv(p, r, k, j, kind):
    if kind == "affine":
        return 17 * j + 4, 31 * j + 8
    hu = hashlib.sha256(("T-10955|u|%d|%d|%d" % (p, k, j)).encode("utf-8")).digest()
    hv = hashlib.sha256(("T-10955|v|%d|%d|%d" % (p, k, j)).encode("utf-8")).digest()
    u = 1 + (int.from_bytes(hu, "big") % (r - 1))
    v = 1 + (int.from_bytes(hv, "big") % (r - 1))
    return u, v


def make_branches(c, n, k, kind):
    """Build MAX_M branch rows (u, v, R) for one target and one table."""
    r = c.r
    rows = []
    increments = 0
    for j in range(MAX_M):
        u, v = derive_uv(c.p, r, k, j, kind)
        u0, v0 = u, v
        while (u + v * n) % r == 0:
            increments += 1
            u = (u % (r - 1)) + 1
        coeff = (u + v * n) % r
        R = c.mul_fast(coeff)
        rows.append((u % r, v % r, R, u0 % r, v0 % r))
    return rows, increments


def cycle_stats(s, T, J, E, TY, us, vs, z_out, z_in, r, kind):
    """Analyze the cycle from visited state at time s to collision at time T.

    J[h], E[h], TY[h] describe transition h -> h+1 (h = 0..T-1).
    TY[h] is 'add' or 'double'; J[h] is the branch index for 'add' transitions.
    """
    has_escape = any(TY[h] == "double" for h in range(s, T))
    rec = {
        "loop_len": T - s,
        "has_escape_transition": has_escape,
        "pure_add_cycle": not has_escape,
    }
    if not has_escape:
        sig = [0] * (T - s)
        prod = 1
        for h in range(T - 1, s - 1, -1):
            prod *= E[h]
            sig[h - s] = prod
        S = prod
        sum_one = sum(sig) % r
        sum_j = sum(sig[i] * J[s + i] for i in range(T - s)) % r
        sum_u = sum(sig[i] * us[J[s + i]] for i in range(T - s)) % r
        sum_v = sum(sig[i] * vs[J[s + i]] for i in range(T - s)) % r
        # Verify the unrolled affine relation directly against stored states.
        a_in, b_in = z_in
        a_out, b_out = z_out
        rhs_a = (S * a_in + sum_u) % r
        rhs_b = (S * b_in + sum_v) % r
        relation_reconstructs = (rhs_a == a_out % r and rhs_b == b_out % r)
        exact_signed_zero = (S == 1 and sum_u == 0 and sum_v == 0)
        affine_index_criterion = (sum_one == 0 and sum_j == 0)
        rec.update({
            "net_sign": S,
            "sum_s": sum_one,
            "sum_sj": sum_j,
            "sum_su": sum_u,
            "sum_sv": sum_v,
            "relation_reconstructs": bool(relation_reconstructs),
            "exact_signed_zero_sum": bool(exact_signed_zero),
            "affine_index_criterion": bool(affine_index_criterion),
        })
        if kind == "affine":
            # det [[17,4],[31,8]] = 12, invertible mod every r used here.
            rec["affine_equivalence_ok"] = (exact_signed_zero == affine_index_criterion)
    else:
        rec["net_sign"] = None
        rec["sum_s"] = None
        rec["sum_sj"] = None
        rec["sum_su"] = None
        rec["sum_sv"] = None
        rec["relation_reconstructs"] = None
        rec["exact_signed_zero_sum"] = False
        rec["affine_index_criterion"] = False
    return rec


def run_walk(c, n, s0, branch_rows, m, kind):
    """Run the canonical negation-map walk for one target and one m."""
    r = c.r
    half = c.half
    us = [branch_rows[j][0] for j in range(m)]
    vs = [branch_rows[j][1] for j in range(m)]
    Rs = [branch_rows[j][2] for j in range(m)]

    raw0 = c.mul_fast(s0)
    X, sgn0 = c.can(raw0)
    a, b = s0 % r, 0
    if sgn0 == -1:
        a = (-a) % r
        b = (-b) % r
    inv_viol = 0
    if c.mul_fast((a + b * n) % r) != X:
        inv_viol += 1

    visited = {X: (0, a, b)}
    prev = None
    J, E, TY = [], [], []
    t = 0
    max_steps = max(20000, 60 * r)
    first = None
    first_T = None
    first_degenerate = False
    escapes_before_first = 0
    first_loop_hist_val = None

    # Phase 1: locate the first canonical collision.
    while t < max_steps:
        j = 0 if X is None else (X[0] % m)
        u, v, R = us[j], vs[j], Rs[j]
        raw = c.add(X, R)
        a2 = (a + u) % r
        b2 = (b + v) % r
        Y, sgn = c.can(raw)
        if sgn == -1:
            a2 = (-a2) % r
            b2 = (-b2) % r
        typ = "add"
        j_rec = j
        if t >= 1 and Y == prev:
            escapes_before_first += 1
            raw2 = c.add(X, X)
            a2 = (2 * a) % r
            b2 = (2 * b) % r
            Y, sgn = c.can(raw2)
            if sgn == -1:
                a2 = (-a2) % r
                b2 = (-b2) % r
            typ = "double"
            j_rec = None
        t_new = t + 1
        if c.mul_fast((a2 + b2 * n) % r) != Y:
            inv_viol += 1
        J.append(j_rec)
        E.append(sgn)
        TY.append(typ)

        if Y in visited:
            s, a_s, b_s = visited[Y]
            den = (b2 - b_s) % r
            num = (a_s - a2) % r
            first_T = t_new
            first_degenerate = (den == 0)
            first_loop_hist_val = t_new - s
            if first_degenerate:
                if a2 != a_s % r:
                    inv_viol += 1
                first = {
                    "T": t_new,
                    "s": s,
                    "degenerate": True,
                    "cycle": cycle_stats(
                        s, t_new, J, E, TY, us, vs,
                        (a2, b2), (a_s, b_s), r, kind),
                }
            else:
                first = {
                    "T": t_new,
                    "s": s,
                    "degenerate": False,
                    "loop_len": t_new - s,
                    "has_escape_transition": any(
                        TY[h] == "double" for h in range(s, t_new)),
                }
            break
        visited[Y] = (t_new, a2, b2)
        prev = X
        X = Y
        a, b = a2, b2
        t = t_new

    if first is None:
        return None

    # If the first collision is non-degenerate, recover immediately.
    if not first_degenerate:
        s = first["s"]
        # Recover coefficients at collision time by replaying from first data
        # stored below is not needed: values a2, b2, a_s, b_s are local.
        den = (b2 - b_s) % r
        num = (a_s - a2) % r
        n_rec = num * pow(den, r - 2, r) % r
        ok = (n_rec == n and c.mul_fast(n_rec) == c.mul_fast(n))
        return {
            "first": first,
            "first_degenerate": False,
            "first_T": first_T,
            "first_loop_len": first_loop_hist_val,
            "escapes_before_first": escapes_before_first,
            "inv_viol": inv_viol,
            "recovered": bool(ok),
            "recovery_stage": "first",
            "recovery_steps": first_T,
            "continuation_escapes": 0,
            "n_rec_equals_n": (n_rec == n),
            "n_rec_verified_Q": (c.mul_fast(n_rec) == c.mul_fast(n)),
        }

    # Phase 2: deterministic doubling-escape continuation from the degenerate
    # first collision, retaining the visited table, until a non-degenerate
    # collision yields an exact dlog recovery.
    cont_steps = 0
    cont_esc = 0
    recovered = False
    n_rec_equals_n = False
    n_rec_verified = False
    curX = Y
    cur_a = a2
    cur_b = b2
    prev2 = X
    visited2 = dict(visited)
    c2t = t_new
    max_total = max(100000, 80 * r)
    while c2t < max_total:
        j = 0 if curX is None else (curX[0] % m)
        u, v, R = us[j], vs[j], Rs[j]
        raw = c.add(curX, R)
        na = (cur_a + u) % r
        nb = (cur_b + v) % r
        nY, sgn = c.can(raw)
        if sgn == -1:
            na = (-na) % r
            nb = (-nb) % r
        if c2t >= 1 and nY == prev2:
            cont_esc += 1
            raw2 = c.add(curX, curX)
            na = (2 * cur_a) % r
            nb = (2 * cur_b) % r
            nY, sgn = c.can(raw2)
            if sgn == -1:
                na = (-na) % r
                nb = (-nb) % r
        nt = c2t + 1
        if c.mul_fast((na + nb * n) % r) != nY:
            inv_viol += 1
        # Resolve collisions; a degenerate collision triggers a doubling
        # escape step and the loop checks the doubled state as well.
        while True:
            if nY in visited2:
                s2, a_s2, b_s2 = visited2[nY]
                den2 = (nb - b_s2) % r
                if den2 != 0:
                    num2 = (a_s2 - na) % r
                    n_rec = num2 * pow(den2, r - 2, r) % r
                    n_rec_equals_n = (n_rec == n)
                    n_rec_verified = (c.mul_fast(n_rec) == c.mul_fast(n))
                    recovered = bool(n_rec_equals_n and n_rec_verified)
                    cont_steps = nt - first_T
                    c2t = max_total
                    break
                # Another degenerate exact collision: doubling escape.
                cont_esc += 1
                raw2 = c.add(nY, nY)
                na = (2 * na) % r
                nb = (2 * nb) % r
                nY, sgn = c.can(raw2)
                if sgn == -1:
                    na = (-na) % r
                    nb = (-nb) % r
                nt += 1
                if c.mul_fast((na + nb * n) % r) != nY:
                    inv_viol += 1
                if nt >= max_total:
                    c2t = max_total
                    break
                continue
            visited2[nY] = (nt, na, nb)
            break
        if recovered or c2t >= max_total:
            break
        prev2 = curX
        curX, cur_a, cur_b = nY, na, nb
        c2t = nt

    return {
        "first": first,
        "first_degenerate": True,
        "first_T": first_T,
        "first_loop_len": first_loop_hist_val,
        "escapes_before_first": escapes_before_first,
        "inv_viol": inv_viol,
        "recovered": bool(recovered),
        "recovery_stage": "degenerate_continuation",
        "recovery_steps": first_T + cont_steps,
        "continuation_escapes": cont_esc,
        "n_rec_equals_n": bool(n_rec_equals_n),
        "n_rec_verified_Q": bool(n_rec_verified),
    }


def add_hist(h, key):
    h[key] = h.get(key, 0) + 1


def run_cell(c, m, kind, branch_cache):
    r = c.r
    n_total = N_TARGETS
    inv_viol = 0
    rec_ok = 0
    rec_stage_first = 0
    rec_stage_cont = 0
    first_degen = 0
    first_nondegen = 0
    first_T_sum = 0
    escapes_sum = 0
    loops_degen = {}
    loops_all = {}
    loops_degen_pure = {}
    sum_s_zero = 0
    sum_sj_zero = 0
    exact_signed_zero = 0
    affine_index_ok = 0
    reconstruct_ok = 0
    pure_degen = 0
    escape_degen = 0
    S_plus = 0
    S_minus = 0
    affine_equivalence_mismatch = 0
    degen_by_len_pure = {}
    branch_increment_total = 0
    trial_details = []

    for k in range(1, n_total + 1):
        n_k = ((1009 * k + 12345) % (r - 1)) + 1
        s0 = ((73 * k + 11) % (r - 1)) + 1
        rows, inc = branch_cache[k]
        branch_increment_total += inc
        res = run_walk(c, n_k, s0, rows, m, kind)
        if res is None:
            raise RuntimeError("walk did not collide")
        inv_viol += res["inv_viol"]
        if res["recovered"]:
            rec_ok += 1
        if res["recovery_stage"] == "first":
            rec_stage_first += 1
        else:
            rec_stage_cont += 1
        first_T_sum += res["first_T"]
        escapes_sum += res["escapes_before_first"]
        add_hist(loops_all, res["first_loop_len"])
        if res["first_degenerate"]:
            first_degen += 1
            cyc = res["first"]["cycle"]
            add_hist(loops_degen, cyc["loop_len"])
            if cyc["pure_add_cycle"]:
                pure_degen += 1
                add_hist(loops_degen_pure, cyc["loop_len"])
                if cyc["sum_s"] == 0:
                    sum_s_zero += 1
                if cyc["sum_sj"] == 0:
                    sum_sj_zero += 1
                if cyc["exact_signed_zero_sum"]:
                    exact_signed_zero += 1
                if cyc["affine_index_criterion"]:
                    affine_index_ok += 1
                if cyc["relation_reconstructs"]:
                    reconstruct_ok += 1
                if cyc["net_sign"] == 1:
                    S_plus += 1
                else:
                    S_minus += 1
                if kind == "affine" and not cyc.get("affine_equivalence_ok", True):
                    affine_equivalence_mismatch += 1
            else:
                escape_degen += 1
        else:
            first_nondegen += 1

    return {
        "N": n_total,
        "m": m,
        "table": kind,
        "p": c.p,
        "r": r,
        "first_collisions": n_total,
        "degenerate_first": first_degen,
        "nondegenerate_first": first_nondegen,
        "degenerate_fraction": first_degen / float(n_total),
        "first_collision_loop_hist": dict(sorted(loops_all.items())),
        "degenerate_loop_hist": dict(sorted(loops_degen.items())),
        "degenerate_pure_loop_hist": dict(sorted(loops_degen_pure.items())),
        "pure_degenerate": pure_degen,
        "escape_containing_degenerate": escape_degen,
        "pure_degenerate_sum_s_zero": sum_s_zero,
        "pure_degenerate_sum_sj_zero": sum_sj_zero,
        "pure_degenerate_exact_signed_zero_sum": exact_signed_zero,
        "pure_degenerate_affine_index_ok": affine_index_ok,
        "pure_degenerate_reconstructs": reconstruct_ok,
        "pure_degenerate_net_sign_plus": S_plus,
        "pure_degenerate_net_sign_minus": S_minus,
        "affine_equivalence_mismatch": affine_equivalence_mismatch,
        "mean_first_T": first_T_sum / float(n_total),
        "escapes_before_first_total": escapes_sum,
        "recovered": rec_ok,
        "recovery_stage_first": rec_stage_first,
        "recovery_stage_degenerate_continuation": rec_stage_cont,
        "invariant_violations": inv_viol,
        "branch_increments_Rj_zero": branch_increment_total,
    }


def main():
    t0 = time.time()
    certs = []
    curves = []
    for p, b, r, P in CURVE_DATA:
        c = Curve(p, b, r, P)
        cert = {
            "p": p,
            "a": 1,
            "b": b,
            "r": r,
            "P": [P[0], P[1]],
            "nonsingular": (4 + 27 * b * b) % p != 0,
            "P_on_curve": c.on_curve(P),
            "r_prime": is_prime(r),
            "rP_is_O": c.mul_fast(r) is None,
            "exact_point_count_matches": count_points(p, 1, b) == r,
        }
        certs.append(cert)
        curves.append(c)

    per_curve = []
    all_ok = True
    total_inv = 0
    total_recovered = 0
    total_trials = 0
    for c in curves:
        cache = {}
        for kind in ("affine", "independent"):
            for k in range(1, N_TARGETS + 1):
                n_k = ((1009 * k + 12345) % (c.r - 1)) + 1
                cache[(kind, k)] = make_branches(c, n_k, k, kind)
        curve_rows = {"p": c.p, "r": c.r, "cells": []}
        for kind in ("affine", "independent"):
            cache_kind = {k: cache[(kind, k)] for k in range(1, N_TARGETS + 1)}
            for m in MS:
                cell = run_cell(c, m, kind, cache_kind)
                cell["p"] = c.p
                cell["r"] = c.r
                curve_rows["cells"].append(cell)
                total_inv += cell["invariant_violations"]
                total_recovered += cell["recovered"]
                total_trials += cell["N"]
                if cell["recovered"] != cell["N"]:
                    all_ok = False
                if cell["invariant_violations"] != 0:
                    all_ok = False
        per_curve.append(curve_rows)

    for cert in certs:
        if not all(cert[k] for k in (
                "nonsingular", "P_on_curve", "r_prime",
                "rP_is_O", "exact_point_count_matches")):
            all_ok = False

    # Threshold tests at m=16 from the stated hypothesis.
    threshold_rows = []
    hyp_ok = True
    for row in per_curve:
        cells = [c for c in row["cells"] if c["m"] == 16]
        aff = [c for c in cells if c["table"] == "affine"][0]
        ind = [c for c in cells if c["table"] == "independent"][0]
        aff_signed = (aff["pure_degenerate_exact_signed_zero_sum"]
                      / float(aff["N"]))
        ind_frac = ind["degenerate_fraction"]
        ok = (aff_signed >= 0.50 and ind_frac < 0.15)
        if not ok:
            hyp_ok = False
        threshold_rows.append({
            "p": row["p"],
            "m": 16,
            "affine_degenerate_fraction": aff["degenerate_fraction"],
            "affine_signed_zero_sum_fraction": aff_signed,
            "independent_degenerate_fraction": ind_frac,
            "affine_threshold_ge_0.50": aff_signed >= 0.50,
            "independent_threshold_lt_0.15": ind_frac < 0.15,
            "both_pass": ok,
        })

    # Convenience summary table of degenerate fractions for all cells.
    summary = []
    tot_deg = 0
    tot_pure = 0
    tot_sum_s_zero = 0
    tot_sum_sj_zero = 0
    tot_signed_uv_zero = 0
    tot_reconstruct = 0
    tot_affine_mismatch = 0
    for row in per_curve:
        for cell in row["cells"]:
            summary.append({
                "p": cell["p"],
                "m": cell["m"],
                "table": cell["table"],
                "deg_frac": round(cell["degenerate_fraction"], 6),
                "deg_count": cell["degenerate_first"],
                "pure_deg_count": cell["pure_degenerate"],
                "sum_s_zero_count": cell["pure_degenerate_sum_s_zero"],
                "sum_sj_zero_count": cell["pure_degenerate_sum_sj_zero"],
                "signed_uv_zero_count": cell["pure_degenerate_exact_signed_zero_sum"],
                "mean_T": round(cell["mean_first_T"], 3),
            })
            tot_deg += cell["degenerate_first"]
            tot_pure += cell["pure_degenerate"]
            tot_sum_s_zero += cell["pure_degenerate_sum_s_zero"]
            tot_sum_sj_zero += cell["pure_degenerate_sum_sj_zero"]
            tot_signed_uv_zero += cell["pure_degenerate_exact_signed_zero_sum"]
            tot_reconstruct += cell["pure_degenerate_reconstructs"]
            tot_affine_mismatch += cell["affine_equivalence_mismatch"]

    all_signed_verified = (
        tot_pure == tot_sum_s_zero == tot_sum_sj_zero
        == tot_signed_uv_zero == tot_reconstruct)
    if not all_signed_verified:
        all_ok = False

    runtime = time.time() - t0
    result = {
        "ok": bool(all_ok),
        "hypothesis_supported": bool(hyp_ok),
        "verdict": "SUPPORTS" if hyp_ok else "REFUTES",
        "integrity": {
            "all_curves_certified": all(
                all(cert[k] for k in (
                    "nonsingular", "P_on_curve", "r_prime",
                    "rP_is_O", "exact_point_count_matches"))
                for cert in certs),
            "total_trials": total_trials,
            "total_recovered_exact": total_recovered,
            "total_invariant_violations": total_inv,
            "total_degenerate_first_collisions": tot_deg,
            "total_pure_degenerate_cycles": tot_pure,
            "pure_degenerate_sum_s_zero": tot_sum_s_zero,
            "pure_degenerate_sum_sj_zero": tot_sum_sj_zero,
            "pure_degenerate_signed_uv_zero": tot_signed_uv_zero,
            "pure_degenerate_reconstructs": tot_reconstruct,
            "affine_equivalence_mismatch": tot_affine_mismatch,
            "all_degenerate_signed_relations_verified": bool(all_signed_verified),
        },
        "parameters": {
            "N_per_cell": N_TARGETS,
            "m_values": list(MS),
            "curves_p": [p for p, _, _, _ in CURVE_DATA],
            "affine_u": "17*j+4",
            "affine_v": "31*j+8",
            "independent_hash": "SHA256('T-10955|u/v|p|k|j') mod (r-1) + 1",
            "walk": "canonical negation-map with doubling escape for fruitless 2-cycles",
            "signed_weights": "s_t = product of canonicalization signs from step t through end of cycle",
        },
        "certificates": certs,
        "threshold_tests_m16": threshold_rows,
        "summary": summary,
        "per_curve": per_curve,
        "runtime_seconds": runtime,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))
    return result


if __name__ == "__main__":
    main()
