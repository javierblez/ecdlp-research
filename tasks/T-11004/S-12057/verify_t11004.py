#!/usr/bin/env python3
"""T-11004: Confirm SHA-256 pseudorandom branch-table negation-map scaling
on larger certified 16-17 bit curves E_70003 and E_100003.

Pure stdlib deterministic implementation of the T-10924/T-10954 protocol:
  * certify p=70003 curve y^2=x^3+x+22 with r=69929 P=(1,34134), and
    p=100003 curve y^2=x^3+x+5 with r=99707 P=(2,13675), by exact point
    count, primality, P on curve, and [r]P=O;
  * m=16 branches, N=150 targets, n_k=((1009 k+12345) mod (r-1))+1,
    s0=((73 k+11) mod (r-1))+1;
  * branch tables: arithmetic u_j=17j+4, v_j=31j+8 and SHA-256
    pseudorandom u/v = 1 + int(SHA256('T-10954|u/v|p|k|j'),16) mod (r-1);
  * walks A standard h=x mod 16, B canonical negation-map with doubling
    escape for 2-cycles, C SHA-256 x-partition control;
  * invariant [a]P+[b]Q == state checked at every visited state, exact dlog
    recovery at first collision (or first nondegenerate later collision),
    Wilcoxon-free Welch t B vs C, normalized times and degenerate fractions.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math


CURVES = [
    ("E70003", 70003, 1, 22, 69929, (1, 34134)),
    ("E100003", 100003, 1, 5, 99707, (2, 13675)),
]
N_TARGETS = 150


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def count_points(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


class Curve:
    def __init__(self, p, a, b, r, P):
        self.p = p
        self.a = a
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
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1, p - 2, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def can(self, P):
        if P is None:
            return None
        x, y = P
        return (x, self.p - y) if y > self.half else P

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


def h_mod16(X):
    return 0 if X is None else (X[0] % 16)


def h_sha16(X):
    if X is None:
        return 0
    return int(hashlib.sha256(str(X[0]).encode("utf-8")).hexdigest(), 16) % 16


def derive_pairs(p, r, k, j, kind):
    if kind == "arith":
        return 17 * j + 4, 31 * j + 8
    hu = hashlib.sha256(("T-10954|u|%d|%d|%d" % (p, k, j)).encode()).digest()
    hv = hashlib.sha256(("T-10954|v|%d|%d|%d" % (p, k, j)).encode()).digest()
    u = 1 + (int.from_bytes(hu, "big") % (r - 1))
    v = 1 + (int.from_bytes(hv, "big") % (r - 1))
    return u, v


def make_branches(c, n, k, kind):
    p, r = c.p, c.r
    branches = []
    increments = 0
    for j in range(16):
        u, v = derive_pairs(p, r, k, j, kind)
        while True:
            coeff = (u + v * n) % r
            if coeff != 0:
                break
            increments += 1
            u = (u % (r - 1)) + 1
        R = c.mul_fast(coeff)
        branches.append((u % r, v % r, R))
    return branches, increments


def run_walk(curve, n, s0, branches, mode):
    p, r = curve.p, curve.r
    half = curve.half
    us = [branches[j][0] for j in range(16)]
    vs = [branches[j][1] for j in range(16)]
    Rs = [branches[j][2] for j in range(16)]
    inv_viol = 0

    raw0 = curve.mul_fast(s0)
    a0, b0 = s0 % r, 0
    if mode == "std":
        X = raw0
        hfun = h_mod16
    else:
        X = curve.can(raw0)
        if raw0 is not None and raw0[1] > half:
            a0 = (-a0) % r
            b0 = (-b0) % r
        hfun = h_mod16 if mode == "neg" else h_sha16

    if curve.mul_fast((a0 + b0 * n) % r) != X:
        inv_viol += 1

    visited = {X: (0, a0, b0)}
    prev_state = None
    C_esc = 0
    T = None
    degenerate_first = 0
    nondegenerate_first = 0
    successful_recoveries = 0
    incorrect_recoveries = 0
    wait_for_recovery = False
    recovery_done = False
    extra_collisions = 0
    a, b = a0, b0
    t = 0
    max_steps = max(10000, 40 * r)

    while t < max_steps:
        j = hfun(X)
        u, v, R = us[j], vs[j], Rs[j]

        if mode == "std":
            Y = curve.add(X, R)
            a2 = (a + u) % r
            b2 = (b + v) % r
        else:
            raw = curve.add(X, R)
            a2 = (a + u) % r
            b2 = (b + v) % r
            Y = curve.can(raw)
            if raw is not None and raw[1] > half:
                a2 = (-a2) % r
                b2 = (-b2) % r
            if t >= 1 and Y == prev_state:
                if T is None:
                    C_esc += 1
                raw2 = curve.add(X, X)
                a2 = (2 * a) % r
                b2 = (2 * b) % r
                Y = curve.can(raw2)
                if raw2 is not None and raw2[1] > half:
                    a2 = (-a2) % r
                    b2 = (-b2) % r

        t_new = t + 1
        if curve.mul_fast((a2 + b2 * n) % r) != Y:
            inv_viol += 1

        if Y in visited:
            s, a_s, b_s = visited[Y]
            den = (b2 - b_s) % r
            num = (a_s - a2) % r
            if T is None:
                T = t_new
                if den != 0:
                    nondegenerate_first += 1
                    n_rec = num * pow(den, r - 2, r) % r
                    if n_rec == n and curve.mul_fast(n_rec) == curve.mul_fast(n):
                        successful_recoveries += 1
                    else:
                        incorrect_recoveries += 1
                    recovery_done = True
                    break
                else:
                    degenerate_first += 1
                    wait_for_recovery = True
            else:
                extra_collisions += 1
                if wait_for_recovery and den != 0 and not recovery_done:
                    n_rec = num * pow(den, r - 2, r) % r
                    if n_rec == n and curve.mul_fast(n_rec) == curve.mul_fast(n):
                        successful_recoveries += 1
                    else:
                        incorrect_recoveries += 1
                    recovery_done = True
                    wait_for_recovery = False
                    break
                if wait_for_recovery and extra_collisions > 500:
                    break
                if wait_for_recovery:
                    raw2 = curve.add(Y, Y)
                    a2 = (2 * a2) % r
                    b2 = (2 * b2) % r
                    Y = curve.can(raw2)
                    if raw2 is not None and raw2[1] > half:
                        a2 = (-a2) % r
                        b2 = (-b2) % r
                    extra_collisions += 1
            if Y not in visited:
                visited[Y] = (t_new, a2, b2)
        else:
            visited[Y] = (t_new, a2, b2)

        prev_state = X
        X = Y
        a, b = a2, b2
        t = t_new

    if T is None:
        T = t + 1 if t == 0 else t
    return {
        "T": T,
        "C_esc": C_esc,
        "inv": inv_viol,
        "deg": degenerate_first,
        "nondeg": nondegenerate_first,
        "succ": successful_recoveries,
        "incorrect": incorrect_recoveries,
    }


def mean(xs):
    return sum(xs) / len(xs)


def sample_var(xs):
    m = mean(xs)
    return sum((x - m) ** 2 for x in xs) / (len(xs) - 1)


def welch_t(a, b):
    ma, mb = mean(a), mean(b)
    va, vb = sample_var(a), sample_var(b)
    se = math.sqrt(va / len(a) + vb / len(b))
    return 0.0 if se == 0 else (ma - mb) / se


def run_table(c, N, kind):
    r = c.r
    Tstd, Tneg, Tctrl = [], [], []
    T_sum = {"std": 0, "neg": 0, "ctrl": 0}
    deg = {"std": 0, "neg": 0, "ctrl": 0}
    nondeg = {"std": 0, "neg": 0, "ctrl": 0}
    succ = {"std": 0, "neg": 0, "ctrl": 0}
    inc = {"std": 0, "neg": 0, "ctrl": 0}
    esc_neg = 0
    branch_increments = 0
    inv_total = 0
    for k in range(1, N + 1):
        n = ((1009 * k + 12345) % (r - 1)) + 1
        s0 = ((73 * k + 11) % (r - 1)) + 1
        branches, incr = make_branches(c, n, k, kind)
        branch_increments += incr
        resA = run_walk(c, n, s0, branches, "std")
        resB = run_walk(c, n, s0, branches, "neg")
        resC = run_walk(c, n, s0, branches, "ctrl")
        Tstd.append(resA["T"])
        Tneg.append(resB["T"])
        Tctrl.append(resC["T"])
        esc_neg += resB["C_esc"]
        inv_total += resA["inv"] + resB["inv"] + resC["inv"]
        for tag, res in (("std", resA), ("neg", resB), ("ctrl", resC)):
            T_sum[tag] += res["T"]
            deg[tag] += res["deg"]
            nondeg[tag] += res["nondeg"]
            succ[tag] += res["succ"]
            inc[tag] += res["incorrect"]
    mean_std = mean(Tstd)
    mean_neg = mean(Tneg)
    mean_ctrl = mean(Tctrl)
    rho = mean_neg / mean_std
    norm_neg = mean_neg / math.sqrt(math.pi * r / 4.0)
    norm_std = mean_std / math.sqrt(math.pi * r / 2.0)
    total_deg = sum(deg.values())
    total_walks = 3 * N
    return {
        "mean_T_std": mean_std,
        "mean_T_neg": mean_neg,
        "mean_T_ctrl": mean_ctrl,
        "T_sum_neg": T_sum["neg"],
        "rho": rho,
        "abs_rho_diff": abs(rho - 1.0 / math.sqrt(2.0)),
        "norm_neg": norm_neg,
        "norm_std": norm_std,
        "escape_sum": esc_neg,
        "eta": esc_neg / T_sum["neg"] if T_sum["neg"] else 0.0,
        "welch_t": welch_t(Tneg, Tctrl),
        "deg_total": total_deg,
        "deg_std": deg["std"],
        "deg_neg": deg["neg"],
        "deg_ctrl": deg["ctrl"],
        "deg_fraction": total_deg / total_walks,
        "neg_deg_fraction": deg["neg"] / N,
        "degenerate_first": total_deg,
        "nondeg_first": sum(nondeg.values()),
        "successful_recoveries": sum(succ.values()),
        "incorrect_recoveries": sum(inc.values()),
        "branch_increments": branch_increments,
        "invariant_violations": inv_total,
    }


def main():
    out = {
        "task": "T-11004",
        "curves_checked": len(CURVES),
        "N_targets": N_TARGETS,
        "m_branches": 16,
        "all_curves_certified": True,
        "all_invariant_zero": True,
        "all_recovery_100pct": True,
        "all_incorrect_zero": True,
        "all_pseudo_rho_within": True,
        "all_pseudo_norm_ok": True,
        "all_pseudo_deg_below_020": True,
    }
    for (cid, p, a, b, r, P) in CURVES:
        # certification
        ncount = count_points(p, a, b)
        c = Curve(p, a, b, r, P)
        cert = (is_prime(p) and is_prime(r) and p > 3
                and (4 * a ** 3 + 27 * b * b) % p != 0
                and c.on_curve(P) and ncount == r
                and c.mul_fast(r) is None)
        out[f"{cid}_p"] = p
        out[f"{cid}_a"] = a
        out[f"{cid}_b"] = b
        out[f"{cid}_r"] = r
        out[f"{cid}_Px"] = P[0]
        out[f"{cid}_Py"] = P[1]
        out[f"{cid}_point_count"] = ncount
        out[f"{cid}_certified"] = cert
        if not cert:
            out["all_curves_certified"] = False
        arith = run_table(c, N_TARGETS, "arith")
        pseudo = run_table(c, N_TARGETS, "pseudo")
        for tab, res in (("arith", arith), ("pseudo", pseudo)):
            pref = f"{cid}_{tab}"
            out[f"{pref}_mean_T_std"] = round(res["mean_T_std"], 6)
            out[f"{pref}_mean_T_neg"] = round(res["mean_T_neg"], 6)
            out[f"{pref}_mean_T_ctrl"] = round(res["mean_T_ctrl"], 6)
            out[f"{pref}_rho"] = round(res["rho"], 6)
            out[f"{pref}_abs_rho_diff"] = round(res["abs_rho_diff"], 6)
            out[f"{pref}_norm_neg"] = round(res["norm_neg"], 6)
            out[f"{pref}_norm_std"] = round(res["norm_std"], 6)
            out[f"{pref}_escape_sum"] = res["escape_sum"]
            out[f"{pref}_eta"] = round(res["eta"], 6)
            out[f"{pref}_welch_t"] = round(res["welch_t"], 6)
            out[f"{pref}_deg_total"] = res["deg_total"]
            out[f"{pref}_deg_std"] = res["deg_std"]
            out[f"{pref}_deg_neg"] = res["deg_neg"]
            out[f"{pref}_deg_ctrl"] = res["deg_ctrl"]
            out[f"{pref}_deg_fraction"] = round(res["deg_fraction"], 6)
            out[f"{pref}_neg_deg_fraction"] = round(
                res["neg_deg_fraction"], 6)
            out[f"{pref}_successful_recoveries"] = res[
                "successful_recoveries"]
            out[f"{pref}_incorrect_recoveries"] = res[
                "incorrect_recoveries"]
            out[f"{pref}_branch_increments"] = res["branch_increments"]
            out[f"{pref}_invariant_violations"] = res[
                "invariant_violations"]
        # checks per curve (pseudo table, plus recovery across both tables)
        inv_total = (arith["invariant_violations"]
                     + pseudo["invariant_violations"])
        if inv_total != 0:
            out["all_invariant_zero"] = False
        recovered_total = (arith["successful_recoveries"]
                           + pseudo["successful_recoveries"])
        incorrect_total = (arith["incorrect_recoveries"]
                           + pseudo["incorrect_recoveries"])
        if recovered_total != 6 * N_TARGETS:
            out["all_recovery_100pct"] = False
        if incorrect_total != 0:
            out["all_incorrect_zero"] = False
        rho_ok = pseudo["abs_rho_diff"] <= 0.08
        norm_ok = 0.90 <= pseudo["norm_neg"] <= 1.15
        deg_ok = pseudo["deg_fraction"] < 0.20
        out[f"{cid}_pseudo_rho_ok"] = rho_ok
        out[f"{cid}_pseudo_norm_ok"] = norm_ok
        out[f"{cid}_pseudo_deg_below_020"] = deg_ok
        if not rho_ok:
            out["all_pseudo_rho_within"] = False
        if not norm_ok:
            out["all_pseudo_norm_ok"] = False
        if not deg_ok:
            out["all_pseudo_deg_below_020"] = False
    out["ok"] = all(
        out[k] for k in (
            "all_curves_certified", "all_invariant_zero",
            "all_recovery_100pct", "all_incorrect_zero",
            "all_pseudo_rho_within", "all_pseudo_norm_ok",
            "all_pseudo_deg_below_020"))
    print("T-11004 SHA-256 branch-table negation-map scaling census")
    for (cid, p, a, b, r, P) in CURVES:
        for tab in ("arith", "pseudo"):
            pref = f"{cid}_{tab}"
            print(f"{cid} {tab}: rho={out[pref+'_rho']} "
                  f"norm_neg={out[pref+'_norm_neg']} "
                  f"deg_frac={out[pref+'_deg_fraction']} "
                  f"eta={out[pref+'_eta']} "
                  f"welch_t={out[pref+'_welch_t']} "
                  f"rec={out[pref+'_successful_recoveries']}/{3*N_TARGETS}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
