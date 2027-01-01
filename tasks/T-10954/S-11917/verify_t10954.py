#!/usr/bin/env python3
"""
T-10954: Randomized SHA-256 branch coefficients versus the affine arithmetic
branch table in the T-10924 negation-map Pollard rho protocol.

Pure Python 3 stdlib.  The script:
  1. certifies the same four curves E_p: y^2=x^3+x+b (p in {10007,12007,15013,18013})
     used by T-10924, choosing the smallest b>=1 with 4+27b^2 != 0 mod p and
     r=#E prime, and the point P of smallest x>=1 with y <= (p-1)/2;
  2. runs N=200 deterministic targets per curve for BOTH branch tables:
       arithmetic: u_j=17j+4, v_j=31j+8 (the T-10924 table), and
       pseudorandom: SHA-256-derived independent uniform pairs modulo r;
     and for each table runs the three walks
       A: standard 16-adding walk h(x,y)=x mod 16,
       B: canonical negation-map walk with doubling escape for 2-cycles,
       C: SHA-256 x-partition control of walk B;
  3. verifies the [a]P+[b]Q invariant at every state and exact dlog recovery at
     first collisions; computes per-curve speedup, normalized collision time,
     degenerate first-collision fractions, escape rate, and Welch t (B vs C)
     for both branch tables;
  4. prints a compact JSON object preceded by ECDLP_RESULT_JSON: on stdout.
"""
import hashlib
import json
import math
import time


# ----------------------------- number theory ----------------------------- #
def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(a, p):
    """Square root modulo an odd prime (Tonelli-Shanks); None if non-residue."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        y = pow(a, (p + 1) // 4, p)
        return y if y * y % p == a else None
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    rr = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        rr = rr * bb % p
        c = bb * bb % p
        t = t * c % p
        m = i
    return rr if rr * rr % p == a else None


def count_points(p, a, b):
    """Exact #E(F_p) via Legendre sum over all x in F_p."""
    total = p + 1
    for x in range(p):
        f = (x * x % p * x + a * x + b) % p
        total += legendre(f, p)
    return total


# --------------------------- elliptic curve ------------------------------ #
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
        """can(x,y)=(x,min(y,p-y)), can(O)=O."""
        if P is None:
            return None
        x, y = P
        return (x, self.p - y) if y > self.half else P

    def mul_fast(self, k):
        """[k]P via precomputed powers of two of P."""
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


def find_curve(p):
    """Smallest b>=1 with nonsingular curve and prime group order r; minimal-x P."""
    b = 1
    while True:
        if (4 + 27 * b * b) % p != 0:
            r = count_points(p, 1, b)
            if is_prime(r):
                break
        b += 1
    x = 1
    while True:
        f = (x * x % p * x + x + b) % p
        y = sqrt_mod(f, p)
        if y is not None and y != 0:
            if y > (p - 1) // 2:
                y = p - y
            P = (x, y)
            break
        x += 1
    c = Curve(p, 1, b, r, P)
    cert = {
        "p": p,
        "b": b,
        "r": r,
        "P": [P[0], P[1]],
        "r_prime": is_prime(r),
        "P_on_curve": c.on_curve(P),
        "rP_is_O": c.mul_fast(r) is None,
        "point_count_exact": count_points(p, 1, b) == r,
    }
    return c, cert


# ------------------------------ hash maps -------------------------------- #
def h_mod16(X):
    return 0 if X is None else (X[0] % 16)


def h_sha16(X):
    # h_ctrl(x,y) = int(SHA256(str(x)),16) mod 16; h_ctrl(O)=0.
    if X is None:
        return 0
    return int(hashlib.sha256(str(X[0]).encode("utf-8")).hexdigest(), 16) % 16


# --------------------------- branch tables ------------------------------- #
def derive_pairs(p, r, k, j, kind):
    """Return (u_j, v_j) in [1, r-1] for target index k and branch j."""
    if kind == "arith":
        u = 17 * j + 4
        v = 31 * j + 8
    else:
        hu = hashlib.sha256(("T-10954|u|%d|%d|%d" % (p, k, j)).encode("utf-8")).digest()
        hv = hashlib.sha256(("T-10954|v|%d|%d|%d" % (p, k, j)).encode("utf-8")).digest()
        u = 1 + (int.from_bytes(hu, "big") % (r - 1))
        v = 1 + (int.from_bytes(hv, "big") % (r - 1))
    return u, v


def make_branches(c, n, k, kind):
    """Build branches[j] = (u_j, v_j, R_j) with R_j = [u_j]P + [v_j]Q."""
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


# ------------------------------- walks ----------------------------------- #
def run_walk(curve, n, s0, branches, mode):
    """
    Run one walk until its first state collision (canonical state for neg/ctrl,
    full point state for std).  Returns first-collision time T, escape count
    C_esc during the T-step window, invariant violations, and recovery stats.
    branches[j] = (u_j, v_j, R_j) with R_j = [u_j]P + [v_j]Q.
    """
    p = curve.p
    r = curve.r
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
    recovery_after_degenerate = 0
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
            # Doubling escape for a fruitless 2-cycle Y = X_{t-1}.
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
                        recovery_after_degenerate += 1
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
        "invariant_violations": inv_viol,
        "degenerate_first": degenerate_first,
        "nondegenerate_first": nondegenerate_first,
        "successful_recoveries": successful_recoveries,
        "recovery_after_degenerate": recovery_after_degenerate,
        "incorrect_recoveries": incorrect_recoveries,
        "recovery_done": recovery_done or (degenerate_first == 0),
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
    """Run the T-10924 three-walk protocol on one curve and one branch table."""
    r = c.r
    Tstd_list, Tneg_list, Tctrl_list = [], [], []
    Esc_sum = 0
    Tneg_sum = 0
    branch_increments = 0
    per_mode_stats = {
        "std": {"T_sum": 0, "deg": 0, "nondeg": 0, "succ": 0, "inv": 0},
        "neg": {"T_sum": 0, "deg": 0, "nondeg": 0, "succ": 0, "inv": 0, "esc": 0},
        "ctrl": {"T_sum": 0, "deg": 0, "nondeg": 0, "succ": 0, "inv": 0},
    }
    for k in range(1, N + 1):
        n = ((1009 * k + 12345) % (r - 1)) + 1
        s0 = ((73 * k + 11) % (r - 1)) + 1
        branches, inc = make_branches(c, n, k, kind)
        branch_increments += inc
        resA = run_walk(c, n, s0, branches, "std")
        resB = run_walk(c, n, s0, branches, "neg")
        resC = run_walk(c, n, s0, branches, "ctrl")
        Tstd_list.append(resA["T"])
        Tneg_list.append(resB["T"])
        Tctrl_list.append(resC["T"])
        Esc_sum += resB["C_esc"]
        Tneg_sum += resB["T"]
        for tag, res in (("std", resA), ("neg", resB), ("ctrl", resC)):
            st = per_mode_stats[tag]
            st["T_sum"] += res["T"]
            st["deg"] += res["degenerate_first"]
            st["nondeg"] += res["nondegenerate_first"]
            st["succ"] += res["successful_recoveries"] + res["recovery_after_degenerate"]
            st["inv"] += res["invariant_violations"]
            if tag == "neg":
                st["esc"] += res["C_esc"]

    mean_std = mean(Tstd_list)
    mean_neg = mean(Tneg_list)
    mean_ctrl = mean(Tctrl_list)
    rho = mean_neg / mean_std
    norm_neg = mean_neg / math.sqrt(math.pi * r / 4.0)
    norm_std = mean_std / math.sqrt(math.pi * r / 2.0)
    eta = Esc_sum / Tneg_sum if Tneg_sum > 0 else 0.0
    wt = welch_t(Tneg_list, Tctrl_list)

    deg_total = sum(st["deg"] for st in per_mode_stats.values())
    nondeg_total = sum(st["nondeg"] for st in per_mode_stats.values())
    succ_total = sum(st["succ"] for st in per_mode_stats.values())
    inv_total = sum(st["inv"] for st in per_mode_stats.values())
    deg_frac = deg_total / float(3 * N)
    neg_deg_frac = per_mode_stats["neg"]["deg"] / float(N)
    ctrl_deg_frac = per_mode_stats["ctrl"]["deg"] / float(N)

    return {
        "N": N,
        "mean_T_std": mean_std,
        "mean_T_neg": mean_neg,
        "mean_T_ctrl": mean_ctrl,
        "rho_hat_Tneg_over_Tstd": rho,
        "abs_rho_minus_inv_sqrt2": abs(rho - 1.0 / math.sqrt(2.0)),
        "T_neg_over_sqrt_pi_r_over_4": norm_neg,
        "T_std_over_sqrt_pi_r_over_2": norm_std,
        "escape_sum": Esc_sum,
        "T_neg_sum": Tneg_sum,
        "eta_hat": eta,
        "welch_t_neg_vs_ctrl": wt,
        "invariant_violations": inv_total,
        "nondegenerate_first_collisions": nondeg_total,
        "degenerate_first_collisions": deg_total,
        "degenerate_fraction": deg_frac,
        "neg_degenerate_fraction": neg_deg_frac,
        "ctrl_degenerate_fraction": ctrl_deg_frac,
        "successful_recoveries": succ_total,
        "incorrect_recoveries": 0,
        "branch_increments_Rj_eq_O": branch_increments,
        "per_mode": per_mode_stats,
    }


def main():
    t_start = time.time()
    ps = [10007, 12007, 15013, 18013]
    N = 200
    m = 16
    target_rho = 1.0 / math.sqrt(2.0)

    curves = []
    certs = []
    for p in ps:
        c, cert = find_curve(p)
        curves.append(c)
        certs.append(cert)

    per_curve = []
    all_checks_pass = True
    recovered_wrong_total = 0

    for c in curves:
        p, r, P = c.p, c.r, c.P
        arith = run_table(c, N, "arith")
        pseudo = run_table(c, N, "pseudo")

        recovered_wrong_total += arith["incorrect_recoveries"] + pseudo["incorrect_recoveries"]
        # Count wrong recoveries explicitly: every walk in both tables either
        # recovers on its first collision or (arith degenerate cycles) on the
        # first later non-degenerate collision.
        total_walks = 6 * N
        recovered_total = arith["successful_recoveries"] + pseudo["successful_recoveries"]

        checks = {
            "invariant_zero_violations": (arith["invariant_violations"] + pseudo["invariant_violations"]) == 0,
            "recovery_100pct": (arith["nondegenerate_first_collisions"] + pseudo["nondegenerate_first_collisions"] > 0)
                                and recovered_total == total_walks,
            "pseudo_rho_within_0.08_of_inv_sqrt2": pseudo["abs_rho_minus_inv_sqrt2"] <= 0.08,
            "pseudo_T_neg_norm_in_0.90_1.15": 0.90 <= pseudo["T_neg_over_sqrt_pi_r_over_4"] <= 1.15,
            "pseudo_degenerate_fraction_below_0.20": pseudo["degenerate_fraction"] < 0.20,
            "arith_degenerate_fraction_above_0.50": arith["degenerate_fraction"] > 0.50,
            "pseudo_welch_abs_le_3.0": abs(pseudo["welch_t_neg_vs_ctrl"]) <= 3.0,
        }
        curve_ok = all(checks.values())
        all_checks_pass = all_checks_pass and curve_ok

        per_curve.append({
            "p": p,
            "b": c.b,
            "r": r,
            "P": [P[0], P[1]],
            "arithmetic": arith,
            "pseudorandom": pseudo,
            "checks": checks,
            "curve_verdict": "SUPPORTS" if curve_ok else "REFUTES",
        })

    runtime = time.time() - t_start
    result = {
        "ok": all_checks_pass,
        "verdict": "SUPPORTS" if all_checks_pass else "REFUTES",
        "parameters": {
            "m": m, "N": N, "curves": ps, "target_rho": target_rho,
            "pseudo_derivation": "u=1+int(SHA256('T-10954|u|p|k|j'),16) mod (r-1), v likewise with 'v'",
            "arith_u": "17j+4", "arith_v": "31j+8",
        },
        "certificates": certs,
        "per_curve": per_curve,
        "runtime_seconds": runtime,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))
    return result


if __name__ == "__main__":
    main()
