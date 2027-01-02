#!/usr/bin/env python3
"""Deterministic pure-stdlib benchmark for T-11248 (ECDLP.R1146.H3).

Part A: certifies two explicit prime-order short-Weierstrass curves over F_p
with rich r-1 divisors:
  E_A/F_16758943 : y^2 = x^3 - 3x + 337, r=16760833, G=(3,5474768)
  E_B/F_65519    : y^2 = x^3 - 3x + 578, r=65537,    G=(0,31317)
by primality, discriminant, Hasse-interval uniqueness and [r]G=O, and certifies
primitive roots modulo r.

Part B: for divisors d in {1,8,64,512,4096} dividing r-1 and deterministic
SHA-256-secret instances:
  * d = 1 uses standard baby-step giant-step BSGS with no auxiliary input;
  * d > 1 uses the exact two-stage Cheon solver given (G, [alpha]G, [alpha^d]G):
      stage 1: BSGS on [zeta_q^{k0}]G = [alpha^d]G, zeta_q=g^d mod r, order q=(r-1)/d;
      bridge H=[g^{k0}]G;
      stage 2: BSGS on [omega_d^{k1}]H = [alpha]G, omega_d=g^q mod r, order d;
      recover alpha_rec = g^{k0+q*k1} mod r.
  All recovered scalars are verified exactly ([alpha_rec]G=[alpha]G and
  [alpha_rec^d]G=[alpha^d]G), 100% success expected.

Reports BSGS search steps (baby + giant steps) and counted raw elliptic-curve
group operations, mean per divisor, comparison with theory
sqrt((r-1)/d)+sqrt(d) and the d=1 BSGS baseline.  No sub-sqrt claim is made
for standard ECDLP without auxiliary input.

Final stdout line: ECDLP_RESULT_JSON: <flat timing-free scalar JSON>.
"""
import hashlib
import json
import math

SEED = 112480
TRIALS_PER_DIVISOR = 5
CURVES = [
    {"name": "A", "p": 16758943, "a": 16758943 - 3, "b": 337,
     "r": 16760833, "G": (3, 5474768), "prim_root": 7},
    {"name": "B", "p": 65519, "a": 65519 - 3, "b": 578,
     "r": 65537, "G": (0, 31317), "prim_root": 3},
]
DIVISORS = (1, 8, 64, 512, 4096)


def is_prime(n):
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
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


def prime_factors(n):
    facs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs.append(n)
    return facs


def inv_mod(a, p):
    return pow(a % p, p - 2, p)


def ec_add(P, Q, a, p):
    if P is None:
        return Q, 0
    if Q is None:
        return P, 0
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None, 1
        lam = (3 * x1 * x1 + a) % p * inv_mod(2 * y1, p) % p
    else:
        lam = (y2 - y1) % p * inv_mod(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3), 1


def ec_mul_counted(k, P, a, p):
    R = None
    Q = P
    ops = 0
    while k > 0:
        if k & 1:
            R, c = ec_add(R, Q, a, p)
            ops += c
        k >>= 1
        if k:
            Q, c = ec_add(Q, Q, a, p)
            ops += c
    return R, ops


class FixedBase:
    """Signed-positive base-16 fixed-base table for a point P."""

    def __init__(self, P, a, p, windows=6):
        self.a = a
        self.p = p
        self.rows = []
        self.build_ops = 0
        base = P
        for w in range(windows):
            row = [None] * 16
            row[0] = None
            row[1] = base
            for u in range(2, 16):
                row[u], c = ec_add(row[u - 1], base, a, p)
                self.build_ops += c
            self.rows.append(row)
            if w + 1 < windows:
                for _ in range(4):
                    base, c = ec_add(base, base, a, p)
                    self.build_ops += c

    def mul(self, k):
        R = None
        ops = 0
        w = 0
        while k > 0:
            digit = k & 15
            if digit:
                R, c = ec_add(R, self.rows[w][digit], self.a, self.p)
                ops += c
            k >>= 4
            w += 1
        return R, ops


def bsgs_exp_subgroup(base_pt, target_pt, zeta, order, r, a, p, windows):
    """Find x in [0,order) with [zeta^x mod r] * base_pt = target_pt."""
    if order == 1:
        return 0, 1, 0
    m = math.isqrt(order)
    if m * m < order:
        m += 1
    base_tbl = FixedBase(base_pt, a, p, windows)
    ops = base_tbl.build_ops
    baby = {}
    cur = 1
    for j in range(m):
        pt, c = base_tbl.mul(cur)
        ops += c
        if pt not in baby:
            baby[pt] = j
        cur = cur * zeta % r
    target_tbl = FixedBase(target_pt, a, p, windows)
    ops += target_tbl.build_ops
    inv_step = inv_mod(pow(zeta, m, r), r)
    cur = 1
    num_giants = (order + m - 1) // m
    for i in range(num_giants):
        pt, c = target_tbl.mul(cur)
        ops += c
        j = baby.get(pt)
        if j is not None:
            x = i * m + j
            if x < order:
                return x, m + i + 1, ops
        cur = cur * inv_step % r
    raise RuntimeError("Cheon subgroup BSGS failed")


def standard_bsgs(P, Q, r, a, p, windows):
    """Standard no-auxiliary-input BSGS in prime-order group <P>."""
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    base_tbl = FixedBase(P, a, p, windows)
    ops = base_tbl.build_ops
    baby = {}
    for j in range(m):
        pt, c = base_tbl.mul(j)
        ops += c
        if pt not in baby:
            baby[pt] = j
    for i in range(m + 2):
        scalar_neg = (r - (i * m) % r) % r
        neg_imP, c = base_tbl.mul(scalar_neg)
        ops += c
        cur, c = ec_add(Q, neg_imP, a, p)
        ops += c
        j = baby.get(cur)
        if j is not None:
            x = (i * m + j) % r
            return x, m + i + 1, ops
    raise RuntimeError("standard BSGS failed")


def solve_cheon(d, G, P1, Pd, prim_root, r, a, p, windows):
    q = (r - 1) // d
    zeta_q = pow(prim_root, d, r)
    omega_d = pow(prim_root, q, r)
    k0, steps1, ops1 = bsgs_exp_subgroup(
        G, Pd, zeta_q, q, r, a, p, windows)
    g_k0 = pow(prim_root, k0, r)
    Gtbl = FixedBase(G, a, p, windows)
    H, ops_bridge = Gtbl.mul(g_k0)
    ops_bridge += Gtbl.build_ops
    k1, steps2, ops2 = bsgs_exp_subgroup(
        H, P1, omega_d, d, r, a, p, windows)
    alpha = pow(prim_root, k0 + q * k1, r)
    return alpha, steps1 + steps2, ops1 + ops_bridge + ops2, k0, k1


def main():
    out = {
        "task": "T-11248",
        "seed": SEED,
        "trials_per_divisor": TRIALS_PER_DIVISOR,
        "divisors": "1,8,64,512,4096",
        "curves_tested": len(CURVES),
        "curves_certified": 0,
        "all_curves_certified": True,
        "total_trials": 0,
        "total_exact_recoveries": 0,
        "p1_group_verifications_ok": 0,
        "pd_group_verifications_ok": 0,
        "verification_checks": 0,
        "violations": 0,
    }
    for curve in CURVES:
        name = curve["name"]
        p, a, b, r, G, prim_root = (
            curve["p"], curve["a"], curve["b"], curve["r"],
            curve["G"], curve["prim_root"])
        pref = f"curve{name}_{p}"
        P_on = ((G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p == 0)
        rG, _ = ec_mul_counted(r, G, a, p)
        negG = (G[0], (-G[1]) % p)
        rm1G, _ = ec_mul_counted(r - 1, G, a, p)
        disc_ok = (4 * a ** 3 + 27 * b * b) % p != 0
        hasse_ok = (abs(p + 1 - r) <= 2 * math.isqrt(p) + 2
                    and r > 4 * math.isqrt(p) + 4)
        factors = prime_factors(r - 1)
        order_ok = (pow(prim_root, r - 1, r) == 1 and
                    all(pow(prim_root, (r - 1) // qf, r) != 1
                        for qf in factors))
        cert = bool(is_prime(p) and is_prime(r) and r != p and r > 3
                    and disc_ok and P_on and rG is None and rm1G == negG
                    and hasse_ok and order_ok
                    and all((r - 1) % d == 0 for d in DIVISORS))
        out[f"{pref}_certified"] = cert
        out[f"{pref}_r"] = r
        out[f"{pref}_sqrt_r"] = round(math.sqrt(r), 6)
        if cert:
            out["curves_certified"] += 1
        else:
            out["all_curves_certified"] = False
            out["violations"] += 1
        windows = (r.bit_length() + 3) // 4
        for d in DIVISORS:
            theory = math.sqrt((r - 1) / d) + math.sqrt(d)
            steps_list = []
            ops_list = []
            rec = 0
            for t in range(TRIALS_PER_DIVISOR):
                tag = f"T-11248|curve={name}|r={r}|d={d}|trial={t}".encode()
                hval = int.from_bytes(hashlib.sha256(tag).digest(), "big")
                alpha_true = 1 + (hval % (r - 1))
                alpha_d_true = pow(alpha_true, d, r)
                P1, _ = ec_mul_counted(alpha_true, G, a, p)
                Pd, _ = ec_mul_counted(alpha_d_true, G, a, p)
                if d == 1:
                    alpha_rec, steps, ops = standard_bsgs(
                        G, P1, r, a, p, windows)
                else:
                    alpha_rec, steps, ops, _k0, _k1 = solve_cheon(
                        d, G, P1, Pd, prim_root, r, a, p, windows)
                # exact verification (not counted in solver resources)
                recP1, _ = ec_mul_counted(alpha_rec, G, a, p)
                recPd, _ = ec_mul_counted(
                    pow(alpha_rec, d, r), G, a, p)
                ok = (alpha_rec == alpha_true and recP1 == P1 and recPd == Pd)
                steps_list.append(steps)
                ops_list.append(ops)
                out["total_trials"] += 1
                out["verification_checks"] += 1
                if ok:
                    out["total_exact_recoveries"] += 1
                    rec += 1
                else:
                    out["violations"] += 1
                if recP1 == P1:
                    out["p1_group_verifications_ok"] += 1
                if recPd == Pd:
                    out["pd_group_verifications_ok"] += 1
            mean_steps = sum(steps_list) / len(steps_list)
            mean_ops = sum(ops_list) / len(ops_list)
            cpref = f"{pref}_d{d}"
            out[f"{cpref}_trials"] = TRIALS_PER_DIVISOR
            out[f"{cpref}_recoveries"] = rec
            out[f"{cpref}_theory_sqrt"] = round(theory, 6)
            out[f"{cpref}_mean_bsgs_steps"] = round(mean_steps, 4)
            out[f"{cpref}_mean_ec_ops"] = round(mean_ops, 4)
            out[f"{cpref}_steps_over_theory"] = round(mean_steps / theory, 4)
            out[f"{cpref}_ec_ops_over_theory"] = round(mean_ops / theory, 4)
        # speedup of Cheon at d=4096 over standard d=1 on same curve
        s1 = out[f"{pref}_d1_mean_bsgs_steps"]
        s4096 = out[f"{pref}_d4096_mean_bsgs_steps"]
        o1 = out[f"{pref}_d1_mean_ec_ops"]
        o4096 = out[f"{pref}_d4096_mean_ec_ops"]
        out[f"{pref}_steps_speedup_d1_over_d4096"] = round(s1 / s4096, 4)
        out[f"{pref}_ec_ops_speedup_d1_over_d4096"] = round(o1 / o4096, 4)
    # Check 100% recovery and threshold scaling (steps ratios around 1.5).
    ratios = [out[k] for k in out if k.endswith("_steps_over_theory")]
    out["max_steps_over_theory"] = round(max(ratios), 4)
    out["min_steps_over_theory"] = round(min(ratios), 4)
    out["all_exact_recovery"] = bool(
        out["total_exact_recoveries"] == out["total_trials"]
        and out["total_trials"] ==
            len(CURVES) * len(DIVISORS) * TRIALS_PER_DIVISOR)
    out["scaling_consistent"] = bool(
        out["min_steps_over_theory"] <= 2.0
        and out["max_steps_over_theory"] <= 2.0)
    out["ok"] = bool(
        out["violations"] == 0
        and out["all_curves_certified"]
        and out["all_exact_recovery"]
        and out["scaling_consistent"]
        and out["p1_group_verifications_ok"] == out["total_trials"]
        and out["pd_group_verifications_ok"] == out["total_trials"])
    print("T-11248 R1146.H3 Cheon two-stage vs no-auxiliary BSGS benchmark")
    for curve in CURVES:
        pref = f"curve{curve['name']}_{curve['p']}"
        print(f"curve {curve['name']} p={curve['p']} r={curve['r']} "
              f"certified={out[pref+'_certified']}")
        for d in DIVISORS:
            cp = f"{pref}_d{d}"
            print(f"  d={d:4d} theory={out[cp+'_theory_sqrt']:8.4f} "
                  f"steps={out[cp+'_mean_bsgs_steps']:9.3f} "
                  f"steps/th={out[cp+'_steps_over_theory']:6.3f} "
                  f"ec_ops={out[cp+'_mean_ec_ops']:10.3f} "
                  f"rec={out[cp+'_recoveries']}/{out[cp+'_trials']}")
    print(f"trials={out['total_exact_recoveries']}/{out['total_trials']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
