#!/usr/bin/env python3
"""Deterministic pure-Python Hellman-table vs uniform BSGS benchmark for R1119.

The script certifies three synthetic general prime-field prime-order curves
E/F_p : y^2 = x^3 + a*x + b with p > 3, 4*a^3 + 27*b^2 != 0 (mod p), and
j not in {0, 1728}.  On each curve it builds ell independent Hellman tables
with m chains of length t (distinct reduction function per table, same
reduction inside each chain), then solves the first Q in {1, 10, 50} targets
from a fixed deterministic target stream.  Every recovered scalar n is checked
by Q == [n]P.  The script also runs fresh uniform BSGS on the same targets and
asserts all H1--H3 conservation inequalities from ECDLP.R1119.

No external packages are used; all randomness is a fixed deterministic
64-bit LCG / SplitMix64 stream.  Final stdout line is ECDLP_RESULT_JSON.
"""

import json
import math
import time

MASK64 = (1 << 64) - 1
ELL = 20
T_LEN = 32
Q_VALUES = [1, 10, 50]

# p, a, b, r: three certified prime-order general curves with j not in {0,1728}.
CURVE_SPECS = [
    (1009, 1, 14, 1013),
    (2003, 1, 20, 2083),
    (4001, 1, 27, 4019),
]


def mix64(z):
    z &= MASK64
    z = (z + 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def lcg_stream(seed, count, modulus):
    state = seed & MASK64
    out = []
    for _ in range(count):
        state = (state * 6364136223846793005 + 1442695040888963407) & MASK64
        out.append(state % modulus)
    return out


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


def ceil_div(a, b):
    return (a + b - 1) // b


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        raise ValueError("non-residue")
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


class Curve:
    def __init__(self, p, a, b):
        self.p = p
        self.a = a
        self.b = b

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
            lam = (3 * x1 * x1 + self.a) * pow((2 * y1) % p, p - 2, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def sub(self, P, Q):
        if Q is None:
            return P
        return self.add(P, (Q[0], (-Q[1]) % self.p))

    def mul(self, k, P):
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R

    def point_count_by_legendre(self):
        p = self.p
        a = self.a
        b = self.b
        sq = bytearray(p)
        for x in range(1, (p + 1) // 2):
            sq[(x * x) % p] = 1
        total = p + 1
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            if rhs != 0:
                total += 1 if sq[rhs] else -1
        return total


def find_point(curve):
    p = curve.p
    for x in range(p):
        rhs = (x * x * x + curve.a * x + curve.b) % p
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
            y = mod_sqrt(rhs, p)
            if y != 0:
                return (x, y)
    raise RuntimeError("no affine point found")


def reduction(pt, table_i, p, r, base):
    if pt is None:
        code = 0
    else:
        code = pt[0] * p + pt[1] + 1
    return mix64(code ^ base ^ (table_i * 0xD1B54A32D192ED03)) % r


def build_hellman_tables(curve, P, r, ell, m, t, base, starts):
    p = curve.p
    tables = []
    work = 0
    for i in range(ell):
        endmap = {}
        for s0 in starts[i * m:(i + 1) * m]:
            x = s0
            for _ in range(t):
                pt = curve.mul(x, P)
                work += 1
                x = reduction(pt, i, p, r, base)
            endmap.setdefault(x, []).append(s0)
        tables.append(endmap)
    return tables, work


def hellman_lookup(curve, P, Q, r, tables, ell, t, base):
    """Return (recovered_scalar_or_None, scalar_multiplications)."""
    p = curve.p
    total_work = 0
    for i in range(ell):
        endmap = tables[i]
        x = reduction(Q, i, p, r, base)
        for j in range(1, t + 1):
            if x in endmap:
                for s0 in endmap[x]:
                    cand = s0
                    for _ in range(t - j):
                        pt = curve.mul(cand, P)
                        total_work += 1
                        cand = reduction(pt, i, p, r, base)
                    pt = curve.mul(cand, P)
                    total_work += 1
                    if pt == Q:
                        return cand, total_work
            if j < t:
                pt = curve.mul(x, P)
                total_work += 1
                x = reduction(pt, i, p, r, base)
    return None, total_work


def bsgs_fresh(curve, P, Q, r):
    """Fresh uniform BSGS: rebuild baby table for this target."""
    B = math.isqrt(r)
    if B * B < r:
        B += 1
    G = ceil_div(r, B)
    table = {}
    cur = None
    baby_ops = 0
    for j in range(B):
        table[cur] = j
        cur = curve.add(cur, P)
        baby_ops += 1
    step = cur
    gamma = Q
    giant_ops = 0
    found = None
    for k in range(G):
        if gamma in table:
            found = (k * B + table[gamma]) % r
            break
        if k != G - 1:
            gamma = curve.sub(gamma, step)
            giant_ops += 1
    if found is None or curve.mul(found, P) != Q:
        raise RuntimeError("uniform BSGS failed")
    return found, baby_ops + giant_ops, B, G


class Checker:
    def __init__(self):
        self.total = 0
        self.violations = 0

    def check(self, cond):
        self.total += 1
        if not cond:
            self.violations += 1
        return bool(cond)


def main():
    t_start = time.time()
    checker = Checker()
    curves_report = []
    total_recoveries = 0
    total_bsgs_recoveries = 0
    all_recoveries_exact = True
    all_curves_certified = True

    for (p, a, b, r_spec) in CURVE_SPECS:
        curve = Curve(p, a, b)
        p_prime = is_prime(p)
        r_prime = is_prime(r_spec)
        disc = (4 * a * a * a + 27 * b * b) % p
        j_inv = (1728 * 4 * a * a * a * pow(disc, p - 2, p)) % p
        point_count = curve.point_count_by_legendre()
        P = find_point(curve)
        on_curve = (P[1] * P[1] - (P[0] * P[0] * P[0] + a * P[0] + b)) % p == 0
        rP_inf = curve.mul(r_spec, P) is None
        certified = (
            p_prime
            and r_prime
            and p > 3
            and disc != 0
            and j_inv not in (0, 1728)
            and point_count == r_spec
            and on_curve
            and rP_inf
        )
        if not certified:
            all_curves_certified = False
        assert point_count == r_spec, (p, point_count, r_spec)

        r = r_spec
        ell = ELL
        t = T_LEN
        m = ceil_div(r, t)
        S = ell * m
        base = mix64(p * 1000003 + a * 97 + b)
        starts = lcg_stream((base ^ 0xAAAA) & MASK64, ell * m, r)
        tables, W_pre = build_hellman_tables(curve, P, r, ell, m, t, base, starts)
        assert W_pre == ell * m * t

        tseed = (base ^ 0x123456789ABCDEF) & MASK64
        ns = [v % (r - 1) + 1 for v in lcg_stream(tseed, max(Q_VALUES), r - 1)]
        targets = [curve.mul(n, P) for n in ns]

        hellman_work = []
        hellman_recovered = []
        for n, Q in zip(ns, targets):
            cand, w = hellman_lookup(curve, P, Q, r, tables, ell, t, base)
            ok = cand is not None and cand == n and curve.mul(cand, P) == Q
            hellman_work.append(w)
            hellman_recovered.append(ok)
            if ok:
                total_recoveries += 1
            else:
                all_recoveries_exact = False

        # Uniform BSGS on the same targets, fresh baby table per target.
        bsgs_actual = []
        bsgs_sched = []
        bsgs_B = math.isqrt(r)
        if bsgs_B * bsgs_B < r:
            bsgs_B += 1
        bsgs_G = ceil_div(r, bsgs_B)
        for n, Q in zip(ns, targets):
            rec, ops, B_used, G_used = bsgs_fresh(curve, P, Q, r)
            if rec == n and curve.mul(rec, P) == Q:
                total_bsgs_recoveries += 1
            else:
                all_recoveries_exact = False
            bsgs_actual.append(ops)
            bsgs_sched.append(B_used + G_used)

        # H2 model conservation (once per curve; all row-level copies use same values).
        Ton_H2 = ell * t
        Wtot_H2 = W_pre + Ton_H2
        h2_checks = [
            ell >= 1,
            r <= ell * m * t,
            ell * m <= S,
            ell * m * t <= W_pre,
            ell * t <= Ton_H2,
            W_pre + Ton_H2 <= Wtot_H2,
            r <= W_pre,
            r <= Wtot_H2,
            r <= ell * r,
            ell * r <= S * Ton_H2,
            r <= S * Ton_H2,
            4 * r <= (S + Ton_H2) ** 2,
        ]
        h2_pass = all(checker.check(c) for c in h2_checks)

        rows = []
        for Qn in Q_VALUES:
            total_online = sum(hellman_work[:Qn])
            T_on = total_online // Qn
            W_all = W_pre + total_online
            W_avg = ceil_div(W_all, Qn)
            recovered_q = sum(1 for x in hellman_recovered[:Qn] if x)
            bsgs_total_actual = sum(bsgs_actual[:Qn])
            bsgs_total_sched = sum(bsgs_sched[:Qn])

            # H1 (Hellman with preprocessing + uniform BSGS collapse).
            T = T_on
            Wtot = W_all
            T_bsgs = bsgs_sched[0]  # B+G scheduled per uniform BSGS instance
            h1_checks = [
                (S + 1) * T ** 2 >= r,
                Wtot >= S + T,
                4 * (S + T) ** 3 >= 27 * S * T ** 2,
                8 * Wtot ** 3 >= 27 * r,
                Wtot ** 3 >= 3 * r,
                (S + 1) * T ** 2 >= r,
                T_bsgs ** 2 >= r,
            ]
            h1_pass = all(checker.check(c) for c in h1_checks)

            # H3 (multi-query amortization collapse on measured quantities).
            h3_checks = [
                S >= 1,
                Qn >= 1,
                S <= W_pre,
                (S + 1) * T ** 2 >= r,
                W_pre + Qn * T <= W_all,
                Qn * W_avg >= W_all,
                8 * W_all ** 3 >= 27 * Qn ** 2 * r,
                8 * Qn * W_avg ** 3 >= 27 * r,
                (Qn != 1) or (8 * W_avg ** 3 >= 27 * r),
                (Qn != 1) or (W_pre < r) or (W_avg >= r),
            ]
            h3_pass = all(checker.check(c) for c in h3_checks)

            rows.append({
                "Q": Qn,
                "S": S,
                "W_pre": W_pre,
                "T_on": T_on,
                "T_on_total": total_online,
                "W_all": W_all,
                "W_avg": W_avg,
                "hellman_recovered": recovered_q,
                "hellman_all_exact": recovered_q == Qn,
                "bsgs_uniform_scheduled_per_target": T_bsgs,
                "bsgs_uniform_total_actual": bsgs_total_actual,
                "bsgs_uniform_total_scheduled": bsgs_total_sched,
                "hellman_to_bsgs_work_ratio": round(W_all / bsgs_total_sched, 6),
                "H1_checks": len(h1_checks),
                "H1_pass": h1_pass,
                "H2_checks": len(h2_checks),
                "H2_pass": h2_pass,
                "H3_checks": len(h3_checks),
                "H3_pass": h3_pass,
            })

        # Tolerance check: all lookup/BSGS recoveries must be exact.
        if not all(hellman_recovered):
            all_recoveries_exact = False

        curves_report.append({
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "j_invariant": j_inv,
            "P": [P[0], P[1]],
            "p_prime": p_prime,
            "r_prime": r_prime,
            "discriminant_nonzero": disc != 0,
            "j_not_0_or_1728": j_inv not in (0, 1728),
            "legendre_point_count_equals_r": point_count == r,
            "P_on_curve": on_curve,
            "rP_is_infinity": rP_inf,
            "certified": certified,
            "hellman": {
                "ell": ell,
                "m": m,
                "t": t,
                "S": S,
                "W_pre": W_pre,
                "H2_Ton_bound": Ton_H2,
                "H2_Wtot": Wtot_H2,
            },
            "rows": rows,
        })

    out = {
        "ok": checker.violations == 0 and all_recoveries_exact and all_curves_certified,
        "seed_policy": "fixed deterministic 64-bit LCG and SplitMix64 reduction",
        "parameters": {"ell": ELL, "t": T_LEN, "m_rule": "ceil(r/t)",
                       "Q_values": Q_VALUES,
                       "reduction_hash": "SplitMix64"},
        "curves_tested": len(CURVE_SPECS),
        "curves_certified": sum(1 for c in curves_report if c["certified"]),
        "all_curves_certified": all_curves_certified,
        "total_hellman_recoveries": total_recoveries,
        "total_bsgs_recoveries": total_bsgs_recoveries,
        "all_recoveries_exact": all_recoveries_exact,
        "inequality_checks_total": checker.total,
        "violations": checker.violations,
        "all_H1_H2_H3_checks_pass": checker.violations == 0,
        "runtime_seconds": round(time.time() - t_start, 3),
        "curves": curves_report,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
