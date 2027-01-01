#!/usr/bin/env python3
"""T-10868: Exact spectral invariants and L^2-mixing pseudorandomness of
low-x Cayley graphs on six certified prime-order elliptic curves.

Pure deterministic computation.  All comments and output are in English.
"""

import json
import math
import random
import sys
import time

import numpy as np

CURVES = [
    (1009, 14, 1013),
    (1511, 22, 1571),
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (4001, 27, 4019),
]
N_CONTROLS = 40
SEED_ROOT = 10868
INVARIANT_TOL = 1e-9
SYM_TOL = 1e-12
Z_CURVE_CUT = 3.0
Z_POOL_CUT = 2.5


def is_prime(n: int) -> bool:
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


class Curve:
    def __init__(self, p: int, b: int):
        self.p = p
        self.b = b

    def on_curve(self, pt) -> bool:
        if pt is None:
            return True
        x, y = pt
        p = self.p
        return (y * y - (x * x * x + x + self.b)) % p == 0

    def neg(self, pt):
        if pt is None:
            return None
        return (pt[0], (-pt[1]) % self.p)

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
            # Point doubling
            lam = ((3 * x1 * x1 + 1) * pow(2 * y1, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k: int, P):
        R = None
        A = P
        while k > 0:
            if k & 1:
                R = self.add(R, A)
            A = self.add(A, A)
            k >>= 1
        return R

    def count_points(self) -> int:
        p = self.p
        b = self.b
        count = 1  # point at infinity
        for x in range(p):
            v = (x * x * x + x + b) % p
            if v == 0:
                count += 1
            elif pow(v, (p - 1) // 2, p) == 1:
                count += 2
        return count


def sqrt_map(p: int):
    roots = {}
    for y in range(p):
        sq = (y * y) % p
        if sq not in roots:
            roots[sq] = y
    return roots


def spectral_values(reps, cos_table, r, m):
    ks = np.arange(r, dtype=np.int64)
    acc = np.zeros(r, dtype=np.float64)
    for n in reps:
        acc += cos_table[(ks * n) % r]
    return acc / float(m)


def check_invariants(lam, r, d, mu_lower=None):
    violations = []
    lam0_err = abs(float(lam[0]) - 1.0)
    if lam0_err >= SYM_TOL:
        violations.append("lambda_0")
    reflected = np.concatenate((lam[:1], lam[1:][::-1]))
    sym_err = float(np.max(np.abs(lam - reflected)))
    if sym_err >= SYM_TOL:
        violations.append("symmetry")
    parseval_err = abs(float(np.sum(lam * lam)) - r / float(d))
    if parseval_err >= INVARIANT_TOL:
        violations.append("parseval")
    mu = float(np.max(np.abs(lam[1:])))
    bound = math.sqrt((r - d) / float(d * (r - 1)))
    if mu + 1e-12 < bound:
        violations.append("mu_lower_bound")
    m3 = float(np.sum(lam[1:] ** 6))
    return violations, lam0_err, sym_err, parseval_err, mu, m3, bound


def main():
    t0 = time.time()
    curve_records = []
    all_violations = []
    per_curve_stats = []

    for p, b, r in CURVES:
        E = Curve(p, b)
        assert is_prime(p) and is_prime(r), "p and r must be prime"
        n_pts = E.count_points()
        assert n_pts == r, f"point count mismatch for p={p}: {n_pts} != {r}"

        # Choose a generator P: any nonzero point on a prime-order curve.
        P = None
        for x in range(p):
            v = (x * x * x + x + b) % p
            if v == 0:
                cand = (x, 0)
                if E.on_curve(cand):
                    P = cand
                    break
            elif pow(v, (p - 1) // 2, p) == 1:
                for y in range(p):
                    if (y * y - v) % p == 0:
                        cand = (x, y)
                        P = cand
                        break
                if P is not None:
                    break
        assert P is not None, "no nonzero point found"
        assert E.mul(r, P) is None, "P does not annihilate under [r]"
        assert E.mul(1, P) == P and P is not None
        # Since r is prime and P != O, ord(P) = r automatically.

        # Exact discrete-log table [k]P for k = 0 .. r-1.
        log_table = {}
        cur = None
        for k in range(r):
            assert cur not in log_table, "multiples of P not distinct"
            log_table[cur] = k
            cur = E.add(cur, P)
        assert cur is None, "[r]P is not O"
        assert len(log_table) == r

        # Exact square-root lookup in F_p.
        roots = sqrt_map(p)
        assert len(roots) == (p + 1) // 2

        # m_p = floor(2 log_2 r_p) = floor(log_2(r_p^2)) exactly.
        m = (r * r).bit_length() - 1
        d = 2 * m
        assert 2 * m == d

        # Low-x symmetric generating set S_p: first m x-values with nonzero square.
        lowx_X = []
        lowx_y = []
        lowx_reps = []
        seen_pairs = set()
        x = 0
        while len(lowx_reps) < m:
            assert x < p, "not enough quadratic-residue x values below p"
            v = (x * x * x + x + b) % p
            if v != 0 and pow(v, (p - 1) // 2, p) == 1:
                y = roots[v]
                pt = (x, y)
                assert E.on_curve(pt), "low-x point not on curve"
                n = log_table[pt]
                assert E.mul(n, P) == pt, "dlog verification failed"
                assert E.mul((r - n) % r, P) == E.neg(pt), "negative dlog failed"
                pair_key = min(n, (r - n) % r)
                assert pair_key not in seen_pairs, "duplicate inverse pair"
                seen_pairs.add(pair_key)
                lowx_X.append(x)
                lowx_y.append(y)
                lowx_reps.append(n)
            x += 1
        assert len(lowx_reps) == m and len(set(lowx_X)) == m
        # Full set S_p contains both (x, y) and (x, -y), so size is 2m = d.
        S_points = []
        for xx, yy in zip(lowx_X, lowx_y):
            S_points.append((xx, yy))
            S_points.append((xx, (-yy) % p))
        assert len(set(S_points)) == d and all(E.on_curve(q) for q in S_points)

        # Precompute exact cosine table for this curve.
        angles = (2.0 * np.pi / float(r)) * np.arange(r, dtype=np.float64)
        cos_table = np.cos(angles)

        # Low-x spectrum.
        lam_low = spectral_values(lowx_reps, cos_table, r, m)
        viol, lam0_err, sym_err, parseval_err, mu_low, m3_low, bound = check_invariants(
            lam_low, r, d
        )
        if viol:
            all_violations.append({"curve": p, "kind": "lowx", "violations": viol})

        # 40 deterministically seeded matched random symmetric controls.
        rng = random.Random(SEED_ROOT * 100000 + p)
        pair_choices = list(range(1, (r - 1) // 2 + 1))
        assert len(pair_choices) == (r - 1) // 2
        ctrl_mu = []
        ctrl_m3 = []
        curve_violation_count = len(viol)
        for ci in range(N_CONTROLS):
            reps = rng.sample(pair_choices, m)
            assert len(set(reps)) == m
            # Verify the symmetric control points and exact logs.
            ctrl_points = []
            for a in reps:
                pos = E.mul(a, P)
                neg = E.neg(pos)
                assert pos is not None and neg is not None and pos != neg
                assert E.mul(r - a, P) == neg
                ctrl_points.extend([pos, neg])
            assert len(set(ctrl_points)) == d
            lam_c = spectral_values(reps, cos_table, r, m)
            vc, _, _, _, mu_c, m3_c, _ = check_invariants(lam_c, r, d)
            curve_violation_count += len(vc)
            if vc:
                all_violations.append(
                    {"curve": p, "kind": f"control_{ci}", "violations": vc}
                )
            ctrl_mu.append(mu_c)
            ctrl_m3.append(m3_c)

        ctrl_mu_arr = np.array(ctrl_mu, dtype=np.float64)
        ctrl_m3_arr = np.array(ctrl_m3, dtype=np.float64)
        mean_mu = float(np.mean(ctrl_mu_arr))
        std_mu = float(np.std(ctrl_mu_arr, ddof=0))
        mean_m3 = float(np.mean(ctrl_m3_arr))
        std_m3 = float(np.std(ctrl_m3_arr, ddof=0))
        z_mu = (mu_low - mean_mu) / std_mu if std_mu > 0 else float("inf")
        z_m3 = (m3_low - mean_m3) / std_m3 if std_m3 > 0 else float("inf")

        rec = {
            "p": p,
            "b": b,
            "r": r,
            "group_order_certified": n_pts == r,
            "r_prime": is_prime(r),
            "m": m,
            "d": d,
            "lowx_x": lowx_X,
            "lowx_dlogs_signed": lowx_reps,
            "mu_lowx": mu_low,
            "m3_lowx": m3_low,
            "mu_control_mean": mean_mu,
            "mu_control_std_ddof0": std_mu,
            "m3_control_mean": mean_m3,
            "m3_control_std_ddof0": std_m3,
            "z_mu": z_mu,
            "z_m3": z_m3,
            "mu_lower_bound": bound,
            "lowx_invariant_errors": {
                "lambda0": lam0_err,
                "symmetry": sym_err,
                "parseval": parseval_err,
            },
            "control_invariant_violations": curve_violation_count,
        }
        per_curve_stats.append(rec)
        curve_records.append(
            {
                "p": p,
                "r": r,
                "d": d,
                "lowx_mu": mu_low,
                "lowx_m3": m3_low,
                "z_mu": z_mu,
                "z_m3": z_m3,
            }
        )

    z_mu_list = [rec["z_mu"] for rec in per_curve_stats]
    z_m3_list = [rec["z_m3"] for rec in per_curve_stats]
    Z_pool_mu = float(sum(z_mu_list) / math.sqrt(len(z_mu_list)))
    Z_pool_m3 = float(sum(z_m3_list) / math.sqrt(len(z_m3_list)))

    thresholds_ok = (
        all(abs(z) <= Z_CURVE_CUT for z in z_mu_list)
        and all(abs(z) <= Z_CURVE_CUT for z in z_m3_list)
        and abs(Z_pool_mu) <= Z_POOL_CUT
        and abs(Z_pool_m3) <= Z_POOL_CUT
    )
    invariant_ok = len(all_violations) == 0
    certified_ok = all(
        rec["group_order_certified"] and rec["r_prime"] and rec["control_invariant_violations"] == 0
        for rec in per_curve_stats
    )
    verdict = "supports" if (thresholds_ok and invariant_ok and certified_ok) else "refutes"

    result = {
        "ok": True,
        "verdict": verdict,
        "curves": per_curve_stats,
        "invariant_violation_count": len(all_violations),
        "invariant_violations": all_violations,
        "Z_pool_mu": Z_pool_mu,
        "Z_pool_m3": Z_pool_m3,
        "max_abs_z_mu": max(abs(z) for z in z_mu_list),
        "max_abs_z_m3": max(abs(z) for z in z_m3_list),
        "thresholds_ok": thresholds_ok,
        "elapsed_seconds": time.time() - t0,
    }
    print(json.dumps(result, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "verdict": verdict}, sort_keys=True))


if __name__ == "__main__":
    main()
