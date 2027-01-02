#!/usr/bin/env python3
"""
Independent pure-standard-library verifier for T-11020.

Second-order Z/p^3Z formal-group defect d2([k]P) and canonical r-torsion
lift coordinate delta2([k]P) on four non-anomalous prime-order curves,
for Lift A (a,b) and Lift B (a+p+p^2, b+p+p^2).

Arithmetic is exact over R = Z/p^3Z.  For the final vertical chord in the
sequential computation of [r]Q, where the two summands reduce to opposite
points mod p, the formal parameter t = -X/Y of the sum is proved and used
exactly as t = (x_2 - x_1)/(y_2 - y_1) mod p^3.  The canonical r-torsion
lift is then obtained by translating the minimal Hensel lift by the unique
E_1 element whose formal parameter cancels [r]Q, using the exact expansion
of E_1 action to second order in the parameter.
"""

import json
import math
import os
import random
import sys
import time

CURVES = [
    ("E1", 131, 2, 11, 127),
    ("E2", 157, 1, 4, 151),
    ("E3", 199, 3, 7, 173),
    ("E4", 251, 2, 34, 239),
]
LIFT_NAMES = ["A", "B"]
N_CONTROLS = 200
SEED_BASE = 11020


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


def sqrt_mod_p(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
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
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def direct_point_count(p, a, b):
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def lexicographically_smallest_point(p, a, b):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = sqrt_mod_p(rhs, p)
        if y is not None:
            return (x, min(y, (-y) % p))
    raise RuntimeError("no affine point")


def fp_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def fp_mul(k, P, a, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = fp_add(R, Q, a, p)
        Q = fp_add(Q, Q, a, p)
        k >>= 1
    return R


def enumerate_multiples(P, r, a, p):
    pts = [None] * r
    cur = P
    seen = set()
    for k in range(1, r):
        if cur is None or cur in seen:
            raise RuntimeError("group enumeration failed")
        seen.add(cur)
        pts[k] = cur
        cur = fp_add(cur, P, a, p)
    if cur is not None:
        raise RuntimeError("[r]P != O")
    return pts


def ec_add_affine(P, Q, a, p):
    """Exact affine addition over Z/p^3Z when reduction denominators are units
    (or also the exact tangent case P == Q).  None encodes O."""
    mod = p ** 3
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 % p == x2 % p:
        if y1 % p == (-y2) % p:
            raise RuntimeError("opposite reductions require formal chord")
        if P != Q:
            raise RuntimeError("same reduction but unequal lifts")
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % mod, -1, mod)) % mod
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % mod, -1, mod)) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)


def formal_t_of_r_multiple(P, r, a, p):
    """Return t([r]P) = -X/Y mod p^3 for affine P lifting a point of prime
    order r != p.  All intermediate multiples 1..r-1 are affine; the final
    addition is a vertical chord whose exact formal parameter is dx/dy."""
    mod = p ** 3
    A = P
    for _m in range(2, r):
        A = ec_add_affine(A, P, a, p)
    xA, yA = A
    xP, yP = P
    if xA % p != xP % p or (yA + yP) % p != 0:
        raise RuntimeError("final chord is not vertical")
    dx = (xP - xA) % mod
    dy = (yP - yA) % mod
    if dx % p != 0 or dy % p == 0:
        raise RuntimeError("unexpected final chord valuations")
    t = (dx * pow(dy, -1, mod)) % mod
    return t


def hensel_lift_y(x0, y0, a_tilde, b_tilde, p):
    mod = p ** 3
    rhs = (x0 * x0 * x0 + a_tilde * x0 + b_tilde) % mod
    y = y0 % mod
    inv2y = pow((2 * y) % mod, -1, mod)
    for _ in range(3):
        y = (y - (y * y - rhs) * inv2y) % mod
    return (x0 % mod, y)


def translate_by_E1(P, s, a_tilde, p):
    """Exact P + T where T in E_1(Z/p^3Z) has formal parameter s in pZ/p^3Z.
    Derived from the line through P and (-s:1:0)."""
    mod = p ** 3
    x, y = P
    s %= mod
    f = (3 * x * x + a_tilde) % mod
    s2 = (s * s) % mod
    x_new = (x + 2 * s * y + s2 * f) % mod
    y_new = (y + s * f + 6 * x * y * s2) % mod
    return (x_new, y_new)


def lag1_circular(seq):
    n = len(seq)
    mean = sum(seq) / n
    centered = [v - mean for v in seq]
    den = sum(v * v for v in centered)
    if den == 0:
        return 0.0
    num = sum(centered[i] * centered[(i + 1) % n] for i in range(n))
    return num / den


def pearson_with_k(seq):
    n = len(seq)
    mean_x = sum(seq) / n
    mean_k = (n + 1) / 2.0
    num = 0.0
    den_x = 0.0
    den_k = 0.0
    for i, v in enumerate(seq):
        k = i + 1
        dx = v - mean_x
        dk = k - mean_k
        num += dx * dk
        den_x += dx * dx
        den_k += dk * dk
    if den_x == 0.0 or den_k == 0.0:
        return 0.0
    return num / math.sqrt(den_x * den_k)


def chi2_uniform(values, p):
    n = len(values)
    counts = [0] * p
    for v in values:
        counts[v] += 1
    expected = n / p
    return sum((c - expected) ** 2 for c in counts) / expected


def mean_pstdev(vals):
    m = sum(vals) / len(vals)
    var = sum((v - m) ** 2 for v in vals) / len(vals)
    return m, math.sqrt(var)


def zscore(obs, ctrl):
    m, sd = mean_pstdev(ctrl)
    if sd == 0.0:
        return 0.0 if obs == m else float("inf")
    return (obs - m) / sd


def analyze_sequence(seq, p, curve_idx, lift_idx, seq_idx):
    rng = random.Random(SEED_BASE + 1000 * curve_idx + 100 * lift_idx + 10 * seq_idx)
    obs_lag = lag1_circular(seq)
    obs_corr = pearson_with_k(seq)
    obs_chi2 = chi2_uniform(seq, p)
    n = len(seq)

    lag_ctrl = []
    corr_ctrl = []
    for _ in range(N_CONTROLS):
        perm = list(seq)
        rng.shuffle(perm)
        lag_ctrl.append(lag1_circular(perm))
        corr_ctrl.append(pearson_with_k(perm))

    chi_ctrl = []
    for _ in range(N_CONTROLS):
        draw = [rng.randrange(p) for _ in range(n)]
        chi_ctrl.append(chi2_uniform(draw, p))

    lag_z = zscore(obs_lag, lag_ctrl)
    corr_z = zscore(obs_corr, corr_ctrl)
    chi_z = zscore(obs_chi2, chi_ctrl)
    return {
        "lag1": {
            "observed": obs_lag,
            "control_mean": mean_pstdev(lag_ctrl)[0],
            "control_std": mean_pstdev(lag_ctrl)[1],
            "z": lag_z,
        },
        "corr_k": {
            "observed": obs_corr,
            "control_mean": mean_pstdev(corr_ctrl)[0],
            "control_std": mean_pstdev(corr_ctrl)[1],
            "z": corr_z,
        },
        "chi2_uniform": {
            "observed": obs_chi2,
            "control_mean": mean_pstdev(chi_ctrl)[0],
            "control_std": mean_pstdev(chi_ctrl)[1],
            "z": chi_z,
        },
        "nonconstant": len(set(seq)) > 1,
    }



def secondary_symmetry_respecting_chi2(seq, p, curve_idx, lift_idx, seq_idx):
    """Diagnostic only: null draws the free half uniformly from F_p and mirrors
    each value at k and r-k, preserving the exact negation symmetry delta2(r-k)=delta2(k)."""
    n = len(seq)
    rng = random.Random(SEED_BASE + 900000 + 1000 * curve_idx + 100 * lift_idx + 10 * seq_idx)
    obs = chi2_uniform(seq, p)
    ctrl = []
    half = n // 2
    for _ in range(N_CONTROLS):
        vals = []
        for _j in range(half):
            v = rng.randrange(p)
            vals.append(v)
            vals.append(v)
        ctrl.append(chi2_uniform(vals, p))
    m, sd = mean_pstdev(ctrl)
    z = 0.0 if sd == 0.0 and obs == m else (float("inf") if sd == 0.0 else (obs - m) / sd)
    return {"observed": obs, "control_mean": m, "control_std": sd, "z": z}

def main():
    t0 = time.time()
    results = {
        "task": "T-11020",
        "seed_base": SEED_BASE,
        "n_controls": N_CONTROLS,
        "curves": {},
        "z_scores": [],
        "violations": [],
        "max_abs_z": 0.0,
    }
    total_point_lifts = 0
    total_hensel_violations = 0
    total_psi_violations = 0
    total_torsion_violations = 0
    total_negation_violations = 0

    for ci, (name, p, a, b, r) in enumerate(CURVES):
        mod = p ** 3
        curve_rec = {
            "name": name,
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "trace": p + 1 - r,
            "p_prime": is_prime(p),
            "r_prime": is_prime(r),
            "non_anomalous": r != p,
            "discriminant_mod_p": (4 * a * a * a + 27 * b * b) % p,
            "point_count": direct_point_count(p, a, b),
            "lifts": {},
        }
        if not curve_rec["p_prime"] or not curve_rec["r_prime"]:
            results["violations"].append(f"{name}: primality failure")
        if curve_rec["discriminant_mod_p"] == 0:
            results["violations"].append(f"{name}: singular curve")
        if curve_rec["point_count"] != r:
            results["violations"].append(
                f"{name}: point count {curve_rec['point_count']} != {r}"
            )
        if abs((p + 1 - r)) > 2 * math.isqrt(p) + 1:
            results["violations"].append(f"{name}: Hasse bound failure")
        curve_rec["hasse_ok"] = abs(p + 1 - r) <= 2 * math.sqrt(p) + 1

        P = lexicographically_smallest_point(p, a, b)
        curve_rec["generator"] = [P[0], P[1]]
        if fp_mul(r, P, a, p) is not None:
            results["violations"].append(f"{name}: [r]P != O")
        pts = enumerate_multiples(P, r, a, p)
        if any(q[1] % p == 0 for q in pts[1:]):
            results["violations"].append(f"{name}: unexpected y=0 point")

        for li, lift_name in enumerate(LIFT_NAMES):
            if lift_name == "A":
                a_tilde, b_tilde = a % mod, b % mod
            else:
                a_tilde = (a + p + p * p) % mod
                b_tilde = (b + p + p * p) % mod
            lift_rec = {
                "lift": lift_name,
                "a_tilde": a_tilde,
                "b_tilde": b_tilde,
                "n_points": r - 1,
                "stats": {},
            }
            d2_seq = []
            delta2_seq = []
            delta1_seq = []
            hensel_bad = 0
            psi_bad = 0
            torsion_bad = 0
            curve_bad = 0
            reduction_bad = 0
            u = pow(r, -1, p * p)

            for k in range(1, r):
                x0, y0 = pts[k]
                Qtilde = hensel_lift_y(x0, y0, a_tilde, b_tilde, p)
                xh, yh = Qtilde
                if (yh * yh - (xh * xh * xh + a_tilde * xh + b_tilde)) % mod != 0:
                    hensel_bad += 1
                if xh % p != x0 or yh % p != y0:
                    hensel_bad += 1

                tR = formal_t_of_r_multiple(Qtilde, r, a_tilde, p)
                if tR % p != 0 or not (0 <= tR < mod):
                    psi_bad += 1
                psi = (tR // p) % (p * p)
                d1 = psi % p
                d2 = (psi // p) % p
                d2_seq.append(d2)

                # Canonical r-torsion lift: subtract [u]([r]Qtilde).
                # In E_1, t([u]R) = u*tR mod p^3, so add -[u]R.
                s = (-u * tR) % mod
                if s % p != 0:
                    psi_bad += 1
                Qt = translate_by_E1(Qtilde, s, a_tilde, p)
                xt, yt = Qt
                if (yt * yt - (xt * xt * xt + a_tilde * xt + b_tilde)) % mod != 0:
                    curve_bad += 1
                if xt % p != x0 or yt % p != y0:
                    reduction_bad += 1
                if formal_t_of_r_multiple(Qt, r, a_tilde, p) != 0:
                    torsion_bad += 1

                if (xt - x0) % p != 0:
                    reduction_bad += 1
                d1_tor = ((xt - x0) // p) % p
                d2_tor = ((xt - x0) // (p * p)) % p
                delta1_seq.append(d1_tor)
                delta2_seq.append(d2_tor)
                total_point_lifts += 1

            # Negation symmetry delta2([r-k]P) == delta2([k]P)
            neg_bad = 0
            delta1_neg_bad = 0
            for k in range(1, r):
                if delta2_seq[k - 1] != delta2_seq[(r - k) - 1]:
                    neg_bad += 1
                if delta1_seq[k - 1] != delta1_seq[(r - k) - 1]:
                    delta1_neg_bad += 1

            total_hensel_violations += hensel_bad
            total_psi_violations += psi_bad
            total_torsion_violations += torsion_bad + curve_bad + reduction_bad
            total_negation_violations += neg_bad

            lift_rec["violations"] = {
                "hensel": hensel_bad,
                "psi_t_range": psi_bad,
                "torsion_curve_reduction": torsion_bad + curve_bad + reduction_bad,
                "negation_delta2": neg_bad,
                "negation_delta1_extra": delta1_neg_bad,
            }
            lift_rec["d2_nonconstant"] = len(set(d2_seq)) > 1
            lift_rec["delta2_nonconstant"] = len(set(delta2_seq)) > 1

            for si, (seq_name, seq) in enumerate(
                [("d2", d2_seq), ("delta2", delta2_seq)]
            ):
                rec = analyze_sequence(seq, p, ci, li, si)
                if seq_name == "delta2":
                    rec["chi2_uniform_symmetry_respecting"] = secondary_symmetry_respecting_chi2(
                        seq, p, ci, li, si
                    )
                lift_rec["stats"][seq_name] = rec
                for stat_name in ("lag1", "corr_k", "chi2_uniform"):
                    z = rec[stat_name]["z"]
                    entry = {
                        "curve": name,
                        "lift": lift_name,
                        "sequence": seq_name,
                        "statistic": stat_name,
                        "observed": rec[stat_name]["observed"],
                        "z": z,
                    }
                    results["z_scores"].append(entry)
                    if abs(z) > results["max_abs_z"]:
                        results["max_abs_z"] = abs(z)
                    if abs(z) >= 3.0:
                        results["violations"].append(
                            f"{name}/{lift_name}/{seq_name}/{stat_name}: |z|={abs(z):.6f} >= 3.0"
                        )

            if hensel_bad or psi_bad or torsion_bad or curve_bad or reduction_bad or neg_bad:
                results["violations"].append(
                    f"{name}/{lift_name}: algebraic violations "
                    f"{lift_rec['violations']}"
                )
            curve_rec["lifts"][lift_name] = lift_rec

        results["curves"][name] = curve_rec

    algebraic_ok = (
        total_hensel_violations == 0
        and total_psi_violations == 0
        and total_torsion_violations == 0
        and total_negation_violations == 0
    )
    hypothesis_supported = algebraic_ok and results["max_abs_z"] < 3.0
    results["totals"] = {
        "point_lifts": total_point_lifts,
        "hensel_violations": total_hensel_violations,
        "psi_violations": total_psi_violations,
        "torsion_curve_reduction_violations": total_torsion_violations,
        "negation_delta2_violations": total_negation_violations,
        "z_score_count": len(results["z_scores"]),
    }
    results["algebraic_ok"] = algebraic_ok
    results["hypothesis_supported"] = hypothesis_supported
    results["runtime_s"] = round(time.time() - t0, 3)

    # Save full detailed artifact next to the script (also keeps stdout compact).
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results_t11020.json")
    try:
        with open(out_path, "w") as f:
            json.dump(results, f, indent=1)
    except OSError:
        pass

    compact = {
        "ok": algebraic_ok,
        "hypothesis_supported": hypothesis_supported,
        "point_lifts": total_point_lifts,
        "algebraic_violations": len(results["violations"]) - sum(
            1 for v in results["violations"] if "|z|=" in v
        ),
        "max_abs_z": round(results["max_abs_z"], 6),
        "z_score_count": len(results["z_scores"]),
        "z_violations": sum(1 for v in results["violations"] if "|z|=" in v),
        "runtime_s": results["runtime_s"],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(compact, sort_keys=True))
    return 0 if algebraic_ok else 1


if __name__ == "__main__":
    sys.exit(main())
