#!/usr/bin/env python3
"""T-7673: hexagonal-Voronoi-disk vs Babai-box 2D GLV-MITM calibration.

Pure-stdlib, deterministic.  Uses two synthetic j=0 pseudo-Mersenne prime-order
curves (20-bit and 24-bit).  For each curve and 30 blind targets, solves the
DLP with a 2D GLV-MITM search over (a) the axis-aligned Babai coefficient box
from the coordinate projection bound (9*k_i^2 <= 4*r) and (b) the exact
hexagonal Voronoi disk 3*eNorm(k1,k2) <= r.  All recovered scalars are
verified by [k_rec]G = Q.  Only scalar/count/ratio fields are emitted in
ECDLP_RESULT_JSON; no timing values are included.
"""

import json
import math


class RNG:
    def __init__(self, seed):
        self.s = seed & ((1 << 64) - 1)

    def next(self):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return self.s

    def randrange(self, n):
        return self.next() % n


def is_prime_mr(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add0(P, Q, p):
    """Affine addition on y^2 = x^3 + b (a = 0)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul0(k, P, p):
    if k < 0:
        if P is None:
            return None
        return ec_mul0(-k, (P[0], (-P[1]) % p), p)
    R = None
    base = P
    while k > 0:
        if k & 1:
            R = ec_add0(R, base, p)
        k >>= 1
        if k:
            base = ec_add0(base, base, p)
    return R


def neg_point(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def e_norm(x, y):
    return x * x - x * y + y * y


def min_enorm4_rect(xlo, xhi, ylo, yhi):
    """Exact `4 * min eNorm(x,y)` over the real rectangle [xlo,xhi]x[ylo,yhi]."""
    if xlo <= 0 <= xhi and ylo <= 0 <= yhi:
        return 0
    vals = []
    for x in (xlo, xhi):
        if 2 * ylo <= x <= 2 * yhi:
            vals.append(3 * x * x)
        else:
            y = ylo if x < 2 * ylo else yhi
            vals.append(4 * (y * y - x * y + x * x))
    for y in (ylo, yhi):
        if 2 * xlo <= y <= 2 * xhi:
            vals.append(3 * y * y)
        else:
            x = xlo if y < 2 * xlo else xhi
            vals.append(4 * (x * x - x * y + y * y))
    return min(vals)


def ceil_div(n, d):
    return -((-n) // d)


def build_baby(G, phiG, p, s, lam, r):
    table = {}
    pb = None
    for b in range(s):
        cur = pb
        for a in range(s):
            if cur not in table:
                table[cur] = (a + b * lam) % r
            cur = ec_add0(cur, G, p)
        pb = ec_add0(pb, phiG, p)
    return table


def build_giant(curve, B, s, method):
    p, r, G, lam = curve["p"], curve["r"], curve["G"], curve["lam"]
    u_min = ceil_div(-B - (s - 1), s)
    u_max = B // s
    v_min = u_min
    v_max = u_max
    stepG = ec_mul0(s % r, G, p)
    stepPhi = ec_mul0((s * lam) % r, G, p)
    # Initialize row base at v_min
    pv = ec_mul0((s * v_min * lam) % r, G, p)
    giant = []
    cells_checked = 0
    cells_selected = 0
    for v in range(v_min, v_max + 1):
        pu = ec_mul0((s * u_min) % r, G, p) if v == v_min else None
        # Rather than recompute row per v, maintain row start via incremental add.
        if v == v_min:
            cur = ec_add0(pv, pu, p)
        else:
            # update previous row start by stepPhi
            cur = ec_add0(prev_row_start, stepPhi, p)
        row_start = cur
        prev_row_start = row_start
        for u in range(u_min, u_max + 1):
            cells_checked += 1
            if method == "box":
                include = True
            else:
                min4 = min_enorm4_rect(s * u, s * u + s - 1, s * v, s * v + s - 1)
                include = (3 * min4 <= 4 * r)
            if include:
                cells_selected += 1
                high_scalar = (s * u + s * v * lam) % r
                giant.append((neg_point(cur, p), high_scalar))
            cur = ec_add0(cur, stepG, p)
        pv = ec_add0(pv, stepPhi, p) if v != v_max else pv
    return giant, cells_checked, cells_selected


def setup_method(curve, method):
    p, r, G, lam, beta = (
        curve["p"],
        curve["r"],
        curve["G"],
        curve["lam"],
        curve["beta"],
    )
    B = math.isqrt((4 * r) // 9) + 1
    L = 2 * B + 1
    if method == "box":
        area_est = L * L
    else:
        area_est = 2.0 * math.pi * r / (3.0 * math.sqrt(3.0))
    s = max(2, int(round(area_est ** 0.25)))
    phiG = ((beta * G[0]) % p, G[1])
    baby = build_baby(G, phiG, p, s, lam, r)
    giant, cells_checked, cells_selected = build_giant(curve, B, s, method)
    return {
        "B": B,
        "s": s,
        "baby": baby,
        "giant": giant,
        "cells_checked": cells_checked,
        "cells_selected": cells_selected,
        "search_work": s * s + cells_selected,
    }


def mitm_solve(curve, Q, setup):
    p, r = curve["p"], curve["r"]
    G = curve["G"]
    baby = setup["baby"]
    giant = setup["giant"]
    steps = 0
    found = None
    for neg_high, high_scalar in giant:
        steps += 1
        cand = ec_add0(Q, neg_high, p)
        if cand in baby:
            low_scalar = baby[cand]
            candidate = (low_scalar + high_scalar) % r
            if found is None and ec_mul0(candidate, G, p) == Q:
                found = candidate
    return found, steps


def main():
    curves = [
        {
            "name": "20bit",
            "p": 1048423,       # 2^20 - 153
            "r": 1046701,
            "b": 6,
            "G": (1, 997607),
            "lam": 779703,
            "beta": 183762,
            "gamma": (1180, 541),
            "bits": 20,
            "seed_base": 0x76730020,
        },
        {
            "name": "24bit",
            "p": 16777213,      # 2^24 - 3
            "r": 16770451,
            "b": 7,
            "G": (6, 8949508),
            "lam": 14401602,
            "beta": 5097910,
            "gamma": (4715, 2046),
            "bits": 24,
            "seed_base": 0x76730024,
        },
    ]
    violations = 0
    curves_certified = 0
    total_targets = {"box": 0, "hex": 0}
    recovered = {"box": 0, "hex": 0}
    total_steps = {"box": 0, "hex": 0}
    total_setup_work = {"box": 0, "hex": 0}
    total_storage = {"box": 0, "hex": 0}
    per_curve = {}
    all_steps_true = True
    all_verified = True
    all_curves_ok = True
    trials_per_curve = 30

    for cv in curves:
        p, r, b, G = cv["p"], cv["r"], cv["b"], cv["G"]
        lam, beta, gamma = cv["lam"], cv["beta"], cv["gamma"]
        p_prime = is_prime_mr(p)
        r_prime = is_prime_mr(r)
        disc_ok = ((27 * b * b) % p) != 0
        G_on = (G[1] * G[1] - (G[0] ** 3 + b)) % p == 0
        rG_zero = ec_mul0(r, G, p) is None
        lam_ok = (lam * lam + lam + 1) % r == 0
        beta_ok = pow(beta, 3, p) == 1 and beta != 1
        phiG = ((beta * G[0]) % p, G[1])
        phi_matches = ec_mul0(lam, G, p) == phiG
        gamma_ok = e_norm(*gamma) == r
        curve_ok = (
            p_prime
            and r_prime
            and disc_ok
            and G_on
            and rG_zero
            and lam_ok
            and beta_ok
            and phi_matches
            and gamma_ok
        )
        all_curves_ok &= curve_ok
        if not curve_ok:
            violations += 1
        else:
            curves_certified += 1
        print(
            f"CURVE {cv['name']} p={p} r={r} b={b} G={G} p_prime={p_prime} "
            f"r_prime={r_prime} disc={disc_ok} G_on={G_on} [r]G=O={rG_zero} "
            f"lam_ok={lam_ok} beta_ok={beta_ok} phi_matches={phi_matches} "
            f"gamma_norm={gamma_ok}"
        )
        setups = {
            "box": setup_method(cv, "box"),
            "hex": setup_method(cv, "hex"),
        }
        for method in ("box", "hex"):
            st = setups[method]
            total_setup_work[method] += st["search_work"]
            total_storage[method] += st["s"] * st["s"]
            print(
                f"SETUP curve={cv['name']} method={method} B={st['B']} "
                f"s={st['s']} baby_table={st['s']*st['s']} "
                f"cells_checked={st['cells_checked']} "
                f"giant_cells={st['cells_selected']} "
                f"search_work={st['search_work']}"
            )
        curve_recovered = {"box": 0, "hex": 0}
        curve_steps = {"box": 0, "hex": 0}
        seed_base = cv["seed_base"]
        for t in range(trials_per_curve):
            seed = seed_base + t
            rng = RNG(seed ^ 0x5EEDBEEF)
            secret = 1 + rng.randrange(r - 1)
            Q = ec_mul0(secret, G, p)
            trial_ok = True
            row = {}
            for method in ("box", "hex"):
                found, steps = mitm_solve(cv, Q, setups[method])
                total_targets[method] += 1
                total_steps[method] += steps
                curve_steps[method] += steps
                ok = (
                    found is not None
                    and found == secret
                    and ec_mul0(found, G, p) == Q
                )
                if ok:
                    recovered[method] += 1
                    curve_recovered[method] += 1
                else:
                    all_verified = False
                    trial_ok = False
                    violations += 1
                row[method] = (found, steps, ok)
            print(
                f"TARGET curve={cv['name']} trial={t} seed={seed} "
                f"box_found={row['box'][0] is not None} box_steps={row['box'][1]} "
                f"hex_found={row['hex'][0] is not None} hex_steps={row['hex'][1]} "
                f"verified={trial_ok}"
            )
        setup_box = setups["box"]
        setup_hex = setups["hex"]
        box_work = setup_box["search_work"]
        hex_work = setup_hex["search_work"]
        per_curve[f"{cv['name']}_box_baby"] = setup_box["s"] * setup_box["s"]
        per_curve[f"{cv['name']}_hex_baby"] = setup_hex["s"] * setup_hex["s"]
        per_curve[f"{cv['name']}_box_giant"] = setup_box["cells_selected"]
        per_curve[f"{cv['name']}_hex_giant"] = setup_hex["cells_selected"]
        per_curve[f"{cv['name']}_box_search_work"] = box_work
        per_curve[f"{cv['name']}_hex_search_work"] = hex_work
        per_curve[f"{cv['name']}_box_mean_steps"] = round(
            curve_steps["box"] / trials_per_curve, 4
        )
        per_curve[f"{cv['name']}_hex_mean_steps"] = round(
            curve_steps["hex"] / trials_per_curve, 4
        )
        per_curve[f"{cv['name']}_work_ratio_box_over_hex"] = round(
            box_work / hex_work, 6
        )
        per_curve[f"{cv['name']}_storage_ratio_box_over_hex"] = round(
            (setup_box["s"] * setup_box["s"]) / (setup_hex["s"] * setup_hex["s"]),
            6,
        )
        per_curve[f"{cv['name']}_mean_steps_ratio_box_over_hex"] = round(
            (curve_steps["box"] / trials_per_curve)
            / (curve_steps["hex"] / trials_per_curve),
            6,
        )
        per_curve[f"{cv['name']}_recovered_box"] = curve_recovered["box"]
        per_curve[f"{cv['name']}_recovered_hex"] = curve_recovered["hex"]

    work_ratio_overall = total_setup_work["box"] / total_setup_work["hex"]
    storage_ratio_overall = total_storage["box"] / total_storage["hex"]
    steps_ratio_overall = total_steps["box"] / total_steps["hex"]
    strict_improvement = (
        work_ratio_overall > 1.0
        and storage_ratio_overall > 1.0
        and steps_ratio_overall > 1.0
    )
    if not strict_improvement:
        violations += 1
    out = {
        "ok": violations == 0
        and curves_certified == 2
        and all_curves_ok
        and all_verified
        and recovered["box"] == 60
        and recovered["hex"] == 60,
        "violations": violations,
        "curves_checked": len(curves),
        "curves_certified": curves_certified,
        "trials_per_curve": trials_per_curve,
        "total_targets_box": total_targets["box"],
        "total_targets_hex": total_targets["hex"],
        "recovered_box": recovered["box"],
        "recovered_hex": recovered["hex"],
        "all_recovered_verified": all_verified,
        "total_steps_box": total_steps["box"],
        "total_steps_hex": total_steps["hex"],
        "total_search_work_box": total_setup_work["box"],
        "total_search_work_hex": total_setup_work["hex"],
        "total_baby_storage_box": total_storage["box"],
        "total_baby_storage_hex": total_storage["hex"],
        "work_ratio_box_over_hex": round(work_ratio_overall, 6),
        "storage_ratio_box_over_hex": round(storage_ratio_overall, 6),
        "mean_steps_ratio_box_over_hex": round(steps_ratio_overall, 6),
        "strict_constant_factor_gain": strict_improvement,
        "omega_sqrt_r_barrier_no_sub_sqrt_claim": True,
        "named_curve_parameters_used": False,
    }
    out.update(per_curve)
    print(
        "LABEL: O(1) constant-factor search-space calibration only; "
        "no sub-sqrt(r) ECDLP speedup or general security claim."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
