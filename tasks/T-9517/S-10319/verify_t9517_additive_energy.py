#!/usr/bin/env python3
"""
T-9517 Verification Script:
Additive Energy E(F_B) and Doubling Constant |F_B + F_B|/|F_B| of x-Interval Subsets
on Certified Prime-Order Elliptic Curves E/F_p vs. Negation-Symmetric Random Subsets and APs.

Pure Python standard library, deterministic (SEED = 9517), timing-free flat ECDLP_RESULT_JSON.
"""

import json
import math
import random
import sys
import time

SEED = 9517
SIZES = (40, 80, 120)
N_RAND = 20


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def sqrt_mod(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    """Strictly unreduced binary double-and-add scalar multiplication (no k %= r)."""
    if k < 0:
        raise ValueError("k must be nonnegative")
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def count_points(a: int, b: int, p: int) -> int:
    total = 1
    for x in range(p):
        total += 1 + legendre((x * x * x + a * x + b) % p, p)
    return total


def j_invariant(a: int, b: int, p: int) -> int:
    disc = (4 * a * a * a + 27 * b * b) % p
    if disc == 0:
        raise ValueError("singular curve")
    return (1728 * 4 * a * a * a * pow(disc, -1, p)) % p


def find_generator(a: int, b: int, p: int, r: int):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if legendre(rhs, p) == 1:
            y = sqrt_mod(rhs, p)
            P = (x, y)
            if not ec_on_curve(P, a, b, p):
                raise RuntimeError("point not on curve")
            if ec_mul(r, P, a, p) is not None:
                raise RuntimeError("[r]P != O")
            if ec_mul(r - 1, P, a, p) != (x, (-y) % p):
                raise RuntimeError("[r-1]P != -P")
            return P
    raise RuntimeError("no generator found")


def energy_and_doubling_ec(pts, a: int, p: int):
    """Direct affine Weierstrass O(k^2) computation of E(S) and |S + S|."""
    counts = {}
    for u in pts:
        for v in pts:
            s = ec_add(u, v, a, p)
            counts[s] = counts.get(s, 0) + 1
    energy = sum(c * c for c in counts.values())
    return energy, len(counts)


def energy_and_doubling_mod(idxs, r: int):
    """Exact O(k^2) computation of E(S) and |S + S| in Z/rZ via certified log_P."""
    counts = {}
    for u in idxs:
        for v in idxs:
            s = (u + v) % r
            counts[s] = counts.get(s, 0) + 1
    energy = sum(c * c for c in counts.values())
    return energy, len(counts)


def exact_ap_energy_no_wrap(k: int) -> int:
    """
    Exact closed-form additive energy of S_AP = {+-1, ..., +-m} (k = 2m, 2k < r):
      r(0) = 2m,
      r(+-t) = 2m - 1 - t   for 1 <= t <= m,
      r(+-t) = 2m + 1 - t   for m + 1 <= t <= 2m.
    """
    m = k // 2
    total = (2 * m) ** 2
    for t in range(1, m + 1):
        total += 2 * (2 * m - 1 - t) ** 2
    for t in range(m + 1, 2 * m + 1):
        total += 2 * (2 * m + 1 - t) ** 2
    return total


def select_curves():
    """
    Deterministically select 8 certified prime-order non-anomalous curves spanning [1300, 4001]
    (strictly inside [1009, 4001], above the k=120 group-saturation threshold r_sat ~ 1106):
      - 4 general curves (j not in {0, 1728}) near p ~ 1301, 2100, 3001, 3900
      - 4 j = 0 CM curves (a = 0, p = 1 mod 3) near p ~ 1301, 2100, 3001, 3900
    Plus 2 boundary saturation-diagnostic curves at p = 1009 (1 general, 1 j = 0).
    """
    gen_targets = [1301, 2100, 3001, 3900]
    j0_targets = [1301, 2100, 3001, 3900]
    curves = []

    for lo in gen_targets:
        found = None
        for p in range(lo, 4002):
            if not is_prime(p):
                continue
            for a in range(1, 20):
                for b in range(1, 20):
                    if (4 * a * a * a + 27 * b * b) % p == 0:
                        continue
                    j = j_invariant(a, b, p)
                    if j in (0, 1728 % p):
                        continue
                    r = count_points(a, b, p)
                    if r != p and is_prime(r):
                        found = (p, a, b, r, j, "general")
                        break
                if found is not None:
                    break
            if found is not None:
                break
        if found is None:
            raise RuntimeError(f"no general curve from {lo}")
        curves.append(found)

    for lo in j0_targets:
        found = None
        for p in range(lo, 4002):
            if not is_prime(p) or p % 3 != 1:
                continue
            for b in range(1, 50):
                r = count_points(0, b, p)
                if r != p and is_prime(r):
                    found = (p, 0, b, r, 0, "j0")
                    break
            if found is not None:
                break
        if found is None:
            raise RuntimeError(f"no j=0 curve from {lo}")
        curves.append(found)

    # Boundary saturation diagnostic at p = 1009
    sat_curves = []
    for a in range(1, 20):
        found = None
        for b in range(1, 20):
            if (4 * a * a * a + 27 * b * b) % 1009 == 0:
                continue
            j = j_invariant(a, b, 1009)
            if j in (0, 1728 % 1009):
                continue
            r = count_points(a, b, 1009)
            if r != 1009 and is_prime(r):
                found = (1009, a, b, r, j, "general_sat")
                break
        if found is not None:
            sat_curves.append(found)
            break
    for b in range(1, 50):
        r = count_points(0, b, 1009)
        if r != 1009 and is_prime(r):
            sat_curves.append((1009, 0, b, r, 0, "j0_sat"))
            break

    return curves, sat_curves


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    curves, sat_curves = select_curves()

    violations = 0
    trivial_floor_checks = 0
    ec_iso_cross_checks = 0
    ap_closed_form_checks = 0

    cell_records = []
    sat_records = []

    print("=== T-9517: ADDITIVE ENERGY & DOUBLING CONSTANT OF x-INTERVAL SUBSETS F_B ===")
    for idx, (p, a, b, r, j, kind) in enumerate(curves + sat_curves):
        is_sat = kind.endswith("_sat")
        base_kind = "j0" if kind.startswith("j0") else "general"
        # Certify prime p, prime r != p, Hasse bound, nonzero discriminant, unreduced [r]P = O
        if not (1009 <= p <= 4001 and is_prime(p) and is_prime(r) and r != p):
            violations += 1
        if abs(p + 1 - r) > 2 * math.isqrt(p) + 1:
            violations += 1
        if (4 * a * a * a + 27 * b * b) % p == 0:
            violations += 1
        if base_kind == "j0" and (a != 0 or j != 0 or p % 3 != 1):
            violations += 1
        if base_kind == "general" and j in (0, 1728 % p):
            violations += 1

        P = find_generator(a, b, p, r)

        # Enumerate full group E(F_p) \ {O} to build certified isomorphism log_P: E(F_p) -> Z/rZ
        idx_to_pt = [None] * r
        x_to_pair_idxs = {}
        Q = P
        for k_step in range(1, r):
            idx_to_pt[k_step] = Q
            x = Q[0]
            if x not in x_to_pair_idxs:
                x_to_pair_idxs[x] = [k_step]
            else:
                x_to_pair_idxs[x].append(k_step)
            Q = ec_add(Q, P, a, p)
        if Q is not None:
            violations += 1

        # Verify every x on curve has exactly 2 opposite points {k, r-k} (since r is odd prime)
        sorted_xs = sorted(x_to_pair_idxs.keys())
        if len(sorted_xs) != (r - 1) // 2:
            violations += 1
        for x in sorted_xs:
            pair = x_to_pair_idxs[x]
            if len(pair) != 2 or (pair[0] + pair[1]) != r:
                violations += 1

        for k in SIZES:
            m = k // 2
            trivial_floor = 3 * k * k - 2 * k

            # 1. Canonical x-interval subset F_B: first k/2 x-coordinates with both +-y
            fb_idxs = []
            for x in sorted_xs[:m]:
                fb_idxs.extend(x_to_pair_idxs[x])
            fb_pts = [idx_to_pt[t] for t in fb_idxs]

            E_fb_ec, sum_fb_ec = energy_and_doubling_ec(fb_pts, a, p)
            E_fb_mod, sum_fb_mod = energy_and_doubling_mod(fb_idxs, r)
            ec_iso_cross_checks += 1
            if E_fb_ec != E_fb_mod or sum_fb_ec != sum_fb_mod:
                violations += 1
            trivial_floor_checks += 1
            if E_fb_ec < trivial_floor:
                violations += 1
            doub_fb = sum_fb_ec / k

            # 2. 20 matched negation-symmetric random subsets S_rand of size k
            rand_energies = []
            rand_doublings = []
            for trial in range(N_RAND):
                chosen_xs = rng.sample(sorted_xs, m)
                rand_idxs = []
                for x in chosen_xs:
                    rand_idxs.extend(x_to_pair_idxs[x])
                E_r, sum_r = energy_and_doubling_mod(rand_idxs, r)
                if trial == 0:
                    # Direct Weierstrass cross-check on first random subset of every cell
                    rand_pts = [idx_to_pt[t] for t in rand_idxs]
                    E_r_ec, sum_r_ec = energy_and_doubling_ec(rand_pts, a, p)
                    ec_iso_cross_checks += 1
                    if E_r_ec != E_r or sum_r_ec != sum_r:
                        violations += 1
                trivial_floor_checks += 1
                if E_r < trivial_floor:
                    violations += 1
                rand_energies.append(E_r)
                rand_doublings.append(sum_r / k)

            mean_E_rand = sum(rand_energies) / N_RAND
            var_E_rand = sum((v - mean_E_rand) ** 2 for v in rand_energies) / (N_RAND - 1)
            sd_E_rand = math.sqrt(var_E_rand) if var_E_rand > 0 else 1.0
            z_energy = (E_fb_ec - mean_E_rand) / sd_E_rand

            mean_doub_rand = sum(rand_doublings) / N_RAND
            var_doub_rand = sum((v - mean_doub_rand) ** 2 for v in rand_doublings) / (N_RAND - 1)
            sd_doub_rand = math.sqrt(var_doub_rand) if var_doub_rand > 0 else 1.0
            z_doub = (doub_fb - mean_doub_rand) / sd_doub_rand

            energy_ratio = E_fb_ec / mean_E_rand
            doub_ratio = doub_fb / mean_doub_rand

            # 3. Matched arithmetic progression S_AP = {+-jP : 1 <= j <= k/2}
            ap_idxs = []
            for j_step in range(1, m + 1):
                ap_idxs.append(j_step)
                ap_idxs.append(r - j_step)
            ap_pts = [idx_to_pt[t] for t in ap_idxs]
            E_ap_ec, sum_ap_ec = energy_and_doubling_ec(ap_pts, a, p)
            E_ap_mod, sum_ap_mod = energy_and_doubling_mod(ap_idxs, r)
            ec_iso_cross_checks += 1
            if E_ap_ec != E_ap_mod or sum_ap_ec != sum_ap_mod:
                violations += 1
            # Verify exact closed-form AP energy and |S_AP + S_AP| = 2k + 1
            ap_closed_form_checks += 1
            if E_ap_ec != exact_ap_energy_no_wrap(k) or sum_ap_ec != 2 * k + 1:
                violations += 1
            trivial_floor_checks += 1
            if E_ap_ec < trivial_floor:
                violations += 1
            doub_ap = sum_ap_ec / k
            ap_energy_ratio = E_ap_ec / mean_E_rand

            rec = {
                "kind": base_kind,
                "p": p,
                "a": a,
                "b": b,
                "r": r,
                "k": k,
                "E_fb": E_fb_ec,
                "mean_E_rand": mean_E_rand,
                "energy_ratio": energy_ratio,
                "z_energy": z_energy,
                "doub_fb": doub_fb,
                "mean_doub_rand": mean_doub_rand,
                "doub_ratio": doub_ratio,
                "z_doub": z_doub,
                "E_ap": E_ap_ec,
                "doub_ap": doub_ap,
                "ap_energy_ratio": ap_energy_ratio,
            }
            if is_sat:
                sat_records.append(rec)
            else:
                cell_records.append(rec)

            tag = f"{base_kind}{'*' if is_sat else ''}"
            print(
                f"[{tag:8s}] p={p:4d} (a={a:2d},b={b:2d}) r={r:4d} k={k:3d} | "
                f"E_FB/E_rand={energy_ratio:.4f} (z={z_energy:+.2f}) | "
                f"D_FB/D_rand={doub_ratio:.4f} ({doub_fb:.2f} vs {mean_doub_rand:.2f}, z={z_doub:+.2f}) | "
                f"E_AP/E_rand={ap_energy_ratio:.2f}x (D_AP={doub_ap:.3f})"
            )

    # Pooled summaries
    def pool(recs):
        n = len(recs)
        er = [c["energy_ratio"] for c in recs]
        dr = [c["doub_ratio"] for c in recs]
        ze = [c["z_energy"] for c in recs]
        zd = [c["z_doub"] for c in recs]
        return {
            "n": n,
            "mean_er": sum(er) / n,
            "min_er": min(er),
            "max_er": max(er),
            "stouffer_ze": sum(ze) / math.sqrt(n),
            "mean_dr": sum(dr) / n,
            "min_dr": min(dr),
            "max_dr": max(dr),
            "max_abs_dr_dev": max(abs(v - 1.0) for v in dr),
            "stouffer_zd": sum(zd) / math.sqrt(n),
        }

    p_all = pool(cell_records)
    p_gen = pool([c for c in cell_records if c["kind"] == "general"])
    p_j0 = pool([c for c in cell_records if c["kind"] == "j0"])
    ap_k120 = [c["ap_energy_ratio"] for c in cell_records if c["k"] == 120]
    ap_k80 = [c["ap_energy_ratio"] for c in cell_records if c["k"] == 80]
    ap_k40 = [c["ap_energy_ratio"] for c in cell_records if c["k"] == 40]

    energy_in_band_count = sum(1 for c in cell_records if 0.90 <= c["energy_ratio"] <= 1.10)
    doub_in_5pct_count = sum(1 for c in cell_records if abs(c["doub_ratio"] - 1.0) <= 0.05)
    ap_k120_gt5_count = sum(1 for v in ap_k120 if v > 5.0)

    hypothesis_supported = (
        energy_in_band_count == len(cell_records)
        and doub_in_5pct_count == len(cell_records)
        and ap_k120_gt5_count == len(ap_k120)
    )

    print("\n=== POOLED SUMMARY ===")
    print(
        f"All 24 cells: E_FB/E_rand mean={p_all['mean_er']:.4f} range=[{p_all['min_er']:.4f}, {p_all['max_er']:.4f}] "
        f"({energy_in_band_count}/24 in [0.90,1.10]), Stouffer Z_E={p_all['stouffer_ze']:+.3f}"
    )
    print(
        f"  General (12 cells): mean={p_gen['mean_er']:.4f} [{p_gen['min_er']:.4f}, {p_gen['max_er']:.4f}], "
        f"Z_E={p_gen['stouffer_ze']:+.3f}; D_FB/D_rand mean={p_gen['mean_dr']:.4f} (max|dev|={p_gen['max_abs_dr_dev']:.4f})"
    )
    print(
        f"  j=0 CM  (12 cells): mean={p_j0['mean_er']:.4f} [{p_j0['min_er']:.4f}, {p_j0['max_er']:.4f}], "
        f"Z_E={p_j0['stouffer_ze']:+.3f}; D_FB/D_rand mean={p_j0['mean_dr']:.4f} (max|dev|={p_j0['max_abs_dr_dev']:.4f})"
    )
    print(
        f"Doubling constant D_FB/D_rand: mean={p_all['mean_dr']:.4f} [{p_all['min_dr']:.4f}, {p_all['max_dr']:.4f}] "
        f"({doub_in_5pct_count}/24 within 5%), Stouffer Z_D={p_all['stouffer_zd']:+.3f}"
    )
    print(
        f"AP controls E_AP/E_rand: k=40 mean={sum(ap_k40)/len(ap_k40):.2f}x (min={min(ap_k40):.2f}x), "
        f"k=80 mean={sum(ap_k80)/len(ap_k80):.2f}x (min={min(ap_k80):.2f}x), "
        f"k=120 mean={sum(ap_k120)/len(ap_k120):.2f}x (min={min(ap_k120):.2f}x, {ap_k120_gt5_count}/{len(ap_k120)} > 5.0)"
    )
    sat_k120 = [c["ap_energy_ratio"] for c in sat_records if c["k"] == 120]
    sat_er_all = [c["energy_ratio"] for c in sat_records]
    sat_dr_all = [c["doub_ratio"] for c in sat_records]

    print(
        f"Boundary saturation diagnostic (p=1009, r<=1013 < r_sat~1106): "
        f"E_FB/E_rand in [{min(sat_er_all):.4f}, {max(sat_er_all):.4f}], "
        f"D_FB/D_rand in [{min(sat_dr_all):.4f}, {max(sat_dr_all):.4f}], "
        f"AP k=120 ratios={[round(v, 3) for v in sat_k120]}"
    )
    print(
        f"Checks: ec_iso_cross={ec_iso_cross_checks}, trivial_floor={trivial_floor_checks}, "
        f"ap_closed_form={ap_closed_form_checks}, violations={violations}"
    )

    elapsed_s = time.perf_counter() - t0
    print(f"[timing] elapsed_s={elapsed_s:.4f}", file=sys.stderr)

    result = {
        "ok": (violations == 0) and hypothesis_supported,
        "verdict": "supports" if hypothesis_supported else "refutes",
        "seed": SEED,
        "violations": violations,
        "curves_total": len(curves),
        "curves_general": 4,
        "curves_j0": 4,
        "sat_diag_curves": len(sat_curves),
        "cells_total": len(cell_records),
        "rand_trials_per_cell": N_RAND,
        "ec_iso_cross_checks": ec_iso_cross_checks,
        "trivial_floor_checks": trivial_floor_checks,
        "ap_closed_form_checks": ap_closed_form_checks,
        "energy_in_090_110_count": energy_in_band_count,
        "doub_within_5pct_count": doub_in_5pct_count,
        "ap_k120_gt5_count": ap_k120_gt5_count,
        "pooled_energy_ratio_mean": round(p_all["mean_er"], 6),
        "pooled_energy_ratio_min": round(p_all["min_er"], 6),
        "pooled_energy_ratio_max": round(p_all["max_er"], 6),
        "pooled_energy_stouffer_z": round(p_all["stouffer_ze"], 6),
        "general_energy_ratio_mean": round(p_gen["mean_er"], 6),
        "general_energy_stouffer_z": round(p_gen["stouffer_ze"], 6),
        "j0_energy_ratio_mean": round(p_j0["mean_er"], 6),
        "j0_energy_stouffer_z": round(p_j0["stouffer_ze"], 6),
        "pooled_doub_ratio_mean": round(p_all["mean_dr"], 6),
        "pooled_doub_ratio_min": round(p_all["min_dr"], 6),
        "pooled_doub_ratio_max": round(p_all["max_dr"], 6),
        "pooled_doub_max_abs_dev": round(p_all["max_abs_dr_dev"], 6),
        "pooled_doub_stouffer_z": round(p_all["stouffer_zd"], 6),
        "ap_k40_ratio_mean": round(sum(ap_k40) / len(ap_k40), 6),
        "ap_k80_ratio_mean": round(sum(ap_k80) / len(ap_k80), 6),
        "ap_k120_ratio_mean": round(sum(ap_k120) / len(ap_k120), 6),
        "ap_k120_ratio_min": round(min(ap_k120), 6),
        "ap_k120_ratio_max": round(max(ap_k120), 6),
        "sat_p1009_ap_k120_min": round(min(sat_k120), 6),
        "sat_p1009_ap_k120_max": round(max(sat_k120), 6),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
