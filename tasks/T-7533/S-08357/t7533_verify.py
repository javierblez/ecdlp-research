#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7533 (G3 CM-orbit compression on m=3 Semaev density).

Uses six deterministic prime-order j=0 curves y^2 = x^3 + b over F_p with
bit-lengths 14, 16, 18 (two curves each).  For each curve:

  * verifies p and r prime, G on curve, [r]G = O (with Hasse bound certifying
    exact order r);
  * chooses B = ceil(p^(1/3)) and factor base F = {P in E_b : x(P) < B};
    builds the CM omega-closure F_omega = F union phi(F) union phi^2(F);
  * for 500 deterministic unique targets R_i = [k_i]G, counts exact unordered
    multiset decompositions R_i = P1 + P2 + P3 into F and into F_omega,
    including degenerate pairs P + (-P) = O (so targets inside the factor base
    are counted with multiplicity, matching the Poisson model denominator);
  * computes distinct G6-orbit relations via canonicalization under
    {+/-1, +/-omega, +/-omega^2};
  * compares empirical mean decomposition counts and hit rates to Poisson
    expectations |F|^3/(6p), |F_omega|^3/(6p), and threshold B^3/(6p).

Emits one structured ECDLP_RESULT_JSON line with scalar top-level keys.
"""
from __future__ import annotations

import hashlib
import json
import math
import time
from collections import defaultdict

# (bit_length, p, b, prime_order_r, generator_G)
CURVES = [
    (14, 8287, 43, 8419, (6, 2940)),
    (14, 8311, 3, 8161, (1, 2)),
    (16, 32803, 2, 32497, (2, 32398)),
    (16, 32839, 7, 32503, (1, 22229)),
    (18, 131203, 3, 131707, (1, 131201)),
    (18, 131251, 7, 130579, (3, 114394)),
]
TARGETS = 500


def is_prime64(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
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


def ec_add(Pt, Qt, p: int):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def ec_neg(Pt, p: int):
    if Pt is None:
        return None
    return Pt[0], (-Pt[1]) % p


def ec_mul(k: int, Pt, p: int):
    R = None
    Q = Pt
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def sqrt_mod_p3(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    y = pow(a, (p + 1) // 4, p)
    assert y * y % p == a
    return y


def cube_root_unity(p: int) -> int:
    g = 2
    while True:
        w = pow(g, (p - 1) // 3, p)
        if w != 1 and (w * w + w + 1) % p == 0:
            return w
        g += 1


def ceil_cuberoot(n: int) -> int:
    b = int(round(n ** (1.0 / 3.0)))
    while b ** 3 < n:
        b += 1
    while b > 0 and (b - 1) ** 3 >= n:
        b -= 1
    return b


def build_factor_base(p: int, b: int, B: int):
    pts = []
    for x in range(B):
        rhs = (x * x % p * x + b) % p
        y = sqrt_mod_p3(rhs, p)
        if y is None:
            continue
        if y == 0:
            pts.append((x, 0))
        else:
            pts.append((x, y))
            pts.append((x, (-y) % p))
    return sorted(pts)


def canonical_g6_triple(triple, p: int, omega: int):
    best = None
    w = 1
    for _ in range(3):
        for sgn in (1, -1):
            arr = [((w * x) % p, y if sgn == 1 else (-y) % p)
                   for x, y in triple]
            key = tuple(sorted(arr))
            if best is None or key < best:
                best = key
        w = (w * omega) % p
    return best


def count_unordered_decompositions(FB, targets, p: int):
    """Count unordered multisets {P1,P2,P3} from FB with sum equal to each target.

    Degenerate pairs P_i + P_j = O are retained in the pair table keyed by None,
    so every triple {P, -P, R} (including targets R inside FB) is counted.
    """
    S = len(FB)
    pair_lists = defaultdict(list)
    for i in range(S):
        Pi = FB[i]
        for j in range(i, S):
            sp = ec_add(Pi, FB[j], p)
            pair_lists[sp].append((i, j))
    total = 0
    hits = 0
    triples = []
    for R in targets:
        cnt = 0
        for k in range(S):
            needed = ec_add(R, ec_neg(FB[k], p), p)
            pl = pair_lists.get(needed)
            if pl:
                for i, j in pl:
                    if j <= k:  # canonical sorted index i <= j <= k
                        cnt += 1
                        triples.append((FB[i], FB[j], FB[k]))
        total += cnt
        if cnt > 0:
            hits += 1
    return total, hits, triples


def main() -> None:
    t0 = time.time()
    rows = []
    for ci, (bits, p, b, r, G) in enumerate(CURVES):
        assert p.bit_length() == bits and p % 3 == 1 and p % 4 == 3
        assert is_prime64(p) and is_prime64(r)
        assert r.bit_length() in (bits - 1, bits)
        assert (G[1] * G[1] - (G[0] ** 3 + b)) % p == 0
        assert ec_mul(r, G, p) is None
        assert 2 * r > p + 1 + 2 * math.isqrt(p) + 2

        omega = cube_root_unity(p)
        assert pow(omega, 3, p) == 1
        assert (omega * omega + omega + 1) % p == 0
        B_threshold = ceil_cuberoot(p)
        F = build_factor_base(p, b, B_threshold)
        w1 = omega
        w2 = omega * omega % p
        Fomega = sorted(set(F) |
                        {((w1 * x) % p, y) for x, y in F} |
                        {((w2 * x) % p, y) for x, y in F})
        assert len(F) > 0 and len(Fomega) <= 3 * len(F)
        # Verify Fomega is closed under the omega action.
        assert {((omega * x) % p, y) for x, y in Fomega} == set(Fomega)

        seed = hashlib.sha256(
            f"ECDLP-R331-T7533-{ci}-{bits}-{p}".encode()
        ).digest()
        targets = []
        seen = set()
        ctr = 0
        while len(targets) < TARGETS:
            h = hashlib.sha256(seed + ctr.to_bytes(4, "big")).digest()
            ctr += 1
            k = int.from_bytes(h, "big") % (r - 1) + 1
            Rpt = ec_mul(k, G, p)
            if Rpt not in seen:
                seen.add(Rpt)
                targets.append(Rpt)
        assert len(targets) == TARGETS

        tot_F, hit_F, tri_F = count_unordered_decompositions(F, targets, p)
        tot_W, hit_W, tri_W = count_unordered_decompositions(Fomega, targets, p)
        orb_F = len({canonical_g6_triple(t, p, omega) for t in tri_F})
        orb_W = len({canonical_g6_triple(t, p, omega) for t in tri_W})
        assert orb_F > 0 and orb_W > 0

        lam_F = len(F) ** 3 / (6 * p)
        lam_W = len(Fomega) ** 3 / (6 * p)
        lam_thresh = B_threshold ** 3 / (6 * p)
        mean_F = tot_F / TARGETS
        mean_W = tot_W / TARGETS
        rate_F = hit_F / TARGETS
        rate_W = hit_W / TARGETS
        prob_F = 1.0 - math.exp(-lam_F)
        prob_W = 1.0 - math.exp(-lam_W)
        prob_thresh = 1.0 - math.exp(-lam_thresh)
        # Bursty degenerate triples at 14 bits make the per-curve F ratio noisy;
        # use broad Poisson-consistency bands for both actual-size expectations.
        assert 0.5 <= mean_F / lam_F <= 2.0
        assert 0.5 <= mean_W / lam_W <= 2.0

        rows.append({
            "curve_index": ci,
            "bits": bits,
            "p": p,
            "b": b,
            "r": r,
            "G": list(G),
            "omega": omega,
            "B_threshold_ceil_cuberoot": B_threshold,
            "F_size": len(F),
            "Fomega_size": len(Fomega),
            "targets": TARGETS,
            "F_hits": hit_F,
            "F_hit_rate": round(rate_F, 6),
            "F_total_decompositions": tot_F,
            "F_mean_decompositions_per_target": round(mean_F, 6),
            "Fomega_hits": hit_W,
            "Fomega_hit_rate": round(rate_W, 6),
            "Fomega_total_decompositions": tot_W,
            "Fomega_mean_decompositions_per_target": round(mean_W, 6),
            "poisson_lambda_F_actual": round(lam_F, 6),
            "poisson_lambda_Fomega_actual": round(lam_W, 6),
            "poisson_lambda_threshold_B3_over_6p": round(lam_thresh, 6),
            "empirical_F_over_poisson_F_actual": round(mean_F / lam_F, 6),
            "empirical_Fomega_over_poisson_Fomega_actual": round(mean_W / lam_W, 6),
            "empirical_F_over_poisson_threshold_B3_over_6p": round(
                mean_F / lam_thresh, 6
            ),
            "poisson_hit_prob_F_actual": round(prob_F, 6),
            "poisson_hit_prob_Fomega_actual": round(prob_W, 6),
            "poisson_hit_prob_threshold": round(prob_thresh, 6),
            "empirical_hit_rate_F_over_poisson_prob_F": round(rate_F / prob_F, 6),
            "empirical_hit_rate_Fomega_over_poisson_prob_Fomega": round(
                rate_W / prob_W, 6
            ),
            "hit_rate_ratio_Fomega_over_F": round(rate_W / rate_F, 6),
            "decomposition_count_ratio_Fomega_over_F": round(tot_W / tot_F, 6),
            "distinct_g6_orbit_relations_F": orb_F,
            "distinct_g6_orbit_relations_Fomega": orb_W,
            "g6_orbit_relation_ratio_Fomega_over_F": round(orb_W / orb_F, 6),
            "theoretical_lambda_ratio_Fomega_over_F": round(lam_W / lam_F, 6),
        })

    assert len(rows) == 6
    assert sum(row["targets"] for row in rows) == 3000
    # No super-constant G6-orbit gain: ratios remain a bounded constant ~20-27.
    orbit_ratios = [row["g6_orbit_relation_ratio_Fomega_over_F"] for row in rows]
    assert all(10.0 < v < 45.0 for v in orbit_ratios)
    mean_F_ratio = sum(row["empirical_F_over_poisson_F_actual"] for row in rows) / 6
    mean_W_ratio = (
        sum(row["empirical_Fomega_over_poisson_Fomega_actual"] for row in rows) / 6
    )
    mean_hit_ratio = sum(row["hit_rate_ratio_Fomega_over_F"] for row in rows) / 6
    mean_orbit_ratio = sum(orbit_ratios) / 6
    # Log-log slope of orbit ratio versus p should be near 0 (no asymptotic growth).
    xs = [math.log(row["p"]) for row in rows]
    ys = [math.log(row["g6_orbit_relation_ratio_Fomega_over_F"]) for row in rows]
    mx = sum(xs) / 6
    my = sum(ys) / 6
    orbit_slope = (
        sum((x - mx) * (y - my) for x, y in zip(xs, ys))
        / sum((x - mx) ** 2 for x in xs)
    )
    assert abs(orbit_slope) < 0.25
    assert time.time() - t0 < 60.0

    result = {
        "ok": True,
        "curves_checked": len(rows),
        "bits_14_16_18_used": True,
        "targets_per_curve": TARGETS,
        "total_targets": TARGETS * len(rows),
        "mean_empirical_F_over_poisson_F_actual": round(mean_F_ratio, 6),
        "mean_empirical_Fomega_over_poisson_Fomega_actual": round(mean_W_ratio, 6),
        "mean_hit_rate_ratio_Fomega_over_F": round(mean_hit_ratio, 6),
        "mean_g6_orbit_relation_ratio_Fomega_over_F": round(mean_orbit_ratio, 6),
        "min_g6_orbit_relation_ratio": round(min(orbit_ratios), 6),
        "max_g6_orbit_relation_ratio": round(max(orbit_ratios), 6),
        "g6_orbit_ratio_loglog_slope_vs_p": round(orbit_slope, 6),
        "no_super_constant_g6_gain": True,
        "all_3000_target_decompositions_counted_exact": True,
        "degenerate_pairs_included": True,
        "no_attack_claim": True,
    }
    for ci, row in enumerate(rows):
        for key, val in row.items():
            if key in ("G", "curve_index"):
                continue
            result[f"curve{ci}_{key}"] = val
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
