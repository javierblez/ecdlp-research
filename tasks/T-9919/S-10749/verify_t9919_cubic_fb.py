#!/usr/bin/env python3
r"""
T-9919 (D-03): Test whether cubic-map factor bases x = t^3 mod p (p = 1 mod 3)
yield excess 3-term relations versus random negation-symmetric factor bases on
4 certified prime-order curves y^2 = x^3 + x + b:
  E0: (p, b, r) = (4003,  18, 4093)
  E1: (p, b, r) = (8011,  33, 7907)
  E2: (p, b, r) = (12007, 28, 12043)
  E3: (p, b, r) = (16033, 21, 16063)

Pure Python stdlib, deterministic seeding (202680 + i per curve i = 0..3),
strictly unreduced EC arithmetic, exact full point count certification,
O(m^2) pair-sum triple count cross-checked against O(m^3) brute-force
enumeration + direct EC point-sum closure on every cubic-base triple.

Scope: factor-base 3-term relation yield at toy sizes; no o(sqrt(r)) ECDLP claim.
"""

import json
import math
import random
import statistics
import sys
import time

CURVES = (
    (4003, 18, 4093),
    (8011, 33, 7907),
    (12007, 28, 12043),
    (16033, 21, 16063),
)
N_CONTROLS = 30
BASE_SEED = 202680


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) >> 1, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(a, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) >> 1, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def full_point_count(a: int, b: int, p: int) -> int:
    total = 1  # point at infinity O
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, (p - 1) >> 1, p) == 1:
            total += 2
    return total


def find_smallest_x_generator(a: int, b: int, p: int):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = mod_sqrt(rhs, p)
        if y is None or y == 0:
            continue
        y_can = min(y, p - y)
        assert 0 < y_can < p / 2
        return (x, y_can)
    raise RuntimeError("No affine point found")


def build_dlog_table(G, a: int, p: int, r: int):
    """Enumerate [1]G .. [r-1]G strictly unreduced and verify [r]G == O."""
    dlog = {}
    cur = G
    for k in range(1, r):
        assert cur is not None and cur not in dlog
        dlog[cur] = k
        cur = ec_add(cur, G, a, p)
    assert cur is None  # strictly unreduced [r]G == O
    assert len(dlog) == r - 1
    return dlog


def count_triples_pairsum(ds, r: int) -> int:
    """
    O(m^2) exact count of unordered distinct-index triples {i, j, k} from
    canonical half-dlogs ds subset {1, ..., (r-1)//2} satisfying
    d_i +- d_j +- d_k == 0 (mod r).
    Each valid unordered triple is counted exactly 3 times across unordered pairs.
    """
    half = (r - 1) // 2
    dset = set(ds)
    assert len(dset) == len(ds)
    hits = 0
    m = len(ds)
    for i in range(m):
        di = ds[i]
        for j in range(i + 1, m):
            dj = ds[j]
            s_plus = di + dj
            if s_plus > half:
                s_plus = r - s_plus
            if s_plus in dset and s_plus != di and s_plus != dj:
                hits += 1
            s_minus = abs(di - dj)
            if s_minus in dset and s_minus != di and s_minus != dj:
                hits += 1
    assert hits % 3 == 0
    return hits // 3


def count_triples_bruteforce(ds, r: int):
    """
    O(m^3) brute-force enumeration of unordered distinct-index triples {i < j < k}
    satisfying d_i +- d_j +- d_k == 0 (mod r). Returns (count, list of index triples).
    """
    m = len(ds)
    triples = []
    for i in range(m):
        d1 = ds[i]
        for j in range(i + 1, m):
            d2 = ds[j]
            for k in range(j + 1, m):
                d3 = ds[k]
                if (
                    (d1 + d2 + d3) % r == 0
                    or (d1 + d2 - d3) % r == 0
                    or (d1 - d2 + d3) % r == 0
                    or (d1 - d2 - d3) % r == 0
                ):
                    triples.append((i, j, k))
    return len(triples), triples


def verify_ec_triple_closure(P1, P2, P3, a: int, p: int) -> bool:
    """Verify directly in E(F_p) that P1 +- P2 +- P3 == O for some sign choice."""
    nP2 = ec_neg(P2, p)
    nP3 = ec_neg(P3, p)
    for Q2 in (P2, nP2):
        s12 = ec_add(P1, Q2, a, p)
        for Q3 in (P3, nP3):
            if ec_add(s12, Q3, a, p) is None:
                return True
    return False


def main():
    t0 = time.perf_counter()
    violations = 0
    per_curve_rows = []
    z_gt_3 = 0
    abs_z_gt_3 = 0
    total_ec_triples_verified = 0

    print("T-9919: Cubic-Map Factor Bases x = t^3 mod p (p = 1 mod 3) vs Random Negation-Symmetric Bases")
    print("=" * 94)

    flat = {
        "base_seed": BASE_SEED,
        "n_controls": N_CONTROLS,
    }

    for idx, (p, b, r) in enumerate(CURVES):
        a = 1
        assert p % 3 == 1 and is_prime(p) and is_prime(r)
        disc = (4 * a * a * a + 27 * b * b) % p
        assert disc != 0
        cnt = full_point_count(a, b, p)
        if cnt != r:
            violations += 1
        G = find_smallest_x_generator(a, b, p)
        dlog = build_dlog_table(G, a, p, r)
        half = (r - 1) // 2

        # Build cubic-map factor base: first m = floor(sqrt(r)) distinct valid x = t^3 mod p (t = 1, 2, ...)
        m = math.isqrt(r)
        fb_xs = []
        fb_pts = []
        fb_ds = []
        seen_x = set()
        t_val = 1
        t_last = 0
        while len(fb_xs) < m:
            if t_val >= p:
                violations += 1
                break
            x = pow(t_val, 3, p)
            if x not in seen_x:
                rhs = (x * x * x + a * x + b) % p
                if rhs != 0 and pow(rhs, (p - 1) >> 1, p) == 1:
                    y = mod_sqrt(rhs, p)
                    y_can = min(y, p - y)
                    P = (x, y_can)
                    d = dlog[P]
                    d_can = min(d, r - d)
                    assert 1 <= d_can <= half
                    seen_x.add(x)
                    fb_xs.append(x)
                    fb_pts.append(P)
                    fb_ds.append(d_can)
                    t_last = t_val
            t_val += 1

        if len(fb_ds) != m or len(set(fb_ds)) != m:
            violations += 1

        # Count 3-term relations via O(m^2) pair-sum AND cross-check via O(m^3) brute force + direct EC closure
        c_cube_pair = count_triples_pairsum(fb_ds, r)
        c_cube_brute, brute_triples = count_triples_bruteforce(fb_ds, r)
        if c_cube_pair != c_cube_brute:
            violations += 1
        for ti, tj, tk in brute_triples:
            if verify_ec_triple_closure(fb_pts[ti], fb_pts[tj], fb_pts[tk], a, p):
                total_ec_triples_verified += 1
            else:
                violations += 1

        # 30 seeded random negation-symmetric control bases (seed 202680 + idx)
        ctrl_seed = BASE_SEED + idx
        rng = random.Random(ctrl_seed)
        pop = range(1, half + 1)
        ctrl_counts = []
        for _ in range(N_CONTROLS):
            sample_ds = rng.sample(pop, m)
            ctrl_counts.append(count_triples_pairsum(sample_ds, r))

        # Also cross-check the first control base with brute force
        rng_chk = random.Random(ctrl_seed)
        first_ctrl_ds = rng_chk.sample(pop, m)
        fc_brute, _ = count_triples_bruteforce(first_ctrl_ds, r)
        if fc_brute != ctrl_counts[0]:
            violations += 1

        mu = statistics.mean(ctrl_counts)
        sigma = statistics.stdev(ctrl_counts)  # sample sd (ddof=1)
        z = (c_cube_pair - mu) / sigma
        expected_random_theory = (4.0 * m * (m - 1) * (m - 2)) / (6.0 * r)

        if c_cube_pair > mu and z > 3.0:
            z_gt_3 += 1
        if abs(z) > 3.0:
            abs_z_gt_3 += 1

        row = {
            "curve_index": idx,
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "p_mod_3": p % 3,
            "full_point_count": cnt,
            "generator_x": G[0],
            "generator_y": G[1],
            "dlog_table_size": len(dlog),
            "m": m,
            "t_max_used": t_last,
            "C_cube": c_cube_pair,
            "C_cube_bruteforce": c_cube_brute,
            "control_seed": ctrl_seed,
            "control_counts": ctrl_counts,
            "mu": round(mu, 4),
            "sigma": round(sigma, 4),
            "z": round(z, 4),
            "theory_expected": round(expected_random_theory, 4),
            "ratio_C_over_mu": round(c_cube_pair / mu, 4),
            "z_gt_3": bool(c_cube_pair > mu and z > 3.0),
        }
        per_curve_rows.append(row)

        flat[f"E{idx}_p"] = p
        flat[f"E{idx}_b"] = b
        flat[f"E{idx}_r"] = r
        flat[f"E{idx}_m"] = m
        flat[f"E{idx}_C_cube"] = c_cube_pair
        flat[f"E{idx}_mu"] = round(mu, 4)
        flat[f"E{idx}_sigma"] = round(sigma, 4)
        flat[f"E{idx}_z"] = round(z, 4)

        print(
            f"  E{idx} (p={p:5d}, b={b:2d}, r={r:5d}, m={m:3d}, G={G}): "
            f"C_cube={c_cube_pair:3d} (brute={c_cube_brute:3d}) | "
            f"mu={mu:6.2f}, sigma={sigma:5.2f}, z={z:+6.3f} (theory={expected_random_theory:5.2f})"
        )

    if z_gt_3 >= 3:
        verdict = "supports"
    elif z_gt_3 <= 1:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    res = {
        **flat,
        "z_gt_3_count": z_gt_3,
        "abs_z_gt_3_count": abs_z_gt_3,
        "total_ec_triples_verified": total_ec_triples_verified,
        "verdict": verdict,
        "violations": violations,
        "ok": violations == 0 and len(per_curve_rows) == 4,
        "curves": per_curve_rows,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"Summary: z>+3 on {z_gt_3}/4 curves (|z|>3 on {abs_z_gt_3}/4), "
        f"EC triples verified={total_ec_triples_verified}, verdict={verdict}, "
        f"violations={violations}, ok={res['ok']}"
    )
    print(f"[verify_t9919_cubic_fb] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
