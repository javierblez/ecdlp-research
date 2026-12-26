#!/usr/bin/env python3
r"""
T-9508 Verifier: Empirical test of 3-point Semaev summation polynomial S_3
decomposition yield on interval factor bases F_B = {(x, y) in E(F_p) : 0 <= x < B}
for j = 0 CM curves versus general prime-order curves E/F_p (p in [1009, 4001]).

Pure Python standard library only. Deterministic (SEED = 9508).
Certifies prime order r via exact Legendre character sum + UNREDUCED [r]G = O.
"""

import json
import math
import random
import sys
import time

SEED = 9508
N_SAMPLES = 500


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) >> 1, p) == 1 else -1


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(n, (p + 1) >> 2, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) >> 1, p)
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


def curve_order_exact(a: int, b: int, p: int) -> int:
    total = p + 1
    exp = (p - 1) >> 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs != 0:
            total += 1 if pow(rhs, exp, p) == 1 else -1
    return total


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Exact unreduced double-and-add (NEVER reduces k mod r)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    res = None
    addend = P
    while k > 0:
        if k & 1:
            res = ec_add(res, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        k >>= 1
    return res


def semaev_S3(x1: int, x2: int, xR: int, a: int, b: int, p: int) -> int:
    """Evaluate 3rd Semaev summation polynomial S_3(x1, x2, xR) mod p."""
    t1 = ((x1 - x2) * (x1 - x2) % p) * (xR * xR % p) % p
    t2 = 2 * (((x1 + x2) * (x1 * x2 + a) + 2 * b) % p) * xR % p
    t3 = ((x1 * x2 - a) * (x1 * x2 - a) - 4 * b * (x1 + x2)) % p
    return (t1 - t2 + t3) % p


def j_invariant(a: int, b: int, p: int) -> int:
    disc = (4 * a * a * a + 27 * b * b) % p
    assert disc != 0
    return (1728 * 4 * a * a * a * pow(disc, -1, p)) % p


def find_generator(a: int, b: int, p: int, r: int):
    for x in range(1, p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            P = (x, y)
            if ec_mul_unreduced(r, P, a, p) is None and ec_mul_unreduced(r - 1, P, a, p) == ec_neg(P, p):
                return P
    raise RuntimeError(f"No generator found for ({a}, {b}, {p})")


def find_cube_root_unity(p: int) -> int:
    assert p % 3 == 1
    exp = (p - 1) // 3
    for g in range(2, p):
        w = pow(g, exp, p)
        if w != 1 and (w * w + w + 1) % p == 0:
            return w
    raise RuntimeError(f"No primitive cube root of unity mod {p}")


def find_8_matched_curves():
    """
    Find 4 distinct primes p == 1 (mod 3) spanning [1009, 4001] that each admit
    BOTH a certified prime-order j = 0 CM curve (a = 0) AND a certified prime-order
    general curve (j not in {0, 1728}), yielding 8 prime-matched curves.
    """
    anchors = [1009, 1999, 3001, 3907]
    j0_curves = []
    gen_curves = []
    used_p = set()

    for start in anchors:
        p = start | 1
        found_pair = None
        while p <= 4001:
            if p not in used_p and p % 3 == 1 and is_prime(p):
                j0 = None
                for b in range(1, 40):
                    r = curve_order_exact(0, b, p)
                    if is_prime(r) and r != p:
                        G = find_generator(0, b, p, r)
                        j0 = ("j0", p, 0, b, r, G)
                        break
                if j0 is not None:
                    gen = None
                    for a in range(1, 20):
                        for b in range(1, 30):
                            if (4 * a * a * a + 27 * b * b) % p == 0:
                                continue
                            j_val = j_invariant(a, b, p)
                            if j_val in (0, 1728 % p):
                                continue
                            r = curve_order_exact(a, b, p)
                            if is_prime(r) and r != p:
                                G = find_generator(a, b, p, r)
                                gen = ("general", p, a, b, r, G)
                                break
                        if gen is not None:
                            break
                    if gen is not None:
                        found_pair = (j0, gen)
                        used_p.add(p)
                        break
            p += 2
        assert found_pair is not None, f"Failed to find matched curve pair near {start}"
        j0_curves.append(found_pair[0])
        gen_curves.append(found_pair[1])

    return gen_curves + j0_curves


def enumerate_fb(a: int, b: int, p: int, B: int):
    fb = []
    for x in range(B):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            fb.append((x, 0))
        else:
            y = tonelli_shanks(rhs, p)
            if y is not None:
                y_lo = min(y, p - y)
                fb.append((x, y_lo))
                fb.append((x, p - y_lo))
    return fb


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    curves = find_8_matched_curves()
    violations = 0
    s3_verified_total = 0
    s3_violations = 0

    # Verify CM endomorphism phi on all 4 j=0 curves and j != 0, 1728 on all 4 general curves
    for family, p, a, b, r, G in curves:
        if not (1009 <= p <= 4001 and is_prime(p) and is_prime(r) and r != p):
            violations += 1
        if ec_mul_unreduced(r, G, a, p) is not None or ec_mul_unreduced(r - 1, G, a, p) != ec_neg(G, p):
            violations += 1
        if family == "j0":
            if a != 0 or p % 3 != 1 or j_invariant(a, b, p) != 0:
                violations += 1
            w = find_cube_root_unity(p)
            phi_G = ((w * G[0]) % p, G[1])
            if (phi_G[1] * phi_G[1] - (phi_G[0] ** 3 + b)) % p != 0:
                violations += 1
            # Verify phi(G) = [lam]G for some lam with lam^2 + lam + 1 = 0 mod r
            lam_w = find_cube_root_unity(r)
            if ec_mul_unreduced(lam_w, G, a, p) != phi_G and ec_mul_unreduced((lam_w * lam_w) % r, G, a, p) != phi_G:
                violations += 1
        else:
            jv = j_invariant(a, b, p)
            if jv == 0 or jv == (1728 % p):
                violations += 1

    # Pooled accumulators per (family, scale_idx) and per family overall
    pooled = {
        ("general", 1): {"hits": 0, "exp": 0.0, "var": 0.0, "n": 0, "exact_sum": 0.0, "cells": 0},
        ("general", 2): {"hits": 0, "exp": 0.0, "var": 0.0, "n": 0, "exact_sum": 0.0, "cells": 0},
        ("j0", 1):      {"hits": 0, "exp": 0.0, "var": 0.0, "n": 0, "exact_sum": 0.0, "cells": 0},
        ("j0", 2):      {"hits": 0, "exp": 0.0, "var": 0.0, "n": 0, "exact_sum": 0.0, "cells": 0},
    }
    all_cell_z = []
    cells_within_2se = 0
    cell_results = {}

    for ci, (family, p, a, b, r, G) in enumerate(curves):
        B1 = math.isqrt(p)
        B2 = math.isqrt(4 * p)
        for scale_idx, B in ((1, B1), (2, B2)):
            fb = enumerate_fb(a, b, p, B)
            fb_set = set(fb)
            fb_size = len(fb)

            # Exact population coverage of non-identity 2-sums in F_B + F_B
            sums_set = set()
            for i in range(fb_size):
                P1 = fb[i]
                for j in range(i, fb_size):
                    S = ec_add(P1, fb[j], a, p)
                    if S is not None:
                        sums_set.add(S)
            q_exact = len(sums_set) / (r - 1)

            # Sample N = 500 uniform random non-identity points R = [k]G
            hits = 0
            for _ in range(N_SAMPLES):
                k = rng.randint(1, r - 1)
                R = ec_mul_unreduced(k, G, a, p)
                found_decomp = False
                for P1 in fb:
                    P2 = ec_add(R, ec_neg(P1, p), a, p)
                    if P2 in fb_set:
                        if ec_add(P1, P2, a, p) != R:
                            violations += 1
                        found_decomp = True
                        if P1[0] != P2[0]:
                            s3_val = semaev_S3(P1[0], P2[0], R[0], a, b, p)
                            if s3_val != 0:
                                s3_violations += 1
                                violations += 1
                            s3_verified_total += 1
                if found_decomp:
                    hits += 1
                # Cross-check against exact sums_set
                if found_decomp != (R in sums_set):
                    violations += 1

            q_hat = hits / N_SAMPLES
            q_rand = 1.0 - math.exp(-(fb_size * fb_size) / (2.0 * r))
            se_rand = math.sqrt(q_rand * (1.0 - q_rand) / N_SAMPLES)
            z_score = (q_hat - q_rand) / se_rand
            all_cell_z.append(z_score)
            if abs(z_score) <= 2.0:
                cells_within_2se += 1

            acc = pooled[(family, scale_idx)]
            acc["hits"] += hits
            acc["exp"] += N_SAMPLES * q_rand
            acc["var"] += N_SAMPLES * q_rand * (1.0 - q_rand)
            acc["n"] += N_SAMPLES
            acc["exact_sum"] += q_exact
            acc["cells"] += 1

            tag = f"{family}_p{p}_B{scale_idx}"
            cell_results[f"{tag}_q_hat"] = round(q_hat, 6)
            cell_results[f"{tag}_q_rand"] = round(q_rand, 6)
            cell_results[f"{tag}_z"] = round(z_score, 4)

            print(
                f"{family:7s} p={p} (a={a},b={b},r={r}) B{scale_idx}={B:3d} |F_B|={fb_size:3d} | "
                f"q_hat={q_hat:.4f} q_exact={q_exact:.4f} q_rand={q_rand:.4f} z={z_score:+.3f}",
                file=sys.stderr,
            )

    # Pooled statistics per family (overall and per B scale)
    def pool_family(fam):
        a1, a2 = pooled[(fam, 1)], pooled[(fam, 2)]
        hits = a1["hits"] + a2["hits"]
        exp = a1["exp"] + a2["exp"]
        var = a1["var"] + a2["var"]
        n = a1["n"] + a2["n"]
        q_hat = hits / n
        q_exp = exp / n
        z = (hits - exp) / math.sqrt(var)
        se = math.sqrt(var) / n
        return q_hat, q_exp, z, se, hits, n

    gen_qh, gen_qe, gen_z, gen_se, gen_hits, gen_n = pool_family("general")
    j0_qh, j0_qe, j0_z, j0_se, j0_hits, j0_n = pool_family("j0")

    # Overall pooled across all 16 cells (8,000 samples)
    tot_hits = gen_hits + j0_hits
    tot_exp = (pooled[("general", 1)]["exp"] + pooled[("general", 2)]["exp"] +
               pooled[("j0", 1)]["exp"] + pooled[("j0", 2)]["exp"])
    tot_var = (pooled[("general", 1)]["var"] + pooled[("general", 2)]["var"] +
               pooled[("j0", 1)]["var"] + pooled[("j0", 2)]["var"])
    tot_n = gen_n + j0_n
    tot_z = (tot_hits - tot_exp) / math.sqrt(tot_var)

    # Enrichment test: compare excess (q_hat - q_rand) on j=0 minus excess on general
    j0_excess = j0_qh - j0_qe
    gen_excess = gen_qh - gen_qe
    enrichment_diff = j0_excess - gen_excess
    enrichment_se = math.sqrt(j0_se * j0_se + gen_se * gen_se)
    enrichment_z = enrichment_diff / enrichment_se

    # Per-scale pooled z-scores
    def scale_z(fam, sc):
        a = pooled[(fam, sc)]
        return (a["hits"] - a["exp"]) / math.sqrt(a["var"])

    elapsed = time.perf_counter() - t0
    print(
        f"Elapsed: {elapsed:.3f}s | S3_verified={s3_verified_total} (viol={s3_violations}) | "
        f"cells_|z|<=2={cells_within_2se}/16 (max|z|={max(abs(z) for z in all_cell_z):.3f})\n"
        f"Pooled general: q_hat={gen_qh:.4f} q_rand={gen_qe:.4f} z={gen_z:+.3f}\n"
        f"Pooled j=0:     q_hat={j0_qh:.4f} q_rand={j0_qe:.4f} z={j0_z:+.3f}\n"
        f"Pooled all:     q_hat={tot_hits/tot_n:.4f} q_rand={tot_exp/tot_n:.4f} z={tot_z:+.3f}\n"
        f"Enrichment (j0 - gen excess): {enrichment_diff:+.5f} +- {enrichment_se:.5f} (z={enrichment_z:+.3f})",
        file=sys.stderr,
    )

    result = {
        "task": "T-9508",
        "seed": SEED,
        "curves_total": len(curves),
        "curves_general": 4,
        "curves_j0": 4,
        "samples_per_cell": N_SAMPLES,
        "cells_total": 16,
        "cells_within_2se": cells_within_2se,
        "max_abs_cell_z": round(max(abs(z) for z in all_cell_z), 4),
        "s3_decomps_verified": s3_verified_total,
        "s3_violations": s3_violations,
        "pooled_general_q_hat": round(gen_qh, 6),
        "pooled_general_q_rand": round(gen_qe, 6),
        "pooled_general_z": round(gen_z, 4),
        "pooled_general_B1_z": round(scale_z("general", 1), 4),
        "pooled_general_B2_z": round(scale_z("general", 2), 4),
        "pooled_j0_q_hat": round(j0_qh, 6),
        "pooled_j0_q_rand": round(j0_qe, 6),
        "pooled_j0_z": round(j0_z, 4),
        "pooled_j0_B1_z": round(scale_z("j0", 1), 4),
        "pooled_j0_B2_z": round(scale_z("j0", 2), 4),
        "pooled_all_q_hat": round(tot_hits / tot_n, 6),
        "pooled_all_q_rand": round(tot_exp / tot_n, 6),
        "pooled_all_z": round(tot_z, 4),
        "j0_vs_general_excess_diff": round(enrichment_diff, 6),
        "j0_vs_general_excess_se": round(enrichment_se, 6),
        "j0_vs_general_enrichment_z": round(enrichment_z, 4),
        "violations": violations,
    }
    print(
        f"T-9508 Semaev S_3 yield: general z={gen_z:+.3f}, j0 z={j0_z:+.3f}, "
        f"enrichment z={enrichment_z:+.3f}, S3_verified={s3_verified_total}, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
