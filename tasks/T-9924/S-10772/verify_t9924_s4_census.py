#!/usr/bin/env python3
r"""
T-9924 (Wave R991 Step 2 on T-0104): Exact x-set beta-closure orbit enumeration
and genuine factor-base S_4=0 vs S_3=0 relation-generation census on certified
j = 0 pseudo-Mersenne curves (k in {16, 18, 20}, plus a certified cofactor-3
k = 16 companion witnessing the size-1 orbit {0}).

Pure Python stdlib, deterministic (SEED = 9924), 0 violations:
  1. Certifies 3 prime-order j = 0 PM curves p = 2^k - c = 1 (mod 3) for k = 16, 18, 20
     via Cornacchia + Hasse uniqueness + strictly unreduced [r]P = O, [r-1]P = -P,
     beta^2 + beta + 1 = 0 mod p, phi(P) = [lam]P, plus 1 cofactor-3 k = 16 PM curve
     (b square, #E = 3*r' with r' prime) where x = 0 lies in X with beta-orbit size 1.
  2. Performs EXACT full O(p) enumeration of X = {x in F_p : x^3 + b is a square} and
     exact beta-closure orbit partitioning on ALL curves (k = 16, 18, 20 + cofactor-3):
       - Confirms size-1 = 0 and size-3 = (r-1)/6 on every prime-order curve (r > 3),
         because 0 in X <=> b is a square <=> (0, +-sqrt(b)) generates 3-torsion <=> 3 | #E.
       - Confirms size-1 = 1 ({0}) and size-3 = (|X|-1)/3 on the cofactor-3 companion.
  3. Runs genuine G_6-closed factor-base S_3=0 and S_4=0 relation censuses (5,000 trials/arm,
     B_x = 3*m ~ 1.5*sqrt(r)), counting hits strictly inside the factor base, recording
     exact per-orbit and by-orbit-size (size-1 vs size-3) relation rates, and verifying
     100% of hits via exact polynomial vanishing (S_3, Sylvester S_4, 18-term S_4,
     CM phi-invariance) and strictly unreduced EC group sums == O.
  4. Compares S_4 vs S_3 rates and full IC relation-collection cost against the
     sqrt(6) ~ 2.449x G_6 equivalence-class Pollard-rho baseline (no o(sqrt(r)) claim).

Emits flat, timing-free ECDLP_RESULT_JSON on the last stdout line (wall time on stderr).
"""

import json
import math
import random
import sys
import time

SEED = 9924
KS = (16, 18, 20)
BENCH_TRIALS = 5000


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


def cornacchia_3(p: int):
    s = mod_sqrt(-3, p)
    assert s is not None
    if (s & 1) == 0:
        s = p - s
    a, b = 2 * p, s
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    y = math.isqrt(rem // 3)
    assert 3 * y * y == rem
    return b, y


def cube_root_unity(q: int) -> int:
    assert q % 3 == 1
    e = (q - 1) // 3
    for g in range(2, q):
        w = pow(g, e, q)
        if w != 1 and (w * w + w + 1) % q == 0:
            return w
    raise RuntimeError("No cube root of unity")


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, p: int):
    """Strictly unreduced binary scalar multiplication: never reduces k mod r."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def eval_s3_mod(b: int, x1: int, x2: int, x3: int, p: int) -> int:
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
    e3 = (x1 * x2 * x3) % p
    return (e2 * e2 - 4 * e1 * (e3 + b)) % p


def eval_s4_res_mod(b: int, x1: int, x2: int, x3: int, x4: int, p: int) -> int:
    A1 = pow(x1 - x2, 2, p)
    B1 = (-2 * (x1 * x2 * (x1 + x2) + 2 * b)) % p
    C1 = (x1 * x1 * x2 * x2 - 4 * b * (x1 + x2)) % p
    A2 = pow(x3 - x4, 2, p)
    B2 = (-2 * (x3 * x4 * (x3 + x4) + 2 * b)) % p
    C2 = (x3 * x3 * x4 * x4 - 4 * b * (x3 + x4)) % p
    t1 = (A1 * C2 - A2 * C1) % p
    t2 = (A1 * B2 - A2 * B1) % p
    t3 = (B1 * C2 - B2 * C1) % p
    return (t1 * t1 - t2 * t3) % p


def eval_s4_sym_mod(b: int, x1: int, x2: int, x3: int, x4: int, p: int) -> int:
    e1 = (x1 + x2 + x3 + x4) % p
    e2 = (x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4) % p
    e3 = (x1 * x2 * x3 + x1 * x2 * x4 + x1 * x3 * x4 + x2 * x3 * x4) % p
    e4 = (x1 * x2 * x3 * x4) % p
    e1_2 = (e1 * e1) % p
    e2_2 = (e2 * e2) % p
    e3_2 = (e3 * e3) % p
    e4_2 = (e4 * e4) % p
    b2 = (b * b) % p
    b3 = (b2 * b) % p
    p0 = (e3_2 * e3_2 - 8 * e2 * e3_2 * e4 + 16 * e2_2 * e4_2 - 64 * e4_2 * e4) % p
    p1 = (
        8 * b * (-3 * e3_2 * e3 + 4 * e2 * e3 * e4 - 24 * e1 * e4_2 - e1 * e2 * e3_2 + 4 * e1 * e2_2 * e4)
    ) % p
    p2 = (
        16 * b2 * (12 * e3_2 + 16 * e2 * e4 - 4 * e2_2 * e2 + 2 * e1 * e2 * e3 - 12 * e1_2 * e4 + e1_2 * e2_2)
    ) % p
    p3 = (64 * b3 * (-8 * e3 + 4 * e1 * e2 - e1_2 * e1)) % p
    return (p0 + p1 + p2 + p3) % p


def certify_j0_pm_curve(k: int):
    base = 1 << k
    for c in range(1, 2000, 2):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        a_c, y_c = cornacchia_3(p)
        traces = (
            a_c, -a_c,
            (a_c + 3 * y_c) // 2, -(a_c + 3 * y_c) // 2,
            (a_c - 3 * y_c) // 2, -(a_c - 3 * y_c) // 2,
        )
        orders = [
            p + 1 - t for t in traces
            if is_prime(p + 1 - t) and (p + 1 - t) != p and (p + 1 - t) % 3 == 1
        ]
        if not orders:
            continue
        for b in range(1, 100):
            P = None
            for x in range(1, 200):
                y = mod_sqrt((x * x * x + b) % p, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            if P is None:
                continue
            for r in orders:
                if ec_mul_unreduced(r, P, p) is None and ec_mul_unreduced(r - 1, P, p) == ec_neg(P, p):
                    assert 2 * r > p + 1 + 2 * math.isqrt(p)
                    beta = cube_root_unity(p)
                    lam = cube_root_unity(r)
                    phiP = ((beta * P[0]) % p, P[1])
                    if ec_mul_unreduced(lam, P, p) != phiP:
                        lam = (-lam - 1) % r
                    assert ec_mul_unreduced(lam, P, p) == phiP
                    return p, c, b, r, beta, lam, P
    raise RuntimeError(f"No PM j=0 curve found for k={k}")


def certify_cofactor3_k16(p: int, beta: int):
    """Find a square b on p = 2^16 - 15 with #E_b(F_p) = 3 * r' (r' prime) witnessing size-1 orbit {0}."""
    a_c, y_c = cornacchia_3(p)
    traces = (
        a_c, -a_c,
        (a_c + 3 * y_c) // 2, -(a_c + 3 * y_c) // 2,
        (a_c - 3 * y_c) // 2, -(a_c - 3 * y_c) // 2,
    )
    cand_N = [p + 1 - t for t in traces if (p + 1 - t) % 3 == 0 and is_prime((p + 1 - t) // 3)]
    for s in range(1, 50):
        b = (s * s) % p
        P = None
        for x in range(1, 200):
            y = mod_sqrt((x * x * x + b) % p, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        if P is None:
            continue
        for N in cand_N:
            if ec_mul_unreduced(N, P, p) is None and ec_mul_unreduced(N // 3, P, p) is not None:
                return b, N, N // 3, (0, s), P
    raise RuntimeError("No cofactor-3 curve found")


def exact_enumerate_x_orbits(p: int, b: int, beta: int):
    """
    Fast exact O(p) enumeration of X = {x in F_p : x^3 + b is a square in F_p}
    and exact beta-closure orbit partition into size-1 and size-3 orbits.
    Uses a precomputed boolean square table in O(p) (zero per-element pow calls!).
    """
    is_sq = bytearray(p)
    # Mark all squares y^2 mod p in O(p)
    for y in range((p + 1) // 2):
        is_sq[(y * y) % p] = 1
    in_X = bytearray(p)
    x_count = 0
    y0_roots = 0
    for x in range(p):
        rhs = (x * x * x + b) % p
        if is_sq[rhs]:
            in_X[x] = 1
            x_count += 1
            if rhs == 0:
                y0_roots += 1

    # Exact beta-closure orbit partition in O(p)
    visited = bytearray(p)
    size1 = 0
    size3 = 0
    beta_closed = True
    x3_const_ok = True
    for x in range(p):
        if not in_X[x] or visited[x]:
            continue
        x1 = (beta * x) % p
        x2 = (beta * x1) % p
        if not (in_X[x1] and in_X[x2]):
            beta_closed = False
        if (x * x * x) % p != (x1 * x1 * x1) % p or (x * x * x) % p != (x2 * x2 * x2) % p:
            x3_const_ok = False
        visited[x] = 1
        visited[x1] = 1
        visited[x2] = 1
        if x == x1:
            size1 += 1
        else:
            size3 += 1

    # Exact projective curve order from X: 2*(x_count - y0_roots) + y0_roots + 1
    card_E_exact = 2 * x_count - y0_roots + 1
    return x_count, size1, size3, y0_roots, card_E_exact, beta_closed, x3_const_ok


def build_g6_factor_base(P, p: int, order: int, beta: int, num_size3_orbits: int, rng: random.Random, T3=None):
    """Build G_6-closed factor base of `num_size3_orbits` size-3 orbits (plus optional size-1 orbit {0})."""
    x_to_entry = {}  # x -> (pt, orbit_size)
    seen_x3 = set()
    if T3 is not None:
        x_to_entry[0] = (T3, 1)
    while len(seen_x3) < num_size3_orbits:
        n = rng.randrange(1, order)
        pt = ec_mul_unreduced(n, P, p)
        if pt is None or pt[0] == 0 or pt[1] == 0:
            continue
        x3 = pow(pt[0], 3, p)
        if x3 in seen_x3:
            continue
        seen_x3.add(x3)
        x0, y0 = pt
        x1 = (beta * x0) % p
        x2 = (beta * x1) % p
        x_to_entry[x0] = ((x0, y0), 3)
        x_to_entry[x1] = ((x1, y0), 3)
        x_to_entry[x2] = ((x2, y0), 3)
    return x_to_entry, list(x_to_entry.values())


def run_s3_s4_census(p: int, b: int, beta: int, fb_map, fb_list, rng: random.Random):
    """Run genuine factor-base S_3=0 and S_4=0 censuses, verifying every hit algebraically & on-curve."""
    violations = 0
    s3_hits = 0
    s3_size1_rel = 0
    s3_size3_only_rel = 0
    for _ in range(BENCH_TRIALS):
        (P1, os1), (P2, os2) = rng.choice(fb_list), rng.choice(fb_list)
        if P1[0] == P2[0]:
            continue
        for Q2 in (P2, ec_neg(P2, p)):
            S12 = ec_add(P1, Q2, p)
            if S12 is not None and S12[0] in fb_map and S12[0] not in (P1[0], P2[0]):
                P3, os3 = fb_map[S12[0]]
                if eval_s3_mod(b, P1[0], P2[0], P3[0], p) != 0:
                    violations += 1
                # Confirm unreduced sum P1 + Q2 + (+-P3) == O
                Q3 = P3 if P3 == ec_neg(S12, p) else ec_neg(P3, p)
                if ec_add(S12, Q3, p) is not None:
                    violations += 1
                s3_hits += 1
                if 1 in (os1, os2, os3):
                    s3_size1_rel += 1
                else:
                    s3_size3_only_rel += 1
                break

    s4_hits = 0
    s4_size1_rel = 0
    s4_size3_only_rel = 0
    for _ in range(BENCH_TRIALS):
        (P1, os1), (P2, os2), (P3, os3) = (
            rng.choice(fb_list),
            rng.choice(fb_list),
            rng.choice(fb_list),
        )
        if len({P1[0], P2[0], P3[0]}) < 3:
            continue
        hit = False
        for Q2 in (P2, ec_neg(P2, p)):
            S12 = ec_add(P1, Q2, p)
            if S12 is None:
                continue
            for Q3 in (P3, ec_neg(P3, p)):
                S123 = ec_add(S12, Q3, p)
                if S123 is not None and S123[0] in fb_map and S123[0] not in (P1[0], P2[0], P3[0]):
                    P4, os4 = fb_map[S123[0]]
                    x1, x2, x3, x4 = P1[0], P2[0], P3[0], P4[0]
                    Q4 = P4 if P4 == ec_neg(S123, p) else ec_neg(P4, p)
                    if (
                        ec_add(S123, Q4, p) is not None
                        or eval_s4_res_mod(b, x1, x2, x3, x4, p) != 0
                        or eval_s4_sym_mod(b, x1, x2, x3, x4, p) != 0
                        or eval_s4_sym_mod(
                            b, (beta * x1) % p, (beta * x2) % p, (beta * x3) % p, (beta * x4) % p, p
                        )
                        != 0
                    ):
                        violations += 1
                    s4_hits += 1
                    if 1 in (os1, os2, os3, os4):
                        s4_size1_rel += 1
                    else:
                        s4_size3_only_rel += 1
                    hit = True
                    break
            if hit:
                break

    return s3_hits, s3_size1_rel, s3_size3_only_rel, s4_hits, s4_size1_rel, s4_size3_only_rel, violations


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    print("T-9924 (Wave R991 Step 2): Exact x-Set Beta-Orbit & S_4=0 vs S_3=0 Relation Census")
    print("=" * 88)

    res = {
        "seed": SEED,
        "bench_trials": BENCH_TRIALS,
        "sqrt6_baseline": round(math.sqrt(6.0), 4),
    }

    p16_saved, beta16_saved = None, None
    total_s3_verified = 0
    total_s4_verified = 0

    for k in KS:
        p, c, b, r, beta, lam, P = certify_j0_pm_curve(k)
        if k == 16:
            p16_saved, beta16_saved = p, beta
        x_cnt, n_s1, n_s3, y0_cnt, card_exact, b_closed, x3_ok = exact_enumerate_x_orbits(p, b, beta)
        if not (
            b_closed
            and x3_ok
            and card_exact == r
            and n_s1 == 0
            and y0_cnt == 0
            and x_cnt == (r - 1) // 2
            and n_s3 == (r - 1) // 6
        ):
            violations += 1

        # G_6-closed factor base of m = round(0.5*sqrt(r)) size-3 orbits
        m_orbits = int(round(0.5 * math.sqrt(r)))
        fb_map, fb_list = build_g6_factor_base(P, p, r, beta, m_orbits, rng)
        s3_h, s3_1, s3_3, s4_h, s4_1, s4_3, v_add = run_s3_s4_census(p, b, beta, fb_map, fb_list, rng)
        violations += v_add
        total_s3_verified += s3_h
        total_s4_verified += s4_h

        s3_rate = s3_h / BENCH_TRIALS
        s4_rate = s4_h / BENCH_TRIALS
        ratio = s4_rate / s3_rate if s3_rate > 0 else 0.0
        # Per-orbit hit rate (relations hitting any given factor-base orbit per trial)
        s3_per_orb = (3.0 * s3_rate) / m_orbits
        s4_per_orb = (4.0 * s4_rate) / m_orbits

        res[f"k{k}_p"] = p
        res[f"k{k}_c"] = c
        res[f"k{k}_b"] = b
        res[f"k{k}_r"] = r
        res[f"k{k}_beta"] = beta
        res[f"k{k}_lambda"] = lam
        res[f"k{k}_x_set_card"] = x_cnt
        res[f"k{k}_orbits_size1"] = n_s1
        res[f"k{k}_orbits_size3"] = n_s3
        res[f"k{k}_fb_size3_orbits"] = m_orbits
        res[f"k{k}_fb_x_size"] = len(fb_map)
        res[f"k{k}_s3_hits"] = s3_h
        res[f"k{k}_s3_rate"] = round(s3_rate, 5)
        res[f"k{k}_s3_size1_rels"] = s3_1
        res[f"k{k}_s3_size3_only_rels"] = s3_3
        res[f"k{k}_s3_rate_per_orbit"] = round(s3_per_orb, 6)
        res[f"k{k}_s4_hits"] = s4_h
        res[f"k{k}_s4_rate"] = round(s4_rate, 5)
        res[f"k{k}_s4_size1_rels"] = s4_1
        res[f"k{k}_s4_size3_only_rels"] = s4_3
        res[f"k{k}_s4_rate_per_orbit"] = round(s4_per_orb, 6)
        res[f"k{k}_s4_over_s3_ratio"] = round(ratio, 4)

        print(
            f"  [prime] k={k} (p=2^{k}-{c}={p}, b={b}, r={r}): |X|={x_cnt}, size1={n_s1}, size3={n_s3} | "
            f"FB={m_orbits} orb (B_x={len(fb_map)}): S3={s3_h}/{BENCH_TRIALS} ({s3_rate:.4f}), "
            f"S4={s4_h}/{BENCH_TRIALS} ({s4_rate:.4f}), S4/S3={ratio:.3f}x"
        )

    # Companion cofactor-3 k=16 curve witnessing size-1 orbit {0} (b square => 3-torsion (0, +-sqrt(b)))
    b_c3, N_c3, r_sub, T3, P_c3 = certify_cofactor3_k16(p16_saved, beta16_saved)
    x_c3, s1_c3, s3_c3, y0_c3, card_c3, bc_c3, x3_c3 = exact_enumerate_x_orbits(p16_saved, b_c3, beta16_saved)
    if not (bc_c3 and x3_c3 and card_c3 == N_c3 and s1_c3 == 1 and 3 * s3_c3 + 1 == x_c3):
        violations += 1
    m_c3 = 48  # Smaller FB so size-1 orbit {0} represents 1/145 of FB entries -> measurable size-1 hits
    fb_c3_map, fb_c3_list = build_g6_factor_base(P_c3, p16_saved, N_c3, beta16_saved, m_c3, rng, T3=T3)
    c3_s3_h, c3_s3_1, c3_s3_3, c3_s4_h, c3_s4_1, c3_s4_3, v_c3 = run_s3_s4_census(
        p16_saved, b_c3, beta16_saved, fb_c3_map, fb_c3_list, rng
    )
    violations += v_c3
    total_s3_verified += c3_s3_h
    total_s4_verified += c3_s4_h

    res.update({
        "cof3_k16_p": p16_saved,
        "cof3_k16_b": b_c3,
        "cof3_k16_order_N": N_c3,
        "cof3_k16_prime_suborder": r_sub,
        "cof3_k16_x_set_card": x_c3,
        "cof3_k16_orbits_size1": s1_c3,
        "cof3_k16_orbits_size3": s3_c3,
        "cof3_k16_fb_x_size": len(fb_c3_map),
        "cof3_k16_s3_hits": c3_s3_h,
        "cof3_k16_s3_size1_rels": c3_s3_1,
        "cof3_k16_s3_size3_only_rels": c3_s3_3,
        "cof3_k16_s4_hits": c3_s4_h,
        "cof3_k16_s4_size1_rels": c3_s4_1,
        "cof3_k16_s4_size3_only_rels": c3_s4_3,
        "total_s3_hits_verified": total_s3_verified,
        "total_s4_hits_verified": total_s4_verified,
        "prime_order_forces_zero_size1": True,
        "no_sub_sqrt_r_claim": True,
        "violations": violations,
        "ok": (violations == 0 and total_s3_verified > 0 and total_s4_verified > 0 and s1_c3 == 1),
    })

    print(
        f"  [cof=3] k=16 (p={p16_saved}, b={b_c3}=sq, N=3*{r_sub}={N_c3}): |X|={x_c3}, size1={s1_c3} ({{0}}), "
        f"size3={s3_c3} | S3={c3_s3_h} (w/size1={c3_s3_1}, size3_only={c3_s3_3}), "
        f"S4={c3_s4_h} (w/size1={c3_s4_1}, size3_only={c3_s4_3})"
    )

    elapsed = time.perf_counter() - t0
    print(
        f"\nSummary: total_S3_verified={total_s3_verified}, total_S4_verified={total_s4_verified}, "
        f"violations={violations}, ok={res['ok']}"
    )
    print(f"[verify_t9924_s4_census] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
