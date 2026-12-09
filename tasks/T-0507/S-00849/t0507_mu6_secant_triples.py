#!/usr/bin/env python3
"""
T-0507: Exact mean, variance, and energy decomposition of mu_6-closed secant
triples on prime-order j = 0 curves (r = 1 mod 6), plus small-t = x^3 interval
factor-base benchmark across 14 j = 0 scale models (k = 10..18).

Stdlib-only, deterministic, exact rational verification via fractions.Fraction,
prints a compact single-line JSON object on the final stdout line.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
import math
import time


# ---------- Exact closed-form mean & variance for Type-3 mu_6 secant triples ----------

def falling(n: int, s: int) -> int:
    res = 1
    for i in range(s):
        res *= (n - i)
    return res


def exact_mu6_triple_moments(M: int, K: int):
    """
    Exact closed-form mean and variance of X_3(A) = number of mu_6-distinct
    3-orbit secant triples {x, y, z} (x + y + z = 0 in Z/rZ, 3 distinct orbits)
    inside a uniform random K-orbit subset A of V_6 = (Z/rZ)^* / mu_6,
    valid for every prime r = 1 mod 6 with r >= 31 (M = (r - 1) / 6 >= 5).
    """
    assert M >= 5 and 0 <= K <= M
    N3 = M * (M - 2)
    P3 = M
    P2 = M * (15 * M - 49) // 2
    P1 = M * (9 * M * M - 69 * M + 134) // 2
    P0 = N3 * (N3 - 1) // 2 - P1 - P2 - P3

    p = {}
    for s in (3, 4, 5, 6):
        if K >= s and M >= s:
            p[s] = Fraction(falling(K, s), falling(M, s))
        else:
            p[s] = Fraction(0)

    mean = Fraction(K * (K - 1) * (K - 2), M - 1) if K >= 3 else Fraction(0)
    assert mean == N3 * p[3]

    ex2 = N3 * p[3] + 2 * P3 * p[3] + 2 * P2 * p[4] + 2 * P1 * p[5] + 2 * P0 * p[6]
    var = ex2 - mean * mean
    return mean, var, (N3, P0, P1, P2, P3)


# ---------- Exhaustive verification on small primes r = 1 mod 6 ----------

def enumerate_type3_triples_mod_r(r: int):
    """Return (M, list_of_orbit_frozensets_for_each_mu6_distinct_Type3_triple)."""
    lam = next(x for x in range(2, r) if (x * x + x + 1) % r == 0)
    mu6 = sorted({1, r - 1, lam, (r - lam) % r, (lam * lam) % r, (r - (lam * lam) % r) % r})
    assert len(mu6) == 6
    orb = {}
    rep_to_idx = {}
    for x in range(1, r):
        rep = min((u * x) % r for u in mu6)
        if rep not in rep_to_idx:
            rep_to_idx[rep] = len(rep_to_idx)
        orb[x] = rep_to_idx[rep]
    M = len(rep_to_idx)
    assert M == (r - 1) // 6

    t3 = set()
    for x in range(1, r):
        for y in range(x + 1, r):
            z = (-x - y) % r
            if z > y:
                oset = frozenset((orb[x], orb[y], orb[z]))
                if len(oset) == 3:
                    canon = min(tuple(sorted(((u * x) % r, (u * y) % r, (u * z) % r))) for u in mu6)
                    t3.add((canon, oset))
    return M, [oset for _, oset in t3], mu6


def verify_exhaustive_moments():
    """
    Exhaustively enumerate ALL C(M, K) subsets A of V_6 for r in {31, 37, 43, 61}
    and assert exact Fraction equality with exact_mu6_triple_moments(M, K).
    """
    cases = [
        (31, [3, 4]),
        (37, [3, 4, 5]),
        (43, [3, 4, 5]),
        (61, [3, 4, 5]),
    ]
    checked = 0
    mismatches = 0
    for r, Ks in cases:
        M, triples, _ = enumerate_type3_triples_mod_r(r)
        # Convert each triple's orbit-set to a bitmask for fast subset containment
        t_masks = []
        for oset in triples:
            mask = 0
            for idx in oset:
                mask |= (1 << idx)
            t_masks.append(mask)
        for K in Ks:
            total_x = 0
            total_x2 = 0
            count = 0
            for comb in combinations(range(M), K):
                amask = 0
                for idx in comb:
                    amask |= (1 << idx)
                cnt = 0
                for tm in t_masks:
                    if (tm & amask) == tm:
                        cnt += 1
                total_x += cnt
                total_x2 += cnt * cnt
                count += 1
            emp_mean = Fraction(total_x, count)
            emp_var = Fraction(total_x2, count) - emp_mean * emp_mean
            th_mean, th_var, _ = exact_mu6_triple_moments(M, K)
            if emp_mean != th_mean or emp_var != th_var:
                mismatches += 1
            checked += 1
    return checked, mismatches


def verify_energy_decomposition():
    """
    Verify exact additive energy decomposition:
      E(mu_6 * F_0) = 6 * sum_{v2, v3, v4 in mu_6} E(F_0, v2*F_0, v3*F_0, v4*F_0)
    where E(A, B, C, D) = |{(a,b,c,d) in A x B x C x D : a + b = c + d mod r}|.
    Also verify separation of diagonal (v2=v3=v4=1 -> E(F_0)) and cross-energies.
    """
    checks = 0
    for r, K in ((31, 3), (37, 4), (43, 4), (61, 5)):
        lam = next(x for x in range(2, r) if (x * x + x + 1) % r == 0)
        mu6 = sorted({1, r - 1, lam, (r - lam) % r, (lam * lam) % r, (r - (lam * lam) % r) % r})
        # Pick K distinct orbit reps as F_0
        reps = sorted({min((u * x) % r for u in mu6) for x in range(1, r)})
        F0 = reps[:K]
        F = [(u * x) % r for u in mu6 for x in F0]
        assert len(set(F)) == 6 * K

        # Direct E(F) via sumset multiplicities
        sums_F = Counter((a + b) % r for a in F for b in F)
        E_F = sum(c * c for c in sums_F.values())

        # Orbit cross-energy decomposition: 6 * sum_{v2, v3, v4} E(F0, v2*F0, v3*F0, v4*F0)
        # Precompute sumset counts for (F0 + v*F0) and (v3*F0 + v4*F0)
        scaled = {u: [(u * x) % r for x in F0] for u in mu6}
        sum_counts = {}
        for u1 in mu6:
            for u2 in mu6:
                sum_counts[(u1, u2)] = Counter((a + b) % r for a in scaled[u1] for b in scaled[u2])

        decomp = 0
        diag_term = 0
        for v2 in mu6:
            c12 = sum_counts[(1, v2)]
            for v3 in mu6:
                for v4 in mu6:
                    c34 = sum_counts[(v3, v4)]
                    # Inner product of histograms = E(F0, v2*F0, v3*F0, v4*F0)
                    cross = sum(cnt * c34[s] for s, cnt in c12.items() if s in c34)
                    decomp += cross
                    if v2 == 1 and v3 == 1 and v4 == 1:
                        diag_term = cross
        assert E_F == 6 * decomp
        # Check E(F0) = diag_term
        E_F0 = sum(c * c for c in sum_counts[(1, 1)].values())
        assert diag_term == E_F0
        checks += 1
    return checks


# ---------- j = 0 scale model construction & small-t = x^3 benchmark ----------

def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13):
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


def tonelli_shanks(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return -1
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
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


def cornacchia_4p(p: int):
    x0 = tonelli_shanks(-3 % p, p)
    if x0 < 0:
        return None
    if (x0 & 1) == 0:
        x0 = p - x0
    r0, r1 = 2 * p, x0
    limit = math.isqrt(4 * p)
    while r1 > limit:
        r0, r1 = r1, r0 % r1
    rem = 4 * p - r1 * r1
    if rem % 3 != 0:
        return None
    q = rem // 3
    v = math.isqrt(q)
    if v * v != q:
        return None
    return r1, v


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
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R


def find_j0_curves_for_bits(bits: int, want: int):
    """Deterministically find `want` prime-order j=0 curves with r = 1 mod 6, p ~ 2^bits."""
    found = []
    p = (1 << bits) - 1
    while p % 6 != 1:
        p -= 1
    while len(found) < want and p > (1 << (bits - 1)):
        if p % 3 == 1 and is_probable_prime(p):
            uv = cornacchia_4p(p)
            if uv is not None:
                u, v = uv
                traces = [u, -u]
                if (u + 3 * v) % 2 == 0:
                    traces.extend([(u + 3 * v) // 2, -(u + 3 * v) // 2])
                if (u - 3 * v) % 2 == 0:
                    traces.extend([(u - 3 * v) // 2, -(u - 3 * v) // 2])
                for r in sorted({p + 1 - t for t in traces if (p + 1 - t) % 6 == 1 and (p + 1 - t) >= 31 and is_probable_prime(p + 1 - t)}):
                    got_curve = False
                    for b in range(1, 25):
                        for x in range(1, 80):
                            y = tonelli_shanks((x * x * x + b) % p, p)
                            if y > 0:
                                P = (x, y)
                                if ec_mul(r, P, p) is None:
                                    # Verify cube root of unity beta in F_p
                                    beta = next((pow(g, (p - 1) // 3, p) for g in range(2, 50)
                                                 if pow(g, (p - 1) // 3, p) != 1), None)
                                    if beta is None:
                                        continue
                                    found.append({'bits': bits, 'p': p, 'b': b, 'r': r, 'P': P, 'beta': beta})
                                    got_curve = True
                                break
                        if got_curve:
                            break
                    if got_curve:
                        break
        p -= 6
    return found


def count_type3_secant_triples_on_ec(curve, K: int):
    """
    Build the small-t = x^3 mod p factor base A_small of size K orbits on E(F_p)
    (excluding x = 0 if it ever existed, impossible for r = 1 mod 6 since b is not a square?
    Actually x = 0 has y^2 = b -> if b is QR, (0, +-sqrt(b)) is 3-torsion, impossible for prime r > 3!).
    Count exact mu_6-distinct 3-orbit secant triples {P1, P2, P3} with P1 + P2 + P3 = O
    entirely inside F = mu_6 * A_small.
    """
    p = curve['p']
    b = curve['b']
    beta = curve['beta']
    r = curve['r']
    M = (r - 1) // 6

    # Collect the K smallest t = x^3 mod p (t >= 1) for which t + b is a nonzero quadratic residue mod p
    # Each valid t corresponds to 3 cube roots x in F_p^* and 2 signs +-y, i.e., 1 full mu_6-orbit!
    # Wait: t = x^3 mod p has 3 cube roots iff t is a cubic residue mod p (t^((p-1)/3) == 1 mod p).
    orbit_pts = []  # list of (t, [6 points of orbit])
    # Precompute small t by scanning t = 1, 2, ... until K valid orbits are found
    exp3 = (p - 1) // 3
    t = 1
    while len(orbit_pts) < K and t < p:
        if pow(t, exp3, p) == 1:
            rhs = (t + b) % p
            y = tonelli_shanks(rhs, p)
            if y > 0:
                # Find one cube root x of t mod p? Actually we can scan x or solve cube root,
                # OR even faster: we need the exact x-coordinates on E(F_p) to add points!
                orbit_pts.append((t, y))
        t += 1
    assert len(orbit_pts) == K

    # Compute exact cube roots of the K selected t values by scanning?
    # Better: precompute x -> t = x^3 mod p in O(p) ONLY for small p, or find cube root directly!
    # For p <= 2^18 (262144), scanning x in 1..p-1 for t <= t_max takes < 0.03s!
    t_max = orbit_pts[-1][0]
    t_to_y = dict(orbit_pts)
    t_to_xs = {tv: [] for tv in t_to_y}
    for x in range(1, p):
        tv = (x * x % p) * x % p
        if tv in t_to_xs:
            t_to_xs[tv].append(x)

    # Map every point (x, y) in F = mu_6 * A_small to its orbit index 0..K-1
    pt_to_orb = {}
    reps = []  # one representative point per orbit (6K total points in F)
    all_pts = []
    for o_idx, (tv, y) in enumerate(orbit_pts):
        xs = t_to_xs[tv]
        assert len(xs) == 3
        reps.append((xs[0], y))
        for x in xs:
            pt_to_orb[(x, y)] = o_idx
            pt_to_orb[(x, p - y)] = o_idx
            all_pts.append((x, y))
            all_pts.append((x, p - y))

    # Count Type-3 (3 distinct orbits) unordered triples {P1, P2, P3} with P1 + P2 + P3 = O
    # Since mu_6 acts freely on Type-3 triples, each mu_6-distinct Type-3 triple has
    # 6 unordered triples = 36 ordered pairs (P1, P2) with o(P1) != o(P2) != o(-(P1+P2)) != o(P1)!
    # Even faster: fix P1 = reps[i] (1 rep per orbit i) and scan all P2 in F with o(P2) != i!
    # Wait: if we fix P1 in orbit i (1 of 6 points), each unordered Type-3 mu_6-class containing
    # orbits {i, j, k} is hit:
    #   - once with P1 = rep[i], P2 in orbit j -> -(P1+P2) in orbit k
    #   - once with P1 = rep[i], P2 in orbit k -> -(P1+P2) in orbit j
    #   - same for rep[j] (2 hits) and rep[k] (2 hits) => EXACTLY 6 hits per mu_6-class!
    hits = 0
    for i, P1 in enumerate(reps):
        x1, y1 = P1
        for P2 in all_pts:
            j = pt_to_orb[P2]
            if j == i:
                continue
            x2, y2 = P2
            if x1 == x2:
                continue
            lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
            x3 = (lam * lam - x1 - x2) % p
            # Note: P3 = -(P1 + P2) has y3_neg = (lam * (x1 - x3) - y1) % p?
            # Recall P1 + P2 = (x3, lam*(x1 - x3) - y1), so -(P1 + P2) = (x3, y1 - lam*(x1 - x3))!
            y3 = (y1 - lam * (x1 - x3)) % p
            k = pt_to_orb.get((x3, y3))
            if k is not None and k != i and k != j:
                hits += 1
    assert hits % 6 == 0
    x3_count = hits // 6
    return x3_count, M


def main():
    t0 = time.perf_counter()

    # 1. Exact exhaustive verification on small primes r = 31, 37, 43, 61
    exh_checked, exh_mismatches = verify_exhaustive_moments()
    assert exh_mismatches == 0

    # 2. Exact additive energy decomposition verification
    energy_checks = verify_energy_decomposition()

    # 3. Benchmark small-t = x^3 interval factor bases across 14 j = 0 scale models (k = 10..18)
    bit_plan = [
        (10, 2), (11, 2), (12, 2), (13, 2), (14, 2), (15, 1), (16, 1), (17, 1), (18, 1)
    ]
    curves = []
    for bits, want in bit_plan:
        curves.extend(find_j0_curves_for_bits(bits, want))
    assert len(curves) == 14

    z_scores = []
    ratios = []
    rows = []
    for c in curves:
        M = (c['r'] - 1) // 6
        # Choose K ~ 1.8 * M^(1/2) clamped to [10, min(140, M//3)] so E[X_3] is substantial (>= 10)
        K = max(10, min(140, M // 3, int(round(1.8 * math.sqrt(M)))))
        if K * (K - 1) * (K - 2) < 12 * (M - 1):
            K = min(M // 2, max(K, int(round((15 * M) ** (1.0 / 3.0))) + 2))
        x3_obs, M_chk = count_type3_secant_triples_on_ec(c, K)
        assert M_chk == M
        mean_f, var_f, _ = exact_mu6_triple_moments(M, K)
        mean_v = float(mean_f)
        sd_v = math.sqrt(float(var_f))
        z = (x3_obs - mean_v) / sd_v if sd_v > 0 else 0.0
        ratio = x3_obs / mean_v if mean_v > 0 else 1.0
        z_scores.append(z)
        ratios.append(ratio)
        rows.append((c['bits'], c['p'], c['b'], c['r'], M, K, x3_obs, round(mean_v, 2), round(sd_v, 2), round(z, 3)))

    mean_z = round(sum(z_scores) / len(z_scores), 4)
    max_abs_z = round(max(abs(z) for z in z_scores), 4)
    mean_ratio = round(sum(ratios) / len(ratios), 4)
    elapsed_s = round(time.perf_counter() - t0, 3)

    print(f"T-0507 mu_6-Closed Secant Triples Exact Null Model & Small-t Benchmark ({elapsed_s}s)")
    print(f"  Exhaustive exact verification (r in 31,37,43,61): {exh_checked} (M,K) cases, {exh_mismatches} mismatches")
    print(f"  Additive energy decomposition checks: {energy_checks} passed (exact integer equality)")
    print(f"  Small-t = x^3 benchmark across {len(rows)} j=0 scale models (k=10..18):")
    for bits, p, b, r, M, K, obs, mu, sd, z in rows:
        print(f"    k={bits:2d} p={p:6d} b={b:2d} r={r:6d} M={M:5d} K={K:3d} | X3_obs={obs:4d} E[X3]={mu:7.2f} sd={sd:5.2f} z={z:+.3f}")
    print(f"  Summary: mean_z={mean_z:+.4f}, max_abs_z={max_abs_z:.4f}, mean_obs_over_exp={mean_ratio:.4f}")

    out = {
        "ok": True,
        "exhaustive_cases_verified": exh_checked,
        "exhaustive_mismatches": exh_mismatches,
        "energy_decomp_verified": energy_checks,
        "scale_models_tested": len(rows),
        "mean_z_score": mean_z,
        "max_abs_z_score": max_abs_z,
        "mean_obs_over_exp": mean_ratio,
        "elapsed_s": elapsed_s,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
