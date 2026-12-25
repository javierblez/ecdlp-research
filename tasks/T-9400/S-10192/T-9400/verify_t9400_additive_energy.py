#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9400 (D-09):
Tests whether contiguous x-coordinate factor-base subsets (both negation-closed
and single-y) on 10 certified prime-order elliptic curves E/F_p spanning
p in [1009, 8009] carry statistically elevated additive energy E(S) relative to
20 matched random subsets per curve (strictly negation-closed random pairs for
S_int_nc and general random subsets for S_int_pos), contrasted against an exact
Theta(m^3) arithmetic-progression positive control E(S_AP) = (2*m^3 + m)/3.
"""

from collections import Counter
import json
import math
import random
import sys
import time


SEED = 9400
PRIMES = [1009, 1511, 2003, 2503, 3001, 4001, 5003, 6007, 7001, 8009]
RANDOM_TRIALS = 20


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 325, 9375, 28178, 450775, 9780504, 1795265022]:
        if a % n == 0:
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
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


def make_order_counter(p: int):
    pts_table = [0] * p
    pts_table[0] = 1
    for y in range(1, (p + 1) // 2):
        pts_table[(y * y) % p] = 2
    x3 = [(x * x * x) % p for x in range(p)]

    def count_order(a: int, b: int) -> int:
        pt = pts_table
        acc = 1
        ax = 0
        for x in range(p):
            acc += pt[(x3[x] + ax + b) % p]
            ax += a
            if ax >= p:
                ax -= p
        return acc

    return count_order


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
    # Unreduced double-and-add (never k %= r)
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def exact_additive_energy(S, a: int, p: int) -> int:
    """Exact additive energy E(S) = sum_{R in E(F_p)} r_{S+S}(R)^2, INCLUDING R = O (None).
    Exploits commutativity P + Q == Q + P for 2x speedup while computing exact counts."""
    counts = Counter()
    n = len(S)
    for i in range(n):
        Pi = S[i]
        counts[ec_add(Pi, Pi, a, p)] += 1
        for j in range(i + 1, n):
            counts[ec_add(Pi, S[j], a, p)] += 2
    return sum(v * v for v in counts.values())


def enumerate_x_pairs(a: int, b: int, p: int):
    """Return sorted list of ((x, y_lo), (x, p - y_lo)) for all valid non-2-torsion x in [0, p)."""
    pairs = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        y = mod_sqrt(rhs, p)
        if y is None:
            continue
        y_lo = min(y, p - y)
        pairs.append(((x, y_lo), (x, p - y_lo)))
    return pairs


def find_certified_prime_curve(p: int):
    """Deterministically find and certify a non-anomalous prime-order curve E: y^2 = x^3 + x + b / F_p."""
    count_order = make_order_counter(p)
    a = 1
    for b in range(1, p):
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        r = count_order(a, b)
        if r != p and is_prime(r) and abs(p + 1 - r) <= 2 * math.isqrt(p):
            pairs = enumerate_x_pairs(a, b, p)
            assert 2 * len(pairs) + 1 == r  # odd prime order => zero 2-torsion points
            P = pairs[0][0]
            assert on_curve(P, a, b, p) and ec_mul(r, P, a, p) is None
            return a, b, r, P, pairs
    raise RuntimeError(f"no certified curve for p={p}")


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    curve_orders = []
    ap_control_passed = 0
    ap_control_ratios = []

    nc_ratios = []
    nc_zscores = []
    nc_theo_ratios = []
    pos_ratios = []
    pos_zscores = []
    pos_theo_ratios = []

    for p in PRIMES:
        assert is_prime(p)
        a, b, r, P, pairs = find_certified_prime_curve(p)
        curve_orders.append(r)

        # Double-check unreduced [r]P = O and Hasse bound
        if ec_mul(r, P, a, p) is not None or abs(p + 1 - r) > 2 * math.isqrt(p):
            violations += 1

        # (1) Positive control: arithmetic progression S_AP = {[k]P : 1 <= k <= m_ap}
        m_ap = max(10, math.isqrt(r) // 2)
        assert 2 * m_ap < r
        S_ap = []
        cur = None
        for _ in range(m_ap):
            cur = ec_add(cur, P, a, p)
            S_ap.append(cur)
        assert len(set(S_ap)) == m_ap
        e_ap = exact_additive_energy(S_ap, a, p)
        e_ap_exact = (2 * m_ap ** 3 + m_ap) // 3
        if e_ap != e_ap_exact:
            violations += 1
        else:
            ap_control_passed += 1
        # Ratio of AP energy to random general baseline m(2m-1) + m^4/r
        e_ap_rand_theo = m_ap * (2 * m_ap - 1) + (m_ap ** 4) / r
        ap_control_ratios.append(e_ap / e_ap_rand_theo)

        # (2) Contiguous x-coordinate factor bases:
        #     - S_int_nc: negation-closed, first m_x valid x-pairs => size m_nc = 2*m_x ~ 2*sqrt(r)
        #     - S_int_pos: single-y (y < p/2), first m_x valid x's => size m_pos = m_x ~ sqrt(r)
        m_x = math.isqrt(r)
        S_int_nc = []
        S_int_pos = []
        for p_lo, p_hi in pairs[:m_x]:
            S_int_nc.append(p_lo)
            S_int_nc.append(p_hi)
            S_int_pos.append(p_lo)
        m_nc = len(S_int_nc)
        m_pos = len(S_int_pos)
        assert m_nc == 2 * m_x and m_pos == m_x

        e_int_nc = exact_additive_energy(S_int_nc, a, p)
        e_int_pos = exact_additive_energy(S_int_pos, a, p)

        # All non-identity points for general random subsets
        all_pts = [pt for pair in pairs for pt in pair]
        assert len(all_pts) == r - 1

        # (3) 20 matched negation-closed random subsets & 20 matched general random subsets
        rand_nc_energies = []
        rand_pos_energies = []
        for _ in range(RANDOM_TRIALS):
            chosen_pairs = rng.sample(pairs, m_x)
            S_rand_nc = [pt for pair in chosen_pairs for pt in pair]
            rand_nc_energies.append(exact_additive_energy(S_rand_nc, a, p))

            S_rand_pos = rng.sample(all_pts, m_pos)
            rand_pos_energies.append(exact_additive_energy(S_rand_pos, a, p))

        mean_nc = sum(rand_nc_energies) / RANDOM_TRIALS
        sd_nc = math.sqrt(sum((x - mean_nc) ** 2 for x in rand_nc_energies) / (RANDOM_TRIALS - 1))
        z_nc = (e_int_nc - mean_nc) / sd_nc if sd_nc > 0 else 0.0
        nc_ratios.append(e_int_nc / mean_nc)
        nc_zscores.append(z_nc)
        # Exact theoretical negation-closed random expectation:
        # O contributes m^2; non-O diagonal contributes 2*m*(m-2) + m = 2m^2 - 3m; non-diagonal ~ (m*(m-1))^2 / (r-1)
        theo_nc = 3 * m_nc * m_nc - 3 * m_nc + (m_nc * (m_nc - 1)) ** 2 / (r - 1)
        nc_theo_ratios.append(mean_nc / theo_nc)

        mean_pos = sum(rand_pos_energies) / RANDOM_TRIALS
        sd_pos = math.sqrt(sum((x - mean_pos) ** 2 for x in rand_pos_energies) / (RANDOM_TRIALS - 1))
        z_pos = (e_int_pos - mean_pos) / sd_pos if sd_pos > 0 else 0.0
        pos_ratios.append(e_int_pos / mean_pos)
        pos_zscores.append(z_pos)
        # Exact theoretical general random expectation:
        # diagonal contributes m*(2m - 1); non-diagonal contributes ~ m^2*(m-1)^2 / r
        theo_pos = m_pos * (2 * m_pos - 1) + (m_pos * (m_pos - 1)) ** 2 / r
        pos_theo_ratios.append(mean_pos / theo_pos)

    mean_nc_ratio = sum(nc_ratios) / len(nc_ratios)
    mean_pos_ratio = sum(pos_ratios) / len(pos_ratios)
    stouffer_z_nc = sum(nc_zscores) / math.sqrt(len(nc_zscores))
    stouffer_z_pos = sum(pos_zscores) / math.sqrt(len(pos_zscores))
    nc_gt_105 = sum(1 for x in nc_ratios if x > 1.05)
    pos_gt_105 = sum(1 for x in pos_ratios if x > 1.05)

    supports = (mean_nc_ratio > 1.05 or mean_pos_ratio > 1.05)
    verdict = "supports" if supports else "refutes"

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9400_additive_energy.py completed in {elapsed:.3f}s\n")

    out = {
        "task": "T-9400",
        "verdict": verdict,
        "curves_certified": len(PRIMES),
        "primes_tested": PRIMES,
        "curve_orders": curve_orders,
        "random_trials_per_curve": RANDOM_TRIALS,
        "ap_positive_controls_passed": ap_control_passed,
        "ap_mean_excess_ratio_vs_random": round(sum(ap_control_ratios) / len(ap_control_ratios), 4),
        "nc_mean_ratio_int_vs_rand": round(mean_nc_ratio, 6),
        "nc_min_ratio": round(min(nc_ratios), 6),
        "nc_max_ratio": round(max(nc_ratios), 6),
        "nc_curves_exceeding_5pct": nc_gt_105,
        "nc_stouffer_z": round(stouffer_z_nc, 4),
        "nc_per_curve_ratios": [round(x, 4) for x in nc_ratios],
        "nc_per_curve_zscores": [round(x, 4) for x in nc_zscores],
        "nc_rand_vs_exact_theory_ratio": round(sum(nc_theo_ratios) / len(nc_theo_ratios), 4),
        "pos_mean_ratio_int_vs_rand": round(mean_pos_ratio, 6),
        "pos_min_ratio": round(min(pos_ratios), 6),
        "pos_max_ratio": round(max(pos_ratios), 6),
        "pos_curves_exceeding_5pct": pos_gt_105,
        "pos_stouffer_z": round(stouffer_z_pos, 4),
        "pos_per_curve_ratios": [round(x, 4) for x in pos_ratios],
        "pos_per_curve_zscores": [round(x, 4) for x in pos_zscores],
        "pos_rand_vs_exact_theory_ratio": round(sum(pos_theo_ratios) / len(pos_theo_ratios), 4),
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
