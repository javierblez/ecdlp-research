#!/usr/bin/env python3
r"""
T-9971 (D-03): Experiment testing whether quartic-map factor bases x = t^4 mod p
(p = 1 mod 4, index-4 fourth-power subgroup) yield excess 3-term relations over
random negation-symmetric factor bases on 4 certified prime-order curves
y^2 = x^3 + x + b:
  E1: (p=4001,  b=27, r=4019)
  E2: (p=8017,  b=41, r=8089)
  E3: (p=12037, b=9,  r=12097)
  E4: (p=16001, b=26, r=15859)

Pure Python stdlib, deterministic seeding (202690 + i for i = 1..4), strictly
unreduced group arithmetic (NO k %= r), exact O(m^2) pair-sum triple counting
cross-checked identically by O(m^3) brute-force enumeration on every curve,
bit-for-bit repeatable timing-free ECDLP_RESULT_JSON on last stdout line.

Scope: toy-size index-calculus relation-yield experiment extending S-10655 and
S-10749; makes no o(sqrt(r)) ECDLP claim.
"""

import json
import math
import random
import sys
import time

CURVES = (
    (1, 4001, 27, 4019),
    (2, 8017, 41, 8089),
    (3, 12037, 9, 12097),
    (4, 16001, 26, 15859),
)
N_CONTROLS = 30
SEED_BASE = 202690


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
    v = pow(a, (p - 1) >> 1, p)
    return 1 if v == 1 else -1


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


def ec_mul_unreduced(k: int, P, a: int, p: int):
    if k == 0 or P is None:
        return None
    R = None
    Q = P
    rem = k
    while rem > 0:
        if rem & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        rem >>= 1
    return R


def exact_point_count(a: int, b: int, p: int) -> int:
    total = 1
    for x in range(p):
        leg = legendre((x * x * x + a * x + b) % p, p)
        total += 1 + leg
    return total


def find_smallest_x_generator(a: int, b: int, p: int):
    """Smallest x >= 0 with y^2 = x^3 + a*x + b having 0 < y < p/2."""
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if legendre(rhs, p) == 1:
            y = mod_sqrt(rhs, p)
            y = min(y, p - y)
            assert 0 < y < p / 2
            return (x, y)
    raise RuntimeError("No generator found")


def count_3term_pair_sum(dlogs, r: int) -> int:
    """
    Exact O(m^2) count of unordered triples {i, j, k} of distinct indices in
    dlogs subset {1, ..., (r-1)/2} admitting signs s1, s2, s3 in {+1, -1} with
    s1*d_i + s2*d_j + s3*d_k == 0 (mod r).

    Because all d_i lie in [1, (r-1)/2] and r is odd, any valid triple {a<b<c}
    satisfies EXACTLY ONE of:
      (A) a + b = c            (counted ONCE among unordered pairs (i, j) via a + b in D)
      (B) a + b + c = r        (counted 3 TIMES among unordered pairs (i, j) via r - (a + b) in D)
    """
    m = len(dlogs)
    D = set(dlogs)
    assert len(D) == m
    cnt_diff = 0
    cnt_sum_r = 0
    for i in range(m):
        di = dlogs[i]
        for j in range(i + 1, m):
            dj = dlogs[j]
            s = di + dj
            if s in D:
                cnt_diff += 1
            comp = r - s
            if comp in D and comp != di and comp != dj:
                cnt_sum_r += 1
    assert cnt_sum_r % 3 == 0
    return cnt_diff + (cnt_sum_r // 3)


def count_3term_bruteforce(dlogs, r: int) -> int:
    """Exact O(m^3) brute-force cross-check over all unordered triples 0 <= i < j < k < m."""
    m = len(dlogs)
    cnt = 0
    for i in range(m):
        di = dlogs[i]
        for j in range(i + 1, m):
            dj = dlogs[j]
            s_ij = di + dj
            d_ij = dj - di if dj >= di else di - dj
            for k in range(j + 1, m):
                dk = dlogs[k]
                if s_ij == dk or d_ij == dk or s_ij + dk == r:
                    cnt += 1
    return cnt


def main():
    t0 = time.perf_counter()
    violations = 0

    print("T-9971 (D-03): Quartic-Map Factor Base x=t^4 mod p (p=1 mod 4) vs Random Control Bases")
    print("=" * 98)
    print(f"{'Curve':>5} | {'p':>6} | {'b':>3} | {'r':>6} | {'m':>4} | {'G':>14} | {'C_q4':>5} | {'mu':>7} | {'sigma':>6} | {'z':>7} | {'brute':>5}")
    print("-" * 98)

    curves_out = []
    z_gt_3_count = 0
    abs_z_gt_3_count = 0
    brute_checks_ok = 0

    for idx, p, b, r in CURVES:
        a = 1
        # 1. Curve certification
        if p % 4 != 1 or not is_prime(p) or not is_prime(r):
            violations += 1
        cnt_pts = exact_point_count(a, b, p)
        if cnt_pts != r:
            violations += 1

        G = find_smallest_x_generator(a, b, p)
        if ec_mul_unreduced(r, G, a, p) is not None or ec_mul_unreduced(r - 1, G, a, p) != ec_neg(G, p):
            violations += 1

        # Build complete dlog table of size r - 1
        dlog_table = {}
        cur = G
        for k in range(1, r):
            dlog_table[cur] = k
            cur = ec_add(cur, G, a, p)
        if cur is not None or len(dlog_table) != r - 1:
            violations += 1

        # 2. Construct quartic-map factor base: first m = floor(sqrt(r)) distinct valid x = t^4 mod p
        m = math.isqrt(r)
        seen_x = set()
        fb_x = []
        fb_dlogs = []
        q4_exp = (p - 1) // 4
        t = 1
        while len(fb_x) < m:
            x = pow(t, 4, p)
            t += 1
            if x in seen_x:
                continue
            rhs = (x * x * x + a * x + b) % p
            if legendre(rhs, p) != 1:
                continue
            # Assert x is a fourth power: x^((p-1)/4) == 1 mod p
            if pow(x, q4_exp, p) != 1:
                violations += 1
            seen_x.add(x)
            y = mod_sqrt(rhs, p)
            y = min(y, p - y)
            d_raw = dlog_table[(x, y)]
            d_can = min(d_raw, r - d_raw)
            fb_x.append(x)
            fb_dlogs.append(d_can)

        if len(fb_x) != m or len(set(fb_dlogs)) != m:
            violations += 1

        # 3. Exact 3-term relation count C_quartic (pair-sum + brute-force cross-check)
        c_quartic = count_3term_pair_sum(fb_dlogs, r)
        c_brute = count_3term_bruteforce(fb_dlogs, r)
        if c_quartic == c_brute:
            brute_checks_ok += 1
        else:
            violations += 1

        # 4. 30 seeded random negation-symmetric control bases (seed = 202690 + idx)
        seed_i = SEED_BASE + idx
        rng = random.Random(seed_i)
        half_r = (r - 1) // 2
        pop = range(1, half_r + 1)
        ctrl_counts = []
        for _ in range(N_CONTROLS):
            sample_dlogs = rng.sample(pop, m)
            c_ctrl = count_3term_pair_sum(sample_dlogs, r)
            ctrl_counts.append(c_ctrl)

        # Cross-check first control base with brute force as well
        rng_chk = random.Random(seed_i)
        if count_3term_bruteforce(rng_chk.sample(pop, m), r) != ctrl_counts[0]:
            violations += 1

        mu = sum(ctrl_counts) / N_CONTROLS
        # Sample standard deviation (ddof = 1) as requested ("mu/sample sigma")
        var_sample = sum((x - mu) ** 2 for x in ctrl_counts) / (N_CONTROLS - 1)
        sigma = math.sqrt(var_sample)
        z = (c_quartic - mu) / sigma if sigma > 0 else 0.0

        # Also compute population sigma (ddof = 0) for transparency
        sigma_pop = math.sqrt(sum((x - mu) ** 2 for x in ctrl_counts) / N_CONTROLS)
        z_pop = (c_quartic - mu) / sigma_pop if sigma_pop > 0 else 0.0

        if c_quartic > mu and z > 3.0:
            z_gt_3_count += 1
        if abs(z) > 3.0:
            abs_z_gt_3_count += 1

        curves_out.append({
            "curve": f"E{idx}",
            "p": p,
            "b": b,
            "r": r,
            "m": m,
            "t_max_scanned": t - 1,
            "generator": [G[0], G[1]],
            "dlog_table_size": len(dlog_table),
            "fourth_power_verified_count": len(fb_x),
            "C_quartic": c_quartic,
            "C_quartic_bruteforce": c_brute,
            "control_seed": seed_i,
            "control_counts": ctrl_counts,
            "mu": round(mu, 4),
            "sigma_sample": round(sigma, 4),
            "z": round(z, 4),
            "sigma_pop": round(sigma_pop, 4),
            "z_pop": round(z_pop, 4),
            "ratio_C_over_mu": round(c_quartic / mu, 4),
        })

        print(
            f"   E{idx} | {p:>6} | {b:>3} | {r:>6} | {m:>4} | {str(G):>14} | "
            f"{c_quartic:>5} | {mu:>7.2f} | {sigma:>6.2f} | {z:>+7.3f} | {'MATCH' if c_quartic == c_brute else 'FAIL':>5}"
        )

    # Pre-registered verdict bands:
    # Supports if >= 3 of 4 curves have C_quartic > mu and z > +3
    # Refutes if <= 1 of 4 curves have z > +3
    # Inconclusive if exactly 2 of 4 curves have z > +3
    if z_gt_3_count >= 3:
        verdict = "supports"
    elif z_gt_3_count <= 1:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    res = {
        "ok": violations == 0 and brute_checks_ok == len(CURVES),
        "violations": violations,
        "verdict": verdict,
        "curves_count": len(CURVES),
        "controls_per_curve": N_CONTROLS,
        "seed_base": SEED_BASE,
        "brute_checks_ok": brute_checks_ok,
        "curves_z_gt_3": z_gt_3_count,
        "curves_abs_z_gt_3": abs_z_gt_3_count,
        "max_abs_z": round(max(abs(c["z"]) for c in curves_out), 4),
        "no_sub_sqrt_claim": True,
        "curves": curves_out,
    }

    elapsed = time.perf_counter() - t0
    print("-" * 98)
    print(
        f"Verdict: {verdict.upper()} (curves with z > +3: {z_gt_3_count}/4, |z| > 3: {abs_z_gt_3_count}/4, "
        f"max |z|={res['max_abs_z']:.4f}, brute_checks={brute_checks_ok}/4, violations={violations}, ok={res['ok']})"
    )
    print(f"[verify_t9971_quartic_fb] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
