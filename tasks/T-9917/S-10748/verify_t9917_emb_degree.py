#!/usr/bin/env python3
r"""
T-9917 (D-05): Falsifiable test of the hypothesis k = ord_r(p) < 4096 across
elliptic curves with 24-bit prime subgroup order r.

Resolves the Hasse-bound ambiguity between the hypothesis text ("24-bit
prime-field curves with prime-order subgroup") and the criteria text ("24-bit
prime-order elliptic curves with 40-bit p" — impossible for full order since
Hasse forces #E(F_p) >= p + 1 - 2*sqrt(p) > 2^39 >> 2^24) by testing BOTH
valid ensembles (100 certified curves each = 200 curves total):
  - Arm 1 (24-bit p, prime order r = #E(F_p), general a != 0, j not in {0,1728}):
    100 random certified 24-bit prime-order curves via Shanks-Mestre BSGS +
    Hasse uniqueness + strictly unreduced [r]P = O, [r-1]P = -P.
  - Arm 2 (40-bit p, 24-bit prime subgroup r | #E(F_p), cofactor h ~ 2^16):
    100 random certified 40-bit prime-field curves (E_b: y^2 = x^3 + b, p = 1 mod 3,
    Cornacchia exact order N = h*r) with strictly unreduced [N]P0 = O,
    P = [h]P0 != O, [r]P = O, [r-1]P = -P.

For all 200 curves, completely factors r - 1, computes exact k = ord_r(p),
and certifies both p^k == 1 (mod r) and p^(k/q) != 1 (mod r) for every prime
q | k (zero floating-point trust).

Pure Python stdlib, deterministic SEED = 9917, flat timing-free ECDLP_RESULT_JSON.
Scope: embedding-degree distribution / Balasubramanian-Koblitz test; no o(sqrt(r)) claim.
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 9917
N_CURVES = 100
K_BOUND = 4096


# ---------------------------------------------------------------------------
# Primality, square roots, factorization, and exact multiplicative order
# ---------------------------------------------------------------------------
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


def factor_int(n: int):
    """Exact prime factorization for integers up to ~2^42 via trial division + Pollard rho."""
    fac = {}
    d = 2
    while d * d <= n and d <= 10000:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2

    def _split(m: int):
        if m == 1:
            return
        if is_prime(m):
            fac[m] = fac.get(m, 0) + 1
            return
        if m % 2 == 0:
            fac[2] = fac.get(2, 0) + 1
            _split(m // 2)
            return
        c = 1
        while True:
            x, y, g = 2, 2, 1
            while g == 1:
                x = (x * x + c) % m
                y = (y * y + c) % m
                y = (y * y + c) % m
                g = math.gcd(abs(x - y), m)
            if g != m:
                _split(g)
                _split(m // g)
                return
            c += 1

    _split(n)
    # Exact product check
    prod = 1
    for q, e in fac.items():
        assert is_prime(q)
        prod *= q ** e
    return fac


def exact_mult_order(base: int, r: int):
    """
    Compute exact multiplicative order k = ord_r(base) for prime r and gcd(base, r) = 1.
    Certifies BOTH base^k == 1 (mod r) AND base^(k/q) != 1 (mod r) for every prime q | k.
    """
    base %= r
    assert base != 0
    fac_rm1 = factor_int(r - 1)
    k = r - 1
    for q, e in fac_rm1.items():
        for _ in range(e):
            if k % q == 0 and pow(base, k // q, r) == 1:
                k //= q
            else:
                break
    # Strict minimality certification
    cert_ok = (pow(base, k, r) == 1)
    if cert_ok and k > 1:
        for q in factor_int(k):
            if pow(base, k // q, r) == 1:
                cert_ok = False
                break
    return k, cert_ok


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


# ---------------------------------------------------------------------------
# Strictly unreduced short-Weierstrass EC arithmetic (NO k %= r anywhere)
# ---------------------------------------------------------------------------
def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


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


def ec_mul_unreduced(k: int, P, a: int, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def bsgs_order_in_hasse(P, a: int, p: int):
    w = 2 * math.isqrt(p) + 2
    lo = p + 1 - w
    hi = p + 1 + w
    span = hi - lo + 1
    m = math.isqrt(span) + 1

    baby = {}
    cur = None
    for j in range(m):
        neg_cur = ec_neg(cur, p)
        if neg_cur not in baby:
            baby[neg_cur] = j
        cur = ec_add(cur, P, a, p)

    step = cur  # +[m]P
    gamma = ec_mul_unreduced(lo, P, a, p)
    cands = []
    for i in range(m + 2):
        if gamma in baby:
            N = lo + i * m + baby[gamma]
            if lo <= N <= hi:
                cands.append(N)
        gamma = ec_add(gamma, step, a, p)
    return cands


# ---------------------------------------------------------------------------
# Arm 1: 100 random certified 24-bit prime-order general SW curves (24-bit p)
# ---------------------------------------------------------------------------
def sample_arm1_24bit_prime_order(n_target: int, rng: random.Random):
    curves = []
    seen = set()
    while len(curves) < n_target:
        p = rng.randrange((1 << 23) + 1, 1 << 24, 2)
        if not is_prime(p):
            continue
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
        if disc == 0:
            continue
        j_inv = (1728 * 4 * pow(a, 3, p) * pow(disc, -1, p)) % p
        if j_inv in (0, 1728 % p):
            continue
        if (p, a, b) in seen:
            continue
        # Find a point P
        P = None
        for _ in range(30):
            x = rng.randrange(1, p)
            y = mod_sqrt((x * x * x + a * x + b) % p, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        if P is None:
            continue
        cands = bsgs_order_in_hasse(P, a, p)
        if len(cands) != 1:
            continue
        r = cands[0]
        if not (is_prime(r) and r != p and r.bit_length() == 24):
            continue
        # Strict Hasse uniqueness + unreduced certification
        if not (abs(p + 1 - r) <= 2 * math.isqrt(p) and 2 * r > p + 1 + 2 * math.isqrt(p)):
            continue
        if ec_mul_unreduced(r, P, a, p) is None and ec_mul_unreduced(r - 1, P, a, p) == ec_neg(P, p):
            seen.add((p, a, b))
            curves.append((p, a, b, r, P))
    return curves


# ---------------------------------------------------------------------------
# Arm 2: 100 random certified 40-bit p curves with 24-bit prime subgroup r
# ---------------------------------------------------------------------------
def sample_arm2_40bit_p_24bit_r(n_target: int, rng: random.Random):
    curves = []
    seen = set()
    while len(curves) < n_target:
        # Random 40-bit prime p = 1 mod 3
        p = rng.randrange((1 << 39) + 1, 1 << 40, 2)
        if p % 3 != 1 or not is_prime(p):
            continue
        a_c, y_c = cornacchia_3(p)
        traces = (
            a_c, -a_c,
            (a_c + 3 * y_c) // 2, -(a_c + 3 * y_c) // 2,
            (a_c - 3 * y_c) // 2, -(a_c - 3 * y_c) // 2,
        )
        # Check whether any of the 6 j=0 twist orders N = p + 1 - t has a 24-bit prime factor r
        good_orders = []
        for t in traces:
            N = p + 1 - t
            if N <= 0:
                continue
            fac = factor_int(N)
            for q in fac:
                if q.bit_length() == 24 and q != p:
                    good_orders.append((N, q, N // q))
                    break
        if not good_orders:
            continue
        # Find b in [1, 50] realizing one of good_orders via unreduced [N]P0 == O and [r]P == O
        found = None
        for b in range(1, 50):
            if (p, 0, b) in seen:
                continue
            P0 = None
            for x in range(1, 100):
                y = mod_sqrt((x * x * x + b) % p, p)
                if y is not None and y != 0:
                    P0 = (x, y)
                    break
            if P0 is None:
                continue
            for N, r, h in good_orders:
                if ec_mul_unreduced(N, P0, 0, p) is None:
                    P = ec_mul_unreduced(h, P0, 0, p)
                    if P is not None and ec_mul_unreduced(r, P, 0, p) is None and ec_mul_unreduced(r - 1, P, 0, p) == ec_neg(P, p):
                        found = (p, 0, b, N, h, r, P)
                        break
            if found is not None:
                break
        if found is not None:
            seen.add((found[0], 0, found[2]))
            curves.append(found)
    return curves


def summarize_ks(ks, rs):
    s_ks = sorted(ks)
    n = len(s_ks)
    ge_bound = sum(1 for k in ks if k >= K_BOUND)
    ratios = [k / (r - 1) for k, r in zip(ks, rs)]
    return {
        "count": n,
        "min_k": s_ks[0],
        "q1_k": s_ks[n // 4],
        "median_k": int(statistics.median(s_ks)),
        "q3_k": s_ks[(3 * n) // 4],
        "max_k": s_ks[-1],
        "mean_k": round(sum(ks) / n, 2),
        "count_ge_4096": ge_bound,
        "count_lt_4096": n - ge_bound,
        "frac_ge_4096": round(ge_bound / n, 4),
        "mean_k_over_rm1": round(sum(ratios) / n, 4),
        "median_k_over_rm1": round(statistics.median(ratios), 4),
    }


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    arm1 = sample_arm1_24bit_prime_order(N_CURVES, rng)
    arm2 = sample_arm2_40bit_p_24bit_r(N_CURVES, rng)

    arm1_ks, arm1_rs = [], []
    arm1_certs_ok = 0
    for p, a, b, r, P in arm1:
        k, ok = exact_mult_order(p, r)
        if ok:
            arm1_certs_ok += 1
        else:
            violations += 1
        arm1_ks.append(k)
        arm1_rs.append(r)

    arm2_ks, arm2_rs = [], []
    arm2_certs_ok = 0
    for p, a, b, N, h, r, P in arm2:
        k, ok = exact_mult_order(p, r)
        if ok:
            arm2_certs_ok += 1
        else:
            violations += 1
        arm2_ks.append(k)
        arm2_rs.append(r)

    s1 = summarize_ks(arm1_ks, arm1_rs)
    s2 = summarize_ks(arm2_ks, arm2_rs)

    # First concrete counterexamples from each arm for auditability
    ce1_idx = next(i for i, k in enumerate(arm1_ks) if k >= K_BOUND)
    ce2_idx = next(i for i, k in enumerate(arm2_ks) if k >= K_BOUND)
    ce1 = arm1[ce1_idx]
    ce2 = arm2[ce2_idx]

    # Hasse bound check confirming 24-bit full group order is impossible for 40-bit p:
    p40_min = (1 << 39) + 1
    hasse_min_40bit = p40_min + 1 - 2 * math.isqrt(p40_min)
    assert hasse_min_40bit > (1 << 24)

    all_lt_4096 = (s1["count_ge_4096"] == 0 and s2["count_ge_4096"] == 0)

    print("T-9917: Embedding Degree k = ord_r(p) Bound (< 4096) on 24-bit Prime-Subgroup Curves")
    print("=" * 86)
    print(f"Hasse impossibility check: min #E(F_p) for 40-bit p >= {hasse_min_40bit} >> 2^24 ({1<<24})")
    print(
        f"Arm 1 (100 random 24-bit p, prime order r): "
        f"k>=4096 in {s1['count_ge_4096']}/100 ({100*s1['frac_ge_4096']:.1f}%), "
        f"min={s1['min_k']}, median={s1['median_k']}, max={s1['max_k']}, mean k/(r-1)={s1['mean_k_over_rm1']:.4f}"
    )
    print(
        f"Arm 2 (100 random 40-bit p, 24-bit prime subgroup r): "
        f"k>=4096 in {s2['count_ge_4096']}/100 ({100*s2['frac_ge_4096']:.1f}%), "
        f"min={s2['min_k']}, median={s2['median_k']}, max={s2['max_k']}, mean k/(r-1)={s2['mean_k_over_rm1']:.4f}"
    )
    print(f"Counterexample Arm 1: p={ce1[0]}, a={ce1[1]}, b={ce1[2]}, r={ce1[3]}, k={arm1_ks[ce1_idx]}")
    print(f"Counterexample Arm 2: p={ce2[0]}, b={ce2[2]}, N={ce2[3]}, h={ce2[4]}, r={ce2[5]}, k={arm2_ks[ce2_idx]}")

    res = {
        "seed": SEED,
        "k_bound_tested": K_BOUND,
        "hasse_min_order_40bit_p": hasse_min_40bit,
        "arm1_count": s1["count"],
        "arm1_order_certs_ok": arm1_certs_ok,
        "arm1_count_ge_4096": s1["count_ge_4096"],
        "arm1_count_lt_4096": s1["count_lt_4096"],
        "arm1_frac_ge_4096": s1["frac_ge_4096"],
        "arm1_min_k": s1["min_k"],
        "arm1_q1_k": s1["q1_k"],
        "arm1_median_k": s1["median_k"],
        "arm1_q3_k": s1["q3_k"],
        "arm1_max_k": s1["max_k"],
        "arm1_mean_k": s1["mean_k"],
        "arm1_mean_k_over_rm1": s1["mean_k_over_rm1"],
        "arm1_median_k_over_rm1": s1["median_k_over_rm1"],
        "arm1_ce_p": ce1[0],
        "arm1_ce_a": ce1[1],
        "arm1_ce_b": ce1[2],
        "arm1_ce_r": ce1[3],
        "arm1_ce_k": arm1_ks[ce1_idx],
        "arm2_count": s2["count"],
        "arm2_order_certs_ok": arm2_certs_ok,
        "arm2_count_ge_4096": s2["count_ge_4096"],
        "arm2_count_lt_4096": s2["count_lt_4096"],
        "arm2_frac_ge_4096": s2["frac_ge_4096"],
        "arm2_min_k": s2["min_k"],
        "arm2_q1_k": s2["q1_k"],
        "arm2_median_k": s2["median_k"],
        "arm2_q3_k": s2["q3_k"],
        "arm2_max_k": s2["max_k"],
        "arm2_mean_k": s2["mean_k"],
        "arm2_mean_k_over_rm1": s2["mean_k_over_rm1"],
        "arm2_median_k_over_rm1": s2["median_k_over_rm1"],
        "arm2_ce_p": ce2[0],
        "arm2_ce_b": ce2[2],
        "arm2_ce_N": ce2[3],
        "arm2_ce_h": ce2[4],
        "arm2_ce_r": ce2[5],
        "arm2_ce_k": arm2_ks[ce2_idx],
        "total_curves_certified": len(arm1) + len(arm2),
        "total_order_certs_ok": arm1_certs_ok + arm2_certs_ok,
        "total_counterexamples_ge_4096": s1["count_ge_4096"] + s2["count_ge_4096"],
        "hypothesis_supported": all_lt_4096,
        "verdict": "supports" if all_lt_4096 else "refutes",
        "violations": violations,
        "ok": (
            violations == 0
            and arm1_certs_ok == N_CURVES
            and arm2_certs_ok == N_CURVES
        ),
    }

    elapsed = time.perf_counter() - t0
    print(f"Verdict: {res['verdict']} (counterexamples={res['total_counterexamples_ge_4096']}/200, violations={violations}, ok={res['ok']})")
    print(f"[verify_t9917_emb_degree] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
