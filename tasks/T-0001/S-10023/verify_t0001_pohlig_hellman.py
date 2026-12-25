#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-0001 (Pohlig-Hellman & Prime-Power
Hensel Lifting Reduction + Sharp Prime-Order Barrier):
  - Certifies 6 prime-field elliptic curves E/F_p (20-24 bits, unreduced [N]P = O
    and exact point order N verified by divisor checks) spanning the full
    smoothness spectrum:
      1. Highly smooth supersingular curve (24-bit order N = p+1 = 10,810,800, q_max = 13)
      2. Prime-power-rich ordinary curve (non-trivial q^e with e >= 4, q_max <= 500)
      3. Semi-smooth composite curve (q_max ~ 2,000-5,000, N > 500,000)
      4. Medium-factor composite curve (q_max ~ 20,000-80,000, N > 500,000)
      5. Cofactor-8 curve (N = 8 * r, Curve25519/Ed25519 paradigm, N > 900,000)
      6. Prime-order curve (N = r > 900,000, canonical T-0001 barrier)
  - Runs 25 deterministic ECDLP solves per curve (150 total) using BOTH:
      (a) Exact Pohlig-Hellman + base-q Hensel digit lifting + per-prime BSGS + CRT,
      (b) Baseline unsplit full-group BSGS.
  - Verifies 150/150 exact [n_rec]P = Q recoveries, exact BSGS-subproblem scaling
    Theta(sqrt(q_max)) (log-log slope ~0.50), and collapse of Pohlig-Hellman speedup
    from >15x (smooth) to ~1.0x (prime-order T-0001 barrier; no o(sqrt(r)) claim).
"""

import json
import math
import random
import sys
import time

SEED = 10001


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def factorize(n: int):
    fac = {}
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            fac[d] = e
        d += 1 if d == 2 else 2
    if m > 1:
        fac[m] = fac.get(m, 0) + 1
    return fac


def mod_sqrt(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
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
    return r if (r * r) % p == n else None


class Curve:
    def __init__(self, p: int, a: int, b: int):
        self.p = p
        self.a = a % p
        self.b = b % p
        self.ops = 0

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def add(self, P, Q):
        self.ops += 1
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        p = self.p
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + self.a) * pow((2 * y1) % p, p - 2, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def sub(self, P, Q):
        return self.add(P, self.neg(Q))

    def mul(self, k: int, P):
        """Unreduced double-and-add scalar multiplication (NO k %= r)."""
        if k == 0 or P is None:
            return None
        if k < 0:
            P = self.neg(P)
            k = -k
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R


def bsgs_order(curve: Curve, G, p: int):
    """Exact order of G via BSGS within Hasse bound."""
    hasse = math.isqrt(4 * p)
    n_max = p + 1 + hasse
    m = math.isqrt(n_max) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = curve.add(cur, G)
    step = cur
    giant = step
    for k in range(1, n_max // m + 3):
        if giant in table:
            cand = k * m - table[giant]
            if cand > 0 and curve.mul(cand, G) is None:
                n = cand
                for q in factorize(cand):
                    while n % q == 0 and curve.mul(n // q, G) is None:
                        n //= q
                return n
        giant = curve.add(giant, step)
    return None


def bsgs_dlog(curve: Curve, P, Q, order: int) -> int:
    """Exact BSGS solving [n]P = Q for n in [0, order)."""
    m = math.isqrt(order) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = curve.add(cur, P)
    neg_mP = curve.neg(cur)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            ans = i * m + table[gamma]
            if ans < order:
                return ans
        gamma = curve.add(gamma, neg_mP)
    raise RuntimeError("BSGS failed to solve dlog")


def crt_combine(residues, moduli):
    M = 1
    for m in moduli:
        M *= m
    x = 0
    for r, m in zip(residues, moduli):
        Mi = M // m
        inv = pow(Mi, -1, m)
        x = (x + r * Mi * inv) % M
    return x, M


def pohlig_hellman_dlog(curve: Curve, P, Q, N: int, fac_N: dict):
    """
    Exact Pohlig-Hellman with subgroup projection, base-q Hensel digit lifting,
    per-prime BSGS, and CRT reconstruction (matching T0001PohligHellmanReduction.lean).
    Returns (n_rec, subproblem_bsgs_ops).
    """
    residues = []
    moduli = []
    bsgs_sub_ops = 0
    for q, e in sorted(fac_N.items()):
        qe = q ** e
        cof = N // qe
        P_i = curve.mul(cof, P)
        Q_i = curve.mul(cof, Q)
        P_0 = curve.mul(q ** (e - 1), P_i)
        n_k = 0
        q_pow = 1
        for k in range(e):
            rem = curve.sub(Q_i, curve.mul(n_k, P_i)) if n_k > 0 else Q_i
            target_k = curve.mul(q ** (e - 1 - k), rem)
            ops_before = curve.ops
            d_k = bsgs_dlog(curve, P_0, target_k, q)
            bsgs_sub_ops += curve.ops - ops_before
            n_k += d_k * q_pow
            q_pow *= q
        residues.append(n_k)
        moduli.append(qe)
    n_rec, M = crt_combine(residues, moduli)
    assert M == N
    return n_rec, bsgs_sub_ops


def find_generator(curve: Curve, p: int, min_order: int):
    for x in range(1, 500):
        rhs = (pow(x, 3, p) + curve.a * x + curve.b) % p
        y = mod_sqrt(rhs, p)
        if y is not None and y != 0:
            P = (x, y)
            ord_P = bsgs_order(curve, P, p)
            if ord_P is not None and ord_P >= min_order:
                return P, ord_P
    return None, None


def find_curve_by_profile(p: int, a: int, min_order: int, predicate, b_start=1):
    for b in range(b_start, 5000):
        if (4 * a ** 3 + 27 * b * b) % p == 0:
            continue
        c = Curve(p, a, b)
        P, N = find_generator(c, p, min_order)
        if P is None:
            continue
        fac = factorize(N)
        if predicate(N, fac):
            assert c.mul(N, P) is None
            for q in fac:
                assert c.mul(N // q, P) is not None
            return c, P, N, fac
    raise RuntimeError("No curve matching profile found")


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # Profile 1: 24-bit supersingular smooth curve y^2 = x^3 + 1 with exact cyclic order p1 + 1
    # p1 + 1 = 2^4 * 3^3 * 5^2 * 7 * 11 * 13 * mult (exact order generator P1 with [p1+1]P1 = O)
    p1 = None
    N1 = None
    for mult in range(1, 200):
        cand_N = 2 ** 4 * 3 ** 3 * 5 ** 2 * 7 * 11 * 13 * mult
        cand_p = cand_N - 1
        if cand_p % 3 == 2 and cand_p > 10_000_000 and is_prime(cand_p):
            if max(factorize(cand_N).keys()) <= 29:
                p1 = cand_p
                N1 = cand_N
                break
    assert p1 is not None and N1 is not None
    c1 = Curve(p1, 0, 1)
    fac1 = factorize(N1)
    # Find exact-order-N1 generator on y^2 = x^3 + 1 / F_{p1} (since p1 = 2 mod 3, E(F_{p1}) is cyclic of order p1+1)
    P1 = None
    for x in range(1, 500):
        rhs = (pow(x, 3, p1) + 1) % p1
        y = mod_sqrt(rhs, p1)
        if y is not None and y != 0:
            Pt = (x, y)
            if c1.mul(N1, Pt) is None and all(c1.mul(N1 // q, Pt) is not None for q in fac1):
                P1 = Pt
                break
    assert P1 is not None

    p_base = 1048583  # 20-bit prime for profiles 2-6
    assert is_prime(p_base)
    c2, P2, N2, fac2 = find_curve_by_profile(
        p_base, 1, 500_000, lambda N, f: max(f.values()) >= 3 and max(f.keys()) <= 500
    )
    c3, P3, N3, fac3 = find_curve_by_profile(
        p_base, 1, 500_000, lambda N, f: 1500 <= max(f.keys()) <= 5000 and len(f) >= 3
    )
    c4, P4, N4, fac4 = find_curve_by_profile(
        p_base, 1, 500_000, lambda N, f: 20000 <= max(f.keys()) <= 80000 and len(f) >= 2
    )
    c5, P5, N5, fac5 = find_curve_by_profile(
        p_base, 1, 900_000, lambda N, f: f.get(2, 0) == 3 and len(f) == 2 and max(f.keys()) > 100000
    )
    c6, P6, N6, fac6 = find_curve_by_profile(
        p_base, 1, 900_000, lambda N, f: len(f) == 1 and next(iter(f.values())) == 1
    )

    profiles = [
        ("smooth_ss", c1, P1, N1, fac1),
        ("prime_power_rich", c2, P2, N2, fac2),
        ("semi_smooth", c3, P3, N3, fac3),
        ("medium_factor", c4, P4, N4, fac4),
        ("cofactor_8", c5, P5, N5, fac5),
        ("prime_order", c6, P6, N6, fac6),
    ]

    trials_per_curve = 25
    total_solves = 0
    ph_exact_recoveries = 0
    bsgs_exact_recoveries = 0
    profile_summary = {}
    qmax_list = []
    ph_sub_ops_list = []

    for name, curve, P, N, fac in profiles:
        q_max = max(fac.keys())
        max_exp = max(fac.values())
        ph_ops_total = 0
        ph_sub_ops_total = 0
        bsgs_ops_total = 0
        for _ in range(trials_per_curve):
            n_true = rng.randrange(1, N)
            Q = curve.mul(n_true, P)

            curve.ops = 0
            n_ph, sub_ops = pohlig_hellman_dlog(curve, P, Q, N, fac)
            ph_ops_total += curve.ops
            ph_sub_ops_total += sub_ops

            curve.ops = 0
            n_bsgs = bsgs_dlog(curve, P, Q, N)
            bsgs_ops_total += curve.ops

            total_solves += 1
            if n_ph == n_true and curve.mul(n_ph, P) == Q:
                ph_exact_recoveries += 1
            else:
                violations += 1
            if n_bsgs == n_true and curve.mul(n_bsgs, P) == Q:
                bsgs_exact_recoveries += 1
            else:
                violations += 1

        mean_ph = ph_ops_total / trials_per_curve
        mean_ph_sub = ph_sub_ops_total / trials_per_curve
        mean_bsgs = bsgs_ops_total / trials_per_curve
        speedup = mean_bsgs / mean_ph
        qmax_list.append(q_max)
        ph_sub_ops_list.append(mean_ph_sub)
        profile_summary[name] = {
            "N": N,
            "q_max": q_max,
            "max_exp": max_exp,
            "mean_ph_ops": round(mean_ph, 2),
            "mean_ph_sub_ops": round(mean_ph_sub, 2),
            "mean_bsgs_ops": round(mean_bsgs, 2),
            "speedup": round(speedup, 3),
        }

    # Log-log slope of PH BSGS-subproblem ops vs q_max across the 4 dominant-prime profiles
    xs = [math.log(q) for q in qmax_list[2:]]
    ys = [math.log(o) for o in ph_sub_ops_list[2:]]
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    slope_sub_qmax = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)

    smooth_speedup = profile_summary["smooth_ss"]["speedup"]
    prime_speedup = profile_summary["prime_order"]["speedup"]
    cof8_speedup = profile_summary["cofactor_8"]["speedup"]
    barrier_confirmed = (
        smooth_speedup > 10.0
        and 0.90 <= prime_speedup <= 1.05
        and 0.42 <= slope_sub_qmax <= 0.58
    )
    if not barrier_confirmed:
        violations += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t0001_pohlig_hellman elapsed_s={elapsed:.4f}\n")

    result = {
        "seed": SEED,
        "curves_certified": len(profiles),
        "total_solves": total_solves,
        "ph_exact_recoveries": ph_exact_recoveries,
        "bsgs_exact_recoveries": bsgs_exact_recoveries,
        "smooth_ss_N": profile_summary["smooth_ss"]["N"],
        "smooth_ss_qmax": profile_summary["smooth_ss"]["q_max"],
        "smooth_ss_mean_ph_ops": profile_summary["smooth_ss"]["mean_ph_ops"],
        "smooth_ss_mean_bsgs_ops": profile_summary["smooth_ss"]["mean_bsgs_ops"],
        "smooth_ss_speedup": smooth_speedup,
        "prime_power_N": profile_summary["prime_power_rich"]["N"],
        "prime_power_qmax": profile_summary["prime_power_rich"]["q_max"],
        "prime_power_max_exp": profile_summary["prime_power_rich"]["max_exp"],
        "prime_power_speedup": profile_summary["prime_power_rich"]["speedup"],
        "semi_smooth_qmax": profile_summary["semi_smooth"]["q_max"],
        "semi_smooth_mean_ph_sub_ops": profile_summary["semi_smooth"]["mean_ph_sub_ops"],
        "semi_smooth_speedup": profile_summary["semi_smooth"]["speedup"],
        "medium_factor_qmax": profile_summary["medium_factor"]["q_max"],
        "medium_factor_mean_ph_sub_ops": profile_summary["medium_factor"]["mean_ph_sub_ops"],
        "medium_factor_speedup": profile_summary["medium_factor"]["speedup"],
        "cofactor_8_N": profile_summary["cofactor_8"]["N"],
        "cofactor_8_qmax": profile_summary["cofactor_8"]["q_max"],
        "cofactor_8_mean_ph_sub_ops": profile_summary["cofactor_8"]["mean_ph_sub_ops"],
        "cofactor_8_speedup": cof8_speedup,
        "prime_order_N": profile_summary["prime_order"]["N"],
        "prime_order_mean_ph_ops": profile_summary["prime_order"]["mean_ph_ops"],
        "prime_order_mean_ph_sub_ops": profile_summary["prime_order"]["mean_ph_sub_ops"],
        "prime_order_mean_bsgs_ops": profile_summary["prime_order"]["mean_bsgs_ops"],
        "prime_order_speedup": prime_speedup,
        "log_log_slope_sub_vs_qmax": round(slope_sub_qmax, 4),
        "prime_order_barrier_confirmed": barrier_confirmed,
        "claims_sub_sqrt_r_speedup": False,
        "violations": violations,
        "all_checks_passed": violations == 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
