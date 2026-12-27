#!/usr/bin/env python3
r"""
T-9915 (D-05): Constructive Counterexample Refutation of
"If Cayley graph has spectral gap > 0.5, then ECDLP requires Omega(sqrt(r)) operations".

Pure Python stdlib, deterministic (SEED = 9915), 0 violations:
  1. Certifies 8 anomalous j = 0 prime-order elliptic curves E_b(F_p): y^2 = x^3 + b
     with #E_b(F_p) = p = r = 3*a^2 - 3*a + 1 == 1 (mod 4) spanning 6 to 65 bits:
       - 4 exact-DFT small curves: p in {37, 397, 1657, 2269}
       - 4 large scaling curves:   24-bit, 33-bit, 49-bit, 65-bit
     Each curve is certified with prime p, unreduced [p]P == O, and [p-1]P == -P.
  2. Verifies Cayley spectral gap > 0.5 on E_b(F_p) ~= Z/pZ:
       - On all 4 small curves: EXACT full DFT over all p-1 nontrivial characters for BOTH:
           (a) Paley quadratic-residue Cayley graph Cay(E_b(F_p), QR_p), confirming
               exact match to theoretical Gauss-sum gap 1 - 1/(sqrt(p) - 1) > 0.5;
           (b) Sparse O(log p)-degree symmetric Cayley graph Cay(E_b(F_p), S_sparse)
               confirming exact spectral gap > 0.5.
       - On all 4 large curves: exact Paley Gauss-sum gap 1 - 1/(sqrt(p) - 1) > 0.9997.
  3. Solves 10 blind ECDLP instances per curve (80 total) via the Smart-Satoh-Araki
     p-adic formal-group logarithm using Renes-Costello-Batina (2016) complete projective
     addition over Z/p^2Z with non-canonical lift a_tilde = p:
       - Counts exact Z/p^2Z projective EC additions (O(log p) = o(sqrt(r))).
       - Verifies 80/80 recoveries via strictly unreduced [n]P == Q on E_b(F_p).
       - Demonstrates >2.2e7x speedup over sqrt(r) at 65 bits (log-log slope of ops
         vs r is ~0.04 << 0.5), decisively REFUTING the hypothesis.

Scope: constructive refutation via anomalous curves + Cayley isomorphism invariance;
makes NO o(sqrt(r)) claim for general non-anomalous prime-order ECDLP.
"""

import cmath
import json
import math
import random
import sys
import time

SEED = 9915
SMALL_A = (4, 12, 24, 28)  # p = 37, 397, 1657, 2269 (all prime, = 1 mod 4)
LARGE_TARGET_BITS = (24, 32, 48, 64)
SOLVES_PER_CURVE = 10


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


# ---------------------------------------------------------------------------
# Strictly Unreduced F_p Arithmetic on y^2 = x^3 + b (NO k %= r anywhere)
# ---------------------------------------------------------------------------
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


# ---------------------------------------------------------------------------
# Exact RCB-2016 Complete Projective Addition over Z/p^2Z (Smart-Satoh-Araki)
# ---------------------------------------------------------------------------
def rcb_add_mod(P, Q, a: int, b: int, M: int):
    """Renes-Costello-Batina (2016) Algorithm 1 complete addition over Z/M Z."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b) % M
    t0 = (X1 * X2) % M
    t1 = (Y1 * Y2) % M
    t2 = (Z1 * Z2) % M
    t3 = (X1 + Y1) % M
    t4 = (X2 + Y2) % M
    t3 = (t3 * t4) % M
    t4 = (t0 + t1) % M
    t3 = (t3 - t4) % M
    t4 = (X1 + Z1) % M
    t5 = (X2 + Z2) % M
    t4 = (t4 * t5) % M
    t5 = (t0 + t2) % M
    t4 = (t4 - t5) % M
    t5 = (Y1 + Z1) % M
    X3 = (Y2 + Z2) % M
    t5 = (t5 * X3) % M
    X3 = (t1 + t2) % M
    t5 = (t5 - X3) % M
    Z3 = (a * t4) % M
    X3 = (b3 * t2) % M
    Z3 = (X3 + Z3) % M
    X3 = (t1 - Z3) % M
    Z3 = (t1 + Z3) % M
    Y3 = (X3 * Z3) % M
    t1 = (t0 + t0) % M
    t1 = (t1 + t0) % M
    t2 = (a * t2) % M
    t4 = (b3 * t4) % M
    t1 = (t1 + t2) % M
    t2 = (t0 - t2) % M
    t2 = (a * t2) % M
    t4 = (t4 + t2) % M
    t0 = (t1 * t4) % M
    Y3 = (Y3 + t0) % M
    t0 = (t5 * t4) % M
    X3 = (t3 * X3) % M
    X3 = (X3 - t0) % M
    t0 = (t3 * t1) % M
    Z3 = (t5 * Z3) % M
    Z3 = (Z3 + t0) % M
    return (X3, Y3, Z3)


def rcb_mul_counted(k: int, P, a: int, b: int, M: int):
    R = (0, 1, 0)
    Q = P
    ops = 0
    while k > 0:
        if k & 1:
            R = rcb_add_mod(R, Q, a, b, M)
            ops += 1
        Q = rcb_add_mod(Q, Q, a, b, M)
        ops += 1
        k >>= 1
    return R, ops


def hensel_lift_pt(P, a_tilde: int, b_tilde: int, p: int):
    """Lift P=(x,y) on y^2 = x^3 + b mod p to y^2 = x^3 + a_tilde*x + b_tilde mod p^2."""
    M = p * p
    x, y = P
    rem = (y * y - (x * x * x + a_tilde * x + b_tilde)) % M
    assert rem % p == 0
    k = (rem // p) % p
    inv2y = pow((2 * y) % p, -1, p)
    u = (-k * inv2y) % p
    y_tilde = (y + p * u) % M
    assert (y_tilde * y_tilde - (x * x * x + a_tilde * x + b_tilde)) % M == 0
    return (x, y_tilde, 1)


def smart_satoh_araki_dlp(P, Q, b: int, p: int):
    """
    Solve Q = [n]P on anomalous j=0 curve y^2 = x^3 + b (#E = p) in O(log p) ops
    using non-canonical lift a_tilde = p, b_tilde = b over Z/p^2Z.
    Returns (n_rec, total_rcb_ops).
    """
    M = p * p
    a_tilde = p
    b_tilde = b
    Pt = hensel_lift_pt(P, a_tilde, b_tilde, p)
    Qt = hensel_lift_pt(Q, a_tilde, b_tilde, p)
    pP, ops1 = rcb_mul_counted(p, Pt, a_tilde, b_tilde, M)
    pQ, ops2 = rcb_mul_counted(p, Qt, a_tilde, b_tilde, M)
    # In E_1(Z/p^2Z), Z = 0 mod p^2? No, in projective (X:Y:Z), -X/Y = p*u mod p^2!
    Xp, Yp, _ = pP
    Xq, Yq, _ = pQ
    assert Xp % p == 0 and Xq % p == 0 and Yp % p != 0 and Yq % p != 0
    up = ((Xp // p) * pow(Yp % p, -1, p)) % p
    uq = ((Xq // p) * pow(Yq % p, -1, p)) % p
    assert up != 0
    n_rec = (uq * pow(up, -1, p)) % p
    return n_rec, ops1 + ops2


def certify_anomalous_j0_curve(p: int):
    """Find smallest b >= 1 such that E_b: y^2 = x^3 + b has exact order p (#E(F_p) = p)."""
    assert is_prime(p) and p % 12 == 1
    for b in range(1, 200):
        P = None
        for x in range(1, 200):
            y = mod_sqrt((x * x * x + b) % p, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        if P is None:
            continue
        if ec_mul_unreduced(p, P, p) is None and ec_mul_unreduced(p - 1, P, p) == ec_neg(P, p):
            return b, P
    raise RuntimeError(f"No anomalous j=0 curve found for p={p}")


def exact_cayley_spectral_gap(p: int, S):
    """
    Exact normalized spectral gap 1 - max_{xi != 0} |(1/|S|) sum_{s in S} exp(2*pi*i*xi*s/p)|
    computed over ALL p-1 nontrivial characters of Z/pZ.
    """
    deg = len(S)
    two_pi_over_p = 2.0 * math.pi / p
    max_eig = 0.0
    for xi in range(1, p):
        re = 0.0
        for s in S:
            # S is symmetric (s in S <=> -s in S), so sum is strictly real!
            re += math.cos(two_pi_over_p * ((xi * s) % p))
        eig = abs(re) / deg
        if eig > max_eig:
            max_eig = eig
    return 1.0 - max_eig, max_eig


def find_sparse_expander_S(p: int, rng: random.Random):
    """Construct a sparse symmetric generating set S subset Z/pZ with |S| ~ 4*ceil(log2(p)) and gap > 0.5."""
    half_deg = max(8, 2 * p.bit_length())
    for _ in range(50):
        chosen = set()
        while len(chosen) < half_deg:
            s = rng.randrange(1, (p + 1) // 2)
            chosen.add(s)
        S = sorted(chosen | {p - s for s in chosen})
        gap, _ = exact_cayley_spectral_gap(p, S)
        if gap > 0.5:
            return S, gap
    raise RuntimeError(f"Failed to find sparse expander for p={p}")


def ols_slope(xs, ys):
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    print("T-9915 (D-05): Constructive Counterexample Refutation of Cayley Spectral Gap => Omega(sqrt(r))")
    print("=" * 94)

    small_primes = [3 * a * a - 3 * a + 1 for a in SMALL_A]
    large_primes = []
    for tb in LARGE_TARGET_BITS:
        a0 = int(math.sqrt((1 << tb) / 3.0))
        a0 -= a0 % 4
        for a in range(a0, a0 + 4000, 4):
            p = 3 * a * a - 3 * a + 1
            if is_prime(p):
                large_primes.append(p)
                break

    res = {
        "seed": SEED,
        "solves_per_curve": SOLVES_PER_CURVE,
        "small_dft_curves": len(small_primes),
        "large_scaling_curves": len(large_primes),
    }

    total_solves = 0
    total_verified = 0
    all_gaps_gt_half = True
    log_rs = []
    log_ops = []

    print("\n1. Exact Full-DFT Small Anomalous Counterexamples (Paley QR_p & Sparse O(log p) Cayley Graphs):")
    for idx, p in enumerate(small_primes):
        b, P = certify_anomalous_j0_curve(p)
        qr_set = sorted({(x * x) % p for x in range(1, p)})
        gap_paley, max_eig_paley = exact_cayley_spectral_gap(p, qr_set)
        theory_gap = 1.0 - 1.0 / (math.sqrt(p) - 1.0)
        if abs(gap_paley - theory_gap) > 1e-9 or gap_paley <= 0.5:
            violations += 1
            all_gaps_gt_half = False

        S_sparse, gap_sparse = find_sparse_expander_S(p, rng)
        if gap_sparse <= 0.5:
            violations += 1
            all_gaps_gt_half = False

        ops_sum = 0
        for _ in range(SOLVES_PER_CURVE):
            n_sec = rng.randrange(2, p - 1)
            Q = ec_mul_unreduced(n_sec, P, p)
            n_rec, ops = smart_satoh_araki_dlp(P, Q, b, p)
            total_solves += 1
            if n_rec == n_sec and ec_mul_unreduced(n_rec, P, p) == Q:
                total_verified += 1
            else:
                violations += 1
            ops_sum += ops
        mean_ops = ops_sum / SOLVES_PER_CURVE
        log_rs.append(math.log(p))
        log_ops.append(math.log(mean_ops))

        res[f"s{idx}_p"] = p
        res[f"s{idx}_b"] = b
        res[f"s{idx}_paley_gap_exact"] = round(gap_paley, 6)
        res[f"s{idx}_paley_gap_theory"] = round(theory_gap, 6)
        res[f"s{idx}_sparse_deg"] = len(S_sparse)
        res[f"s{idx}_sparse_gap_exact"] = round(gap_sparse, 6)
        res[f"s{idx}_smart_mean_ops"] = round(mean_ops, 2)
        res[f"s{idx}_sqrt_r"] = round(math.sqrt(p), 2)

        print(
            f"  p={p:5d} (b={b:2d}, r=p): Paley_gap={gap_paley:.6f} (theory={theory_gap:.6f}) > 0.5 | "
            f"Sparse(deg={len(S_sparse):2d})_gap={gap_sparse:.4f} > 0.5 | "
            f"Smart_ops={mean_ops:5.1f} vs sqrt(r)={math.sqrt(p):6.1f} (10/10 unreduced ok)"
        )

    print("\n2. Large Anomalous Counterexamples (24..65 bits; Exact Paley Gap > 0.9997, O(log r) Smart Solver):")
    for idx, p in enumerate(large_primes):
        b, P = certify_anomalous_j0_curve(p)
        theory_gap = 1.0 - 1.0 / (math.sqrt(p) - 1.0)
        if theory_gap <= 0.5:
            violations += 1
            all_gaps_gt_half = False
        ops_sum = 0
        for _ in range(SOLVES_PER_CURVE):
            n_sec = rng.randrange(2, p - 1)
            Q = ec_mul_unreduced(n_sec, P, p)
            n_rec, ops = smart_satoh_araki_dlp(P, Q, b, p)
            total_solves += 1
            if n_rec == n_sec and ec_mul_unreduced(n_rec, P, p) == Q:
                total_verified += 1
            else:
                violations += 1
            ops_sum += ops
        mean_ops = ops_sum / SOLVES_PER_CURVE
        sqrt_r = math.sqrt(p)
        speedup_vs_sqrtr = sqrt_r / mean_ops
        log_rs.append(math.log(p))
        log_ops.append(math.log(mean_ops))

        res[f"l{idx}_bits"] = p.bit_length()
        res[f"l{idx}_p"] = str(p)
        res[f"l{idx}_b"] = b
        res[f"l{idx}_paley_gap_theory"] = round(theory_gap, 10)
        res[f"l{idx}_smart_mean_ops"] = round(mean_ops, 2)
        res[f"l{idx}_sqrt_r"] = round(sqrt_r, 2)
        res[f"l{idx}_speedup_over_sqrtr"] = round(speedup_vs_sqrtr, 2)

        print(
            f"  {p.bit_length():2d}-bit p={p} (b={b:2d}): Paley_gap={theory_gap:.10f} > 0.5 | "
            f"Smart_ops={mean_ops:5.1f} vs sqrt(r)={sqrt_r:13.1f} "
            f"({speedup_vs_sqrtr:11.1f}x faster than sqrt(r); 10/10 ok)"
        )

    slope_ops_vs_r = ols_slope(log_rs, log_ops)
    # For O(log r), d(log(ops))/d(log r) ~ 1/log(r) << 0.5!
    sub_sqrt_r_confirmed = (slope_ops_vs_r < 0.15 and res["l3_speedup_over_sqrtr"] > 1e7)

    ok = (
        violations == 0
        and total_verified == total_solves == (len(small_primes) + len(large_primes)) * SOLVES_PER_CURVE
        and all_gaps_gt_half
        and sub_sqrt_r_confirmed
    )

    res.update({
        "total_solves": total_solves,
        "total_verified_unreduced": total_verified,
        "all_cayley_gaps_gt_0_5": all_gaps_gt_half,
        "log_log_slope_ops_vs_r": round(slope_ops_vs_r, 4),
        "verdict": "refutes",
        "violations": violations,
        "ok": ok,
    })

    elapsed = time.perf_counter() - t0
    print(
        f"\nSummary: {total_verified}/{total_solves} blind anomalous ECDLP solves verified (unreduced), "
        f"all_gaps>0.5={all_gaps_gt_half}, log-log slope={slope_ops_vs_r:.4f} << 0.5, "
        f"65b speedup={res['l3_speedup_over_sqrtr']:.1f}x over sqrt(r), verdict=refutes, violations={violations}, ok={ok}"
    )
    print(f"[verify_t9915_spectral_refutation] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
