#!/usr/bin/env python3
"""Deterministic pure-stdlib benchmark for T-11285 (Pohlig-Hellman).

Curves over F_p for p in {100003, 1000003} with a=1:
  * smooth-order curves: N factors into small primes (<=1000);
  * prime-order / small-cofactor curves: N = h*r with h in {1,2,4}
    and r prime > 4*sqrt(p) + 1.

For every curve the script certifies:
  * p and every declared factor prime;
  * exact order N = product of declared prime-power factors via Legendre
    point count #E(F_p) = p+1+sum_x chi(x^3+x+b);
  * base point P lies on E, [N]P=O, and [N/q]P != O for every prime q|N,
    so P has exact order N (full-order generator).
Then for deterministic SHA-256 scalars n in [1,N-1] (fixed seeds),
Q=[n]P, it runs exact Pohlig-Hellman (BSGS per prime-power factor + CRT),
counts raw elliptic-curve group operations for solver projection and BSGS
steps, verifies n_rec=n and [n_rec]P=Q, and tabulates operations against
sqrt(largest prime factor r) and sqrt(N).  Smooth curves should be far
below sqrt(N); prime/small-cofactor curves follow O(sqrt(r)) scaling.

Final stdout line: flat timing-free scalar ECDLP_RESULT_JSON with ok:true.
No ECDLP security, hardness, or asymptotic claim beyond the finite benchmark.
"""
import hashlib
import json
import math

TRIALS = 5

# (curve_id, p, a, b, N, factors [(q,e)], P, kind)
CURVES = [
    ("p100003_b1", 100003, 1, 1, 100181,
     [(17, 1), (71, 1), (83, 1)], (0, 1), "smooth"),
    ("p100003_b5_h1", 100003, 1, 5, 99707,
     [(99707, 1)], (2, 13675), "h1"),
    ("p100003_b37_h2", 100003, 1, 37, 100186,
     [(2, 1), (50093, 1)], (10, 36556), "h2"),
    ("p100003_b79_h4", 100003, 1, 79, 99676,
     [(2, 2), (24919, 1)], (0, 22517), "h4"),
    ("p1000003_b10", 1000003, 1, 10, 998944,
     [(2, 5), (19, 1), (31, 1), (53, 1)], (3, 211573), "smooth"),
    ("p1000003_b42_h1", 1000003, 1, 42, 1001713,
     [(1001713, 1)], (2, 463086), "h1"),
    ("p1000003_b51_h2", 1000003, 1, 51, 998566,
     [(2, 1), (499283, 1)], (1, 304436), "h2"),
    ("p1000003_b62_h4", 1000003, 1, 62, 999244,
     [(2, 2), (249811, 1)], (1, 8), "h4"),
]


def is_prime(n):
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


def inv(a, p):
    return pow(a % p, p - 2, p)


def ec_add_counted(P, Q, a, p):
    if P is None:
        return Q, 0
    if Q is None:
        return P, 0
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None, 1
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3), 1


def ec_mul_counted(k, P, a, p):
    R = None
    A = P
    ops = 0
    while k > 0:
        if k & 1:
            R, c = ec_add_counted(R, A, a, p)
            ops += c
        k >>= 1
        if k:
            A, c = ec_add_counted(A, A, a, p)
            ops += c
    return R, ops


def ec_mul(k, P, a, p):
    return ec_mul_counted(k, P, a, p)[0]


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def bsgs(P, Q, order, a, p):
    """BSGS in subgroup of order `order`; returns (x, ops, baby_count)."""
    m = math.isqrt(order)
    if m * m < order:
        m += 1
    table = {}
    cur = None
    ops = 0
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur, c = ec_add_counted(cur, P, a, p)
        ops += c
    step = ec_neg(cur, p)  # cur = [m]P; negation is free
    cur = Q
    for i in range(m + 1):
        j = table.get(cur)
        if j is not None:
            x = i * m + j
            if x < order:
                return x, ops, m
        cur, c = ec_add_counted(cur, step, a, p)
        ops += c
    raise RuntimeError("BSGS failed")


def crt_pair(residues, moduli):
    n = 0
    mod = 1
    for r, m in zip(residues, moduli):
        t = ((r - n) % m) * pow(mod % m, -1, m) % m
        n += mod * t
        mod *= m
    return n % mod


def solve_ph(P, Q, N, factors, a, p):
    residues = []
    moduli = []
    total_ops = 0
    for q, e in factors:
        qe = q ** e
        proj = N // qe
        Pj, o1 = ec_mul_counted(proj, P, a, p)
        Qj, o2 = ec_mul_counted(proj, Q, a, p)
        xj, obsgs, _ = bsgs(Pj, Qj, qe, a, p)
        residues.append(xj)
        moduli.append(qe)
        total_ops += o1 + o2 + obsgs
    return crt_pair(residues, moduli), total_ops


def point_setup(p):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    base = [((x * x % p) * x + x) % p for x in range(p)]
    return chi, base


def exact_order_legendre(p, b, chi, base):
    s = 0
    for x in range(p):
        s += chi[(base[x] + b) % p]
    return p + 1 + s


def main():
    out = {
        "task": "T-11285",
        "deterministic": True,
        "trials_per_curve": TRIALS,
        "curves_tested": len(CURVES),
        "curves_certified": 0,
        "all_curves_certified": True,
        "total_trials": 0,
        "total_recoveries": 0,
        "all_recoveries_exact": False,
        "smooth_curves_tested": 0,
        "cofactor_curves_tested": 0,
        "point_count_checks": 0,
        "point_count_violations": 0,
        "generator_order_checks": 0,
        "generator_order_violations": 0,
        "verification_checks": 0,
        "verification_violations": 0,
        "prime_factor_checks": 0,
        "prime_factor_violations": 0,
        "smooth_cheaper_than_sqrtN": True,
        "max_cofactor_ops_over_sqrt_r": 0.0,
        "total_solver_group_ops": 0,
        "violations": 0,
    }
    setup_cache = {}
    for (cid, p, a, b, N, factors, P, kind) in CURVES:
        pref = cid
        if p not in setup_cache:
            setup_cache[p] = point_setup(p)
        chi, base = setup_cache[p]
        # Certify prime modulus and prime factorization.
        p_ok = is_prime(p)
        fac_ok = True
        prod = 1
        out["prime_factor_checks"] += len(factors) + 1
        if not p_ok:
            out["prime_factor_violations"] += 1
        for q, e in factors:
            prod *= q ** e
            if not is_prime(q):
                fac_ok = False
                out["prime_factor_violations"] += 1
        if prod != N or not fac_ok:
            out["violations"] += 1
        # Exact Legendre point count certifies curve order N.
        exact_N = exact_order_legendre(p, b, chi, base)
        out["point_count_checks"] += 1
        count_ok = (exact_N == N)
        if not count_ok:
            out["point_count_violations"] += 1
            out["violations"] += 1
        # Certify P on curve, [N]P=O, and exact order N via prime factors.
        on_curve = (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        NP = ec_mul(N, P, a, p)
        out["generator_order_checks"] += 1
        gen_ok = bool(on_curve and NP is None)
        for q, e in factors:
            if ec_mul(N // q, P, a, p) is None:
                gen_ok = False
        if not gen_ok:
            out["generator_order_violations"] += 1
            out["violations"] += 1
        # Identify largest prime factor r and curve class.
        largest_q = max(q for q, e in factors)
        is_smooth = all(q <= 1000 for q, e in factors)
        if is_smooth:
            out["smooth_curves_tested"] += 1
        else:
            out["cofactor_curves_tested"] += 1
        # Verify cofactor form h*r for non-smooth curves.
        cofactor_ok = True
        if not is_smooth:
            r = largest_q
            if N % r != 0:
                cofactor_ok = False
            else:
                h = N // r
                if h not in (1, 2, 4) or not is_prime(r):
                    cofactor_ok = False
        if not cofactor_ok:
            out["violations"] += 1
            # Still mark curve uncertified below.
        # Run deterministic trials.
        ops_list = []
        recoveries = 0
        for t in range(TRIALS):
            tag = f"T-11285|{cid}|p={p}|N={N}|trial={t}".encode()
            hval = int.from_bytes(hashlib.sha256(tag).digest(), "big")
            n = 1 + (hval % (N - 1))
            Q = ec_mul(n, P, a, p)
            n_rec, ops = solve_ph(P, Q, N, factors, a, p)
            recP = ec_mul(n_rec, P, a, p)
            out["verification_checks"] += 1
            if n_rec == n and recP == Q:
                recoveries += 1
                out["total_recoveries"] += 1
            else:
                out["verification_violations"] += 1
                out["violations"] += 1
            ops_list.append(ops)
            out["total_solver_group_ops"] += ops
            out["total_trials"] += 1
        mean_ops = sum(ops_list) / len(ops_list)
        sqrt_lpf = math.sqrt(largest_q)
        sqrt_N = math.sqrt(N)
        ratio_lpf = mean_ops / sqrt_lpf
        ratio_N = mean_ops / sqrt_N
        if is_smooth and mean_ops >= sqrt_N:
            out["smooth_cheaper_than_sqrtN"] = False
            out["violations"] += 1
        if not is_smooth:
            if ratio_lpf > out["max_cofactor_ops_over_sqrt_r"]:
                out["max_cofactor_ops_over_sqrt_r"] = round(ratio_lpf, 6)
            if ratio_lpf > 4.0:
                out["violations"] += 1
        certified = bool(p_ok and fac_ok and prod == N and count_ok and
                         gen_ok and cofactor_ok and recoveries == TRIALS)
        if certified:
            out["curves_certified"] += 1
        else:
            out["all_curves_certified"] = False
        out[f"{pref}_certified"] = certified
        out[f"{pref}_kind"] = kind
        out[f"{pref}_smooth"] = bool(is_smooth)
        out[f"{pref}_curve_order_N"] = N
        out[f"{pref}_largest_prime_factor"] = largest_q
        out[f"{pref}_trials"] = TRIALS
        out[f"{pref}_recoveries"] = recoveries
        out[f"{pref}_mean_group_ops"] = round(mean_ops, 4)
        out[f"{pref}_sqrt_lpf"] = round(sqrt_lpf, 4)
        out[f"{pref}_ops_over_sqrt_lpf"] = round(ratio_lpf, 6)
        out[f"{pref}_sqrt_N"] = round(sqrt_N, 4)
        out[f"{pref}_ops_over_sqrt_N"] = round(ratio_N, 6)
    out["all_recoveries_exact"] = bool(
        out["total_recoveries"] == out["total_trials"] and
        out["total_trials"] == len(CURVES) * TRIALS)
    out["ok"] = bool(
        out["violations"] == 0
        and out["all_curves_certified"]
        and out["curves_certified"] == len(CURVES)
        and out["all_recoveries_exact"]
        and out["point_count_violations"] == 0
        and out["generator_order_violations"] == 0
        and out["verification_violations"] == 0
        and out["prime_factor_violations"] == 0
        and out["smooth_cheaper_than_sqrtN"]
        and out["smooth_curves_tested"] == 2
        and out["cofactor_curves_tested"] == 6)
    print("T-11285 Pohlig-Hellman smooth vs prime/small-cofactor benchmark")
    for (cid, p, a, b, N, factors, P, kind) in CURVES:
        pref = cid
        print(f"{cid}: N={N} lpf={out[pref+'_largest_prime_factor']} "
              f"ops={out[pref+'_mean_group_ops']:.2f} "
              f"ops/sqrt(lpf)={out[pref+'_ops_over_sqrt_lpf']:.4f} "
              f"ops/sqrt(N)={out[pref+'_ops_over_sqrt_N']:.4f} "
              f"rec={out[pref+'_recoveries']}/{TRIALS}")
    print(f"curves={out['curves_certified']}/{len(CURVES)} "
          f"trials={out['total_recoveries']}/{out['total_trials']} "
          f"max_cofactor_ratio={out['max_cofactor_ops_over_sqrt_r']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
