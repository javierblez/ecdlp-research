#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8922:
Pohlig-Hellman prime-power q^e lifting vs. naive BSGS on 4 explicit prime-field
elliptic curves E/F_p : y^2 = x^3 + 1 with cyclic subgroups of order q^e >= 4096
for q in {2, 3, 5, 7}.

Uses strictly unreduced binary double-and-add scalar multiplication (never k %= ord)
to certify exact subgroup generator order ([q^e]P = O and [q^(e-1)]P != O) and
100% exact Q = [k]P recovery across 200 seeded ECDLP instances (50 per curve).
Wall-clock timings are printed ONLY to stderr; stdout emits flat, deterministic,
timing-free ECDLP_RESULT_JSON.
"""
import json
import math
import random
import sys
import time

# 4 explicit supersingular curves E/F_p : y^2 = x^3 + 1 with p = c*q^e - 1, p = 2 (mod 3)
# Hence #E(F_p) = p + 1 = c*q^e and E(F_p) is strictly cyclic!
CURVES = [
    (245759, 2, 14, 15),  # 2^14 = 16384, p+1 = 15 * 16384 = 245760
    (314927, 3, 9, 16),   # 3^9  = 19683, p+1 = 16 * 19683 = 314928
    (281249, 5, 6, 18),   # 5^6  = 15625, p+1 = 18 * 15625 = 281250
    (201683, 7, 5, 12),   # 7^5  = 16807, p+1 = 12 * 16807 = 201684
]
TRIALS_PER_CURVE = 50
SEED = 8922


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


def sqrt_mod(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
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
    return r


def ec_on_curve(pt, p: int) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x % p * x + 1)) % p == 0


def ec_neg(pt, p: int):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def ec_add(pt1, pt2, p: int):
    if pt1 is None:
        return pt2
    if pt2 is None:
        return pt1
    x1, y1 = pt1
    x2, y2 = pt2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, p: int):
    """Unreduced binary double-and-add scalar multiplication (never k %= ord)."""
    if k < 0:
        pt = ec_neg(pt, p)
        k = -k
    if pt is None or k == 0:
        return None
    res = None
    cur = pt
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        n >>= 1
    return res


def legendre_point_count(p: int) -> int:
    """Exact #E(F_p) for E : y^2 = x^3 + 1 via Legendre symbol scan."""
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x % p * x + 1) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def find_generator_qe(p: int, q: int, e: int, cofactor: int):
    """Find deterministic point P of exact order q^e on y^2 = x^3 + 1 over F_p."""
    qe = q ** e
    qe_m1 = q ** (e - 1)
    for x in range(1, p):
        rhs = (x * x % p * x + 1) % p
        y = sqrt_mod(rhs, p)
        if y is None or y == 0:
            continue
        base = (x, min(y, p - y))
        cand = ec_mul_unreduced(cofactor, base, p)
        if cand is not None and ec_mul_unreduced(qe_m1, cand, p) is not None:
            if ec_mul_unreduced(qe, cand, p) is None:
                return cand
    return None


def bsgs_solve(P, Q, order: int, p: int):
    """Standard BSGS on <P> of given order; returns (k, bsgs_evals).
    Counts every baby-step table entry evaluation (m) + giant-step evaluations
    (up to m, including step i=0 check as 1 evaluation when i>0 adds giant step).
    Specifically counts: m baby-step table entries + (i + 1) giant-step checks
    so worst-case <= 2*m and mean ~= 1.5*m.
    """
    m = math.isqrt(order)
    if m * m < order:
        m += 1
    table = {}
    cur = None
    baby_evals = 0
    for j in range(m):
        if cur not in table:
            table[cur] = j
        baby_evals += 1
        if j + 1 < m:
            cur = ec_add(cur, P, p)
    neg_mP = ec_neg(ec_add(cur, P, p), p)  # -[m]P
    gamma = Q
    giant_evals = 0
    for i in range(m):
        giant_evals += 1
        if gamma in table:
            k = i * m + table[gamma]
            return k, baby_evals + giant_evals
        gamma = ec_add(gamma, neg_mP, p)
    return None, baby_evals + giant_evals


def pohlig_hellman_prime_power(P, Q, q: int, e: int, p: int):
    """Pohlig-Hellman q-adic digit lifting for order q^e.
    Returns (k, per_digit_bsgs_evals, shared_table_bsgs_evals).
    Each digit j solves Q_j = [d_j]P_0 in the order-q subgroup via BSGS with
    m_q = ceil(sqrt(q)), so per_digit_bsgs_evals <= e * (2 * m_q) strictly.
    """
    m_q = math.isqrt(q)
    if m_q * m_q < q:
        m_q += 1
    # Precompute powers P_j = [q^j]P for j = 0..e-1
    p_pows = [P]
    for _ in range(1, e):
        p_pows.append(ec_mul_unreduced(q, p_pows[-1], p))
    P0 = p_pows[e - 1]  # exact order q

    k_acc = 0
    q_pow = 1
    rem = Q
    total_per_digit_bsgs = 0
    total_shared_bsgs = m_q  # 1 shared baby-step table of size m_q

    for j in range(e):
        # Project remaining target into order-q subgroup: Q_j = [q^(e-1-j)]rem
        Qj = rem
        for _ in range(e - 1 - j):
            Qj = ec_mul_unreduced(q, Qj, p)
        dj, evals_j = bsgs_solve(P0, Qj, q, p)
        if dj is None:
            return None, total_per_digit_bsgs, total_shared_bsgs
        total_per_digit_bsgs += evals_j
        total_shared_bsgs += (evals_j - m_q)  # only giant-step evaluations per digit
        if dj != 0:
            k_acc += dj * q_pow
            rem = ec_add(rem, ec_neg(ec_mul_unreduced(dj, p_pows[j], p), p), p)
        q_pow *= q
    return k_acc, total_per_digit_bsgs, total_shared_bsgs


def main():
    t_all0 = time.perf_counter()
    violations = 0
    rng = random.Random(SEED)

    out = {
        "task": "T-8922",
        "seed": SEED,
        "curves_total": len(CURVES),
        "trials_per_curve": TRIALS_PER_CURVE,
        "total_instances": len(CURVES) * TRIALS_PER_CURVE,
        "ph_verified_total": 0,
        "bsgs_verified_total": 0,
        "all_curves_certified_ok": True,
        "all_ph_within_bound_ok": True,
        "all_speedup_ge_4x_ok": True,
        "no_general_sub_sqrt_claim": True,
    }

    print(
        "| Curve | p | q | e | q^e | Bound e*2*ceil(sqrt(q)) | "
        "PH Mean (Max) BSGS | PH Shared BSGS | Naive BSGS Mean | "
        "Speedup (Per-Digit / Shared) | Verified | Wall (PH / BSGS s) |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---|",
        file=sys.stderr,
    )

    min_speedup_per_digit = float("inf")
    min_speedup_shared = float("inf")

    for idx, (p, q, e, cofactor) in enumerate(CURVES):
        qe = q ** e
        qe_m1 = q ** (e - 1)
        m_q = math.isqrt(q)
        if m_q * m_q < q:
            m_q += 1
        ph_bound = e * (2 * m_q)

        # Certify curve, full order p+1, and exact cyclic subgroup generator P of order q^e
        p_ok = is_prime(p) and (p % 3 == 2) and (p + 1 == cofactor * qe)
        q_ok = is_prime(q) and (qe >= 4096)
        full_order = legendre_point_count(p)
        order_ok = (full_order == p + 1)
        P = find_generator_qe(p, q, e, cofactor)
        gen_ok = (
            P is not None
            and ec_on_curve(P, p)
            and ec_mul_unreduced(qe, P, p) is None
            and ec_mul_unreduced(qe_m1, P, p) is not None
            and ec_mul_unreduced(qe - 1, P, p) == ec_neg(P, p)
        )
        curve_ok = p_ok and q_ok and order_ok and gen_ok
        if not curve_ok:
            out["all_curves_certified_ok"] = False
            violations += 1
            continue

        # Generate 50 seeded random ECDLP instances k in [1, q^e - 1]
        instances = []
        for _ in range(TRIALS_PER_CURVE):
            k_true = rng.randrange(1, qe)
            Q = ec_mul_unreduced(k_true, P, p)
            instances.append((k_true, Q))

        # Run Pohlig-Hellman prime-power lifting
        ph_ops_list = []
        ph_shared_list = []
        ph_ver = 0
        t_ph0 = time.perf_counter()
        for k_true, Q in instances:
            k_ph, ops_ph, ops_sh = pohlig_hellman_prime_power(P, Q, q, e, p)
            ph_ops_list.append(ops_ph)
            ph_shared_list.append(ops_sh)
            if k_ph == k_true and ec_mul_unreduced(k_ph, P, p) == Q:
                ph_ver += 1
            else:
                violations += 1
        t_ph = time.perf_counter() - t_ph0

        # Run naive BSGS on the exact same 50 instances
        bsgs_ops_list = []
        bsgs_ver = 0
        t_bs0 = time.perf_counter()
        for k_true, Q in instances:
            k_bs, ops_bs = bsgs_solve(P, Q, qe, p)
            bsgs_ops_list.append(ops_bs)
            if k_bs == k_true and ec_mul_unreduced(k_bs, P, p) == Q:
                bsgs_ver += 1
            else:
                violations += 1
        t_bs = time.perf_counter() - t_bs0

        ph_mean = sum(ph_ops_list) / TRIALS_PER_CURVE
        ph_max = max(ph_ops_list)
        ph_shared_mean = sum(ph_shared_list) / TRIALS_PER_CURVE
        bsgs_mean = sum(bsgs_ops_list) / TRIALS_PER_CURVE
        speedup_per_digit = bsgs_mean / ph_mean
        speedup_shared = bsgs_mean / ph_shared_mean
        within_bound = (ph_max <= ph_bound)
        ge_4x = (speedup_per_digit >= 4.0)

        min_speedup_per_digit = min(min_speedup_per_digit, speedup_per_digit)
        min_speedup_shared = min(min_speedup_shared, speedup_shared)

        if not within_bound:
            out["all_ph_within_bound_ok"] = False
            violations += 1
        if not ge_4x:
            out["all_speedup_ge_4x_ok"] = False
            violations += 1

        out["ph_verified_total"] += ph_ver
        out["bsgs_verified_total"] += bsgs_ver

        out.update({
            f"c{idx}_p": p,
            f"c{idx}_q": q,
            f"c{idx}_e": e,
            f"c{idx}_qe": qe,
            f"c{idx}_gen_x": P[0],
            f"c{idx}_gen_y": P[1],
            f"c{idx}_cert_ok": curve_ok,
            f"c{idx}_ph_bound": ph_bound,
            f"c{idx}_ph_mean_bsgs": round(ph_mean, 4),
            f"c{idx}_ph_max_bsgs": ph_max,
            f"c{idx}_ph_shared_mean_bsgs": round(ph_shared_mean, 4),
            f"c{idx}_naive_bsgs_mean": round(bsgs_mean, 4),
            f"c{idx}_naive_over_sqrt_qe": round(bsgs_mean / math.sqrt(qe), 4),
            f"c{idx}_speedup_per_digit": round(speedup_per_digit, 4),
            f"c{idx}_speedup_shared": round(speedup_shared, 4),
            f"c{idx}_within_bound_ok": within_bound,
            f"c{idx}_ge_4x_ok": ge_4x,
            f"c{idx}_ph_verified": ph_ver,
            f"c{idx}_bsgs_verified": bsgs_ver,
        })

        print(
            f"| {idx} | {p} | {q} | {e} | {qe} | {ph_bound} | "
            f"{ph_mean:.2f} ({ph_max}) | {ph_shared_mean:.2f} | {bsgs_mean:.2f} | "
            f"{speedup_per_digit:.2f}x / {speedup_shared:.2f}x | "
            f"{ph_ver}/{bsgs_ver} of {TRIALS_PER_CURVE} | {t_ph:.4f} / {t_bs:.4f} |",
            file=sys.stderr,
        )

    all_200_ok = (
        out["ph_verified_total"] == out["total_instances"]
        and out["bsgs_verified_total"] == out["total_instances"]
    )
    supported = (
        violations == 0
        and out["all_curves_certified_ok"]
        and out["all_ph_within_bound_ok"]
        and out["all_speedup_ge_4x_ok"]
        and all_200_ok
    )
    out.update({
        "all_200_verified_ok": all_200_ok,
        "min_speedup_per_digit": round(min_speedup_per_digit, 4),
        "min_speedup_shared": round(min_speedup_shared, 4),
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })

    elapsed = time.perf_counter() - t_all0
    print(
        f"Completed T-8922 in {elapsed:.3f}s; verified PH={out['ph_verified_total']}/200, "
        f"BSGS={out['bsgs_verified_total']}/200, min_speedup={min_speedup_per_digit:.2f}x "
        f"(shared {min_speedup_shared:.2f}x), verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
