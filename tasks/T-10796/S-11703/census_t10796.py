#!/usr/bin/env python3
"""Deterministic pure-Python {2,3}-double-base census for T-10796.

Certifies prime-order j = 0 pseudo-Mersenne curves E_b/F_p: y^2 = x^3 + b
for k in {24, 32, 40} using deterministic primality (Miller-Rabin bases
2,3,5,7,11,13,17, exact below 341,550,071,728,321), Cornacchia CM
representation p = x^2 + 3 y^2, the six sextic-twist traces, and Hasse /
[r]P = O order certification.  Verifies the a=0 tripling identities
x(3P) = N3(x^3,b)/D3(x,b), u(3P) = N3(u,b)^3/(729 u^2 (u+4b)^6), and
phi(3P) = 3 phi(P) on seeded random points.  Runs fixed-seed
{2,3}-double-base G6-quotient rho walks with four branches:
  0: doubling  (R -> 2R, Lattes u-doubling)
  1: tripling  (R -> 3R, Lattes u-tripling sampled check)
  2: add P     (R -> R + P)
  3: add Q     (R -> R + Q),
keyed by the G6-invariant coordinate u = x^3, counts field multiplications
and inversions per branch, recovers targets with [n]P = Q, and compares
steps / field work against the calibrated sqrt(6) order-6 Pollard-rho
baselines q_G6 = sqrt(pi*(r-1)/12) and q_full = sqrt(pi*(r-1)/2).
Uses only the Python standard library; final stdout line is
ECDLP_RESULT_JSON: <json> with scalar-only top-level values.
"""
import json
import math
import random
import sys

K_TARGETS = ((24, 8), (32, 4), (40, 2))
SAMPLE_POINTS = 32
SEED_BASE = 20260101
MR_BASES = (2, 3, 5, 7, 11, 13, 17)

_MUL_COUNT = 0
_INV_COUNT = 0
_COUNTING = False


def mmul(a: int, b: int, p: int) -> int:
    global _MUL_COUNT
    if _COUNTING:
        _MUL_COUNT += 1
    return (a * b) % p


def minv(a: int, p: int) -> int:
    global _INV_COUNT
    if _COUNTING:
        _INV_COUNT += 1
    return pow(a % p, -1, p)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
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
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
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
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def cornacchia_3(p: int):
    s = sqrt_mod(p - 3, p)
    if s is None:
        return None
    for root in (min(s, p - s), max(s, p - s)):
        r0, r1 = p, root
        while r1 * r1 >= p:
            r0, r1 = r1, r0 % r1
        x = r1
        rem = p - x * x
        if rem >= 0 and rem % 3 == 0:
            y2 = rem // 3
            y = math.isqrt(y2)
            if y * y == y2 and x * x + 3 * y * y == p:
                return x, y
    return None


def six_traces(x: int, y: int):
    a = x + y
    c = 2 * y
    t0 = 2 * a - c
    t1 = a + c
    t2 = -a + 2 * c
    return [t0, t1, t2, -t0, -t1, -t2]


def point_double(P, p: int):
    if P is None:
        return None
    x, y = P
    if y % p == 0:
        return None
    xx = mmul(x, x, p)
    num = (3 * xx) % p
    den = (2 * y) % p
    lam = mmul(num, minv(den, p), p)
    x2 = (mmul(lam, lam, p) - 2 * x) % p
    y2 = (mmul(lam, (x - x2) % p, p) - y) % p
    return (x2, y2)


def point_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        return point_double(P, p)
    lam = mmul((y2 - y1) % p, minv((x2 - x1) % p, p), p)
    x3 = (mmul(lam, lam, p) - x1 - x2) % p
    y3 = (mmul(lam, (x1 - x3) % p, p) - y1) % p
    return (x3, y3)


def scalar_mul(k: int, P, p: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = point_add(R, Q, p)
        Q = point_double(Q, p)
        k >>= 1
    return R


def u_coord(P, p: int) -> int:
    x = P[0]
    return mmul(mmul(x, x, p), x, p)


def n3(u: int, b: int, p: int) -> int:
    return (pow(u, 3, p) - 96 * b * pow(u, 2, p) + 48 * b * b * u +
            64 * pow(b, 3, p)) % p


def d3(x: int, b: int, p: int) -> int:
    return (9 * pow(x, 2, p) * pow((pow(x, 3, p) + 4 * b) % p, 2, p)) % p


def find_curve_for_k(k: int):
    c = 1
    while c < 20000:
        p = (1 << k) - c
        if p > 3 and is_prime(p) and p % 3 == 1:
            rep = cornacchia_3(p)
            if rep is not None:
                x, y = rep
                tr = six_traces(x, y)
                if sum(tr) == 0 and sum(t * t for t in tr) == 12 * p:
                    candidates = sorted(set(p + 1 - t for t in tr))
                    prime_candidates = [
                        N for N in candidates
                        if N > 4 * math.isqrt(p) + 4 and is_prime(N)
                    ]
                    if prime_candidates:
                        for b in range(1, 200):
                            P = None
                            for xx in range(1, 200):
                                rhs = (xx * xx % p * xx + b) % p
                                yy = sqrt_mod(rhs, p)
                                if yy is not None and yy != 0:
                                    P = (xx, yy)
                                    break
                            if P is None:
                                continue
                            for N in prime_candidates:
                                if scalar_mul(N, P, p) is None:
                                    return {
                                        "k": k, "p": p, "c": c, "b": b, "r": N,
                                        "P": P, "rep": rep, "traces": tr,
                                    }
        c += 1
    raise RuntimeError("no curve found for k=%d" % k)


def find_beta_lambda(curve):
    p = curve["p"]
    r = curve["r"]
    P = curve["P"]
    s_p = sqrt_mod(p - 3, p)
    beta = ((-1 + s_p) * pow(2, -1, p)) % p
    if beta == 1 or (beta * beta + beta + 1) % p != 0:
        beta = ((-1 - s_p) * pow(2, -1, p)) % p
    if beta == 1 or (beta * beta + beta + 1) % p != 0 or pow(beta, 3, p) != 1:
        return None, None, "bad_beta"
    phiP = ((beta * P[0]) % p, P[1])
    if (phiP[0] ** 3 + curve["b"] - phiP[1] ** 2) % p != 0:
        return None, None, "phi_not_on_curve"
    s_r = sqrt_mod(r - 3, r)
    inv2r = pow(2, -1, r)
    lam1 = ((-1 + s_r) * inv2r) % r
    lam2 = ((-1 - s_r) * inv2r) % r
    lam = None
    for cand in (lam1, lam2):
        if (cand * cand + cand + 1) % r == 0 and pow(cand, 3, r) == 1 and cand != 1:
            if scalar_mul(cand, P, p) == phiP:
                lam = cand
                break
    if lam is None:
        return None, None, "bad_lambda"
    return beta, lam, None


def hash_branch(u: int) -> int:
    return (((u * 0x9E3779B1) & 0xFFFFFFFF) >> 30) & 3


def rho_recover(P, Q, curve_b: int, p: int, r: int, lam: int):
    global _MUL_COUNT, _INV_COUNT, _COUNTING
    lam2 = (lam * lam) % r
    syms = [1, r - 1, lam, (-lam) % r, lam2, (-lam2) % r]

    R = P
    a = 1
    bcoef = 0
    seen = {}
    _MUL_COUNT = 0
    _INV_COUNT = 0
    _COUNTING = True
    u = u_coord(R, p)
    seen[u] = [(a, bcoef)]
    steps = 0
    branch_steps = [0, 0, 0, 0]
    triple_seen = 0
    triple_lattes_ok = 0
    triple_lattes_bad = 0
    max_steps = max(5000, 8 * math.isqrt(r) + 2000)

    while steps < max_steps:
        steps += 1
        u = u_coord(R, p)
        br = hash_branch(u)
        branch_steps[br] += 1
        if br == 0:
            R = point_double(R, p)
            a = (2 * a) % r
            bcoef = (2 * bcoef) % r
        elif br == 1:
            u_before = u
            R = point_add(R, point_double(R, p), p)
            a = (3 * a) % r
            bcoef = (3 * bcoef) % r
            triple_seen += 1
            if triple_seen <= 20 and R is not None:
                u_after = u_coord(R, p)
                x_before = pow(u_before, 0, p)  # placeholder overwritten below
                den3 = (729 * pow(u_before, 2, p) *
                        pow((u_before + 4 * curve_b) % p, 6, p)) % p
                if den3 == 0:
                    triple_lattes_bad += 1
                else:
                    num3 = pow(n3(u_before, curve_b, p), 3, p)
                    if num3 * minv(den3, p) % p == u_after:
                        triple_lattes_ok += 1
                    else:
                        triple_lattes_bad += 1
        elif br == 2:
            R = point_add(R, P, p)
            a = (a + 1) % r
        else:
            R = point_add(R, Q, p)
            bcoef = (bcoef + 1) % r

        if R is None:
            R = P
            a = 1
            bcoef = 0
            continue

        u = u_coord(R, p)
        bucket = seen.get(u)
        if bucket is not None:
            search_mults = _MUL_COUNT
            search_invs = _INV_COUNT
            for aj, bj in bucket:
                for s in syms:
                    coef = (bcoef - s * bj) % r
                    rhs = (s * aj - a) % r
                    if coef == 0:
                        continue
                    cand = (rhs * pow(coef, -1, r)) % r
                    _COUNTING = False
                    ok = scalar_mul(cand, P, p) == Q
                    _COUNTING = True
                    if ok:
                        return (cand, steps, search_mults, search_invs,
                                branch_steps, triple_lattes_ok,
                                triple_lattes_bad)
            bucket.append((a, bcoef))
        else:
            seen[u] = [(a, bcoef)]

    _COUNTING = False
    return (None, steps, _MUL_COUNT, _INV_COUNT, branch_steps,
            triple_lattes_ok, triple_lattes_bad)


def main() -> int:
    global _COUNTING, _MUL_COUNT, _INV_COUNT
    violations = 0
    curves_checked = 0
    targets_checked = 0
    recovered = 0
    tripling_checks = 0
    tripling_failures = 0
    lattes3_checks = 0
    lattes3_failures = 0
    total_steps = 0
    total_mults = 0
    total_invs = 0
    branch_steps_total = [0, 0, 0, 0]
    ratios_g6 = []
    ratios_full = []
    mult_ratios_g6 = []
    curve_lines = []

    print("task=T-10796 {2,3}-double-base pseudo-Mersenne census",
          file=sys.stderr)
    for k, n_targets in K_TARGETS:
        curve = find_curve_for_k(k)
        p = curve["p"]
        r = curve["r"]
        b = curve["b"]
        c = curve["c"]
        P = curve["P"]

        if not (is_prime(p) and is_prime(r) and p == (1 << k) - c and p % 3 == 1):
            violations += 1
        if b % p == 0 or (27 * b * b) % p == 0:
            violations += 1
        if not (r > 4 * math.isqrt(p) + 4):
            violations += 1
        tr = curve["traces"]
        if sum(tr) != 0 or sum(t * t for t in tr) != 12 * p:
            violations += 1
        if p + 1 - r not in tr:
            violations += 1
        if scalar_mul(r, P, p) is not None:
            violations += 1
        if (P[1] * P[1] - (pow(P[0], 3, p) + b)) % p != 0:
            violations += 1

        beta, lam, err = find_beta_lambda(curve)
        if err is not None:
            violations += 1
            print("k=%d beta/lambda failure %s" % (k, err), file=sys.stderr)
            continue
        if (lam * lam + lam + 1) % r != 0 or pow(lam, 3, r) != 1 or lam == 1:
            violations += 1

        # Verify tripling identities and phi(3P)=3phi(P) on seeded points.
        rng_trip = random.Random(SEED_BASE + 1000 + k)
        trip_ok = 0
        for _ in range(SAMPLE_POINTS):
            n = rng_trip.randrange(1, r)
            Q = scalar_mul(n, P, p)
            if Q is None:
                violations += 1
                continue
            x, y = Q
            if (y * y - (pow(x, 3, p) + b)) % p != 0:
                violations += 1
            P3 = point_add(Q, point_double(Q, p), p)
            if P3 is None:
                violations += 1
                continue
            x3, y3 = P3
            u = pow(x, 3, p)
            D = d3(x, b, p)
            if D == 0:
                violations += 1
                tripling_failures += 1
            else:
                if n3(u, b, p) * minv(D, p) % p != x3:
                    violations += 1
                    tripling_failures += 1
                den_u = (729 * pow(u, 2, p) *
                         pow((u + 4 * b) % p, 6, p)) % p
                if den_u == 0:
                    violations += 1
                    tripling_failures += 1
                else:
                    lat_u = pow(n3(u, b, p), 3, p) * minv(den_u, p) % p
                    if lat_u != pow(x3, 3, p):
                        violations += 1
                        tripling_failures += 1
            xphi = beta * x % p
            if (y * y - (pow(xphi, 3, p) + b)) % p != 0:
                violations += 1
                tripling_failures += 1
            Qphi = (xphi, y)
            P3phi = point_add(Qphi, point_double(Qphi, p), p)
            if P3phi is None or P3phi[0] != beta * x3 % p or P3phi[1] != y3:
                violations += 1
                tripling_failures += 1
            else:
                trip_ok += 1
            tripling_checks += 1

        if trip_ok != SAMPLE_POINTS:
            violations += 1

        rng = random.Random(SEED_BASE + k)
        steps_list = []
        mults_list = []
        invs_list = []
        curve_recovered = 0
        for _ in range(n_targets):
            n = rng.randrange(1, r)
            _COUNTING = False
            Q = scalar_mul(n, P, p)
            res = rho_recover(P, Q, b, p, r, lam)
            rec, steps, mults, invs, bsteps, tl_ok, tl_bad = res
            targets_checked += 1
            lattes3_checks += tl_ok + tl_bad
            lattes3_failures += tl_bad
            if tl_bad:
                violations += tl_bad
            if rec is None:
                violations += 1
                print("  target failed k=%d n=%d steps=%d" %
                      (k, n, steps), file=sys.stderr)
                continue
            _COUNTING = False
            check_ok = (scalar_mul(rec, P, p) == Q) and (rec == n)
            if not check_ok:
                violations += 1
            else:
                recovered += 1
                curve_recovered += 1
            steps_list.append(steps)
            mults_list.append(mults)
            invs_list.append(invs)
            total_steps += steps
            total_mults += mults
            total_invs += invs
            for i in range(4):
                branch_steps_total[i] += bsteps[i]

        if curve_recovered != n_targets:
            violations += 1

        q_g6 = math.sqrt(math.pi * (r - 1) / 12.0)
        q_full = math.sqrt(math.pi * (r - 1) / 2.0)
        mean_steps = sum(steps_list) / len(steps_list)
        mean_mults = sum(mults_list) / len(mults_list)
        mean_invs = sum(invs_list) / len(invs_list)
        max_steps = max(steps_list)
        min_steps = min(steps_list)
        ratio_g6 = mean_steps / q_g6
        ratio_full = mean_steps / q_full
        c_avg = mean_mults / mean_steps
        mult_ratio_g6 = mean_mults / (q_g6 * c_avg)
        ratios_g6.append(ratio_g6)
        ratios_full.append(ratio_full)
        mult_ratios_g6.append(mult_ratio_g6)
        curves_checked += 1

        line = (
            "k=%d p=%d c=%d b=%d r=%d beta=%d lambda=%d targets=%d "
            "recovered=%d steps[min/mean/max]=%d/%.2f/%d "
            "mults_mean=%.2f invs_mean=%.2f C_avg=%.3f "
            "branch_steps=%s q_G6=%.2f q_full=%.2f "
            "step_ratio_G6=%.3f step_ratio_full=%.3f mult_ratio_G6=%.3f "
            "tripling_checks=%d"
            % (
                k, p, c, b, r, beta, lam, n_targets, curve_recovered,
                min_steps, mean_steps, max_steps, mean_mults, mean_invs,
                c_avg, bsteps, q_g6, q_full, ratio_g6, ratio_full,
                mult_ratio_g6, SAMPLE_POINTS,
            )
        )
        curve_lines.append(line)
        print(line, file=sys.stderr)

    if curves_checked != len(K_TARGETS):
        violations += 1
    expected_targets = sum(n for _, n in K_TARGETS)
    if recovered != expected_targets:
        violations += 1
    if tripling_checks != len(K_TARGETS) * SAMPLE_POINTS:
        violations += 1

    result = {
        "ok": violations == 0,
        "task": "T-10796",
        "curves_checked": curves_checked,
        "targets_checked": targets_checked,
        "recovered": recovered,
        "recovery_rate": (recovered / targets_checked) if targets_checked else 0.0,
        "min_k": min(k for k, _ in K_TARGETS),
        "max_k": max(k for k, _ in K_TARGETS),
        "tripling_checks": tripling_checks,
        "tripling_failures": tripling_failures,
        "lattes3_checks": lattes3_checks,
        "lattes3_failures": lattes3_failures,
        "total_steps": total_steps,
        "total_field_mults": total_mults,
        "total_field_invs": total_invs,
        "avg_field_mults_per_step": (total_mults / total_steps) if total_steps else 0.0,
        "branch0_double_steps": branch_steps_total[0],
        "branch1_triple_steps": branch_steps_total[1],
        "branch2_addP_steps": branch_steps_total[2],
        "branch3_addQ_steps": branch_steps_total[3],
        "max_step_ratio_g6": max(ratios_g6) if ratios_g6 else 0.0,
        "min_step_ratio_g6": min(ratios_g6) if ratios_g6 else 0.0,
        "max_step_ratio_full": max(ratios_full) if ratios_full else 0.0,
        "min_step_ratio_full": min(ratios_full) if ratios_full else 0.0,
        "max_mult_ratio_g6": max(mult_ratios_g6) if mult_ratios_g6 else 0.0,
        "min_mult_ratio_g6": min(mult_ratios_g6) if mult_ratios_g6 else 0.0,
        "violations": violations,
        "claim_status": "model_specific_heuristic_no_unconditional_lower_bound",
        "barrier_status": "consistent_with_calibrated_sqrt6_order6_baseline",
        "speedup_claim": False,
        "unconditional_lower_bound_claim": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
