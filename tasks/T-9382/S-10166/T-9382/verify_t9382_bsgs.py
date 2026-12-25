#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9382 (BSGS completeness, necessity of M*G >= r,
and sharp integer AM-GM space-time barrier (M+G)^2 >= 4*r).

Tests 5 certified prime-order elliptic curves E/F_p (16..20 bits), sweeps
M in {round(sqrt(r)/2), ceil(sqrt(r)), 2*ceil(sqrt(r))} across 20 deterministic targets
each (300 full BSGS solves), verifies 100% unreduced [n]P == Q recovery, verifies
explicit uncovered exponent n = M*(G-1) < r when giant steps are reduced by 1, and
verifies (M+G)^2 >= 4*r and (2*M+G)^2 >= 8*r with zero violations.
"""

import json
import math
import sys
import time


def is_probable_prime(n: int) -> bool:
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


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
    # Unreduced double-and-add (never k %= r)
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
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


def find_generator(a: int, b: int, p: int):
    for x in range(1, p):
        y = mod_sqrt((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("no point")


def bsgs_order_prime_cert(a: int, b: int, p: int):
    """Find prime order r in Hasse interval using Shanks-Mestre BSGS on P and verify [r]P = O."""
    P = find_generator(a, b, p)
    bound = 2 * math.isqrt(p) + 2
    m = math.isqrt(2 * bound) + 1
    # Baby steps: j*P for j in 0..m-1
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, a, p)
    step = ec_mul(m, P, a, p)
    neg_step = ec_neg(step, p)
    low = p + 1 - bound
    base = ec_mul(low, P, a, p)
    cur = base
    cands = []
    max_i = (2 * bound) // m + 2
    for i in range(max_i + 1):
        # low + i*m - j == order => cur == j*P => (low + i*m - j)*P == O? Wait:
        # cur = (low + i*m)*P. If cur == j*P then (low + i*m - j)*P = O.
        # Better: neg_cur = -(low + i*m)*P == j*P => (low + i*m + j)*P = O.
        nc = ec_neg(cur, p)
        if nc in baby:
            cand = low + i * m + baby[nc]
            if abs(cand - (p + 1)) <= 2 * math.isqrt(p) + 1 and is_probable_prime(cand):
                if ec_mul(cand, P, a, p) is None:
                    cands.append(cand)
        cur = ec_add(cur, step, a, p)
    cands = sorted(set(cands))
    if len(cands) == 1:
        r = cands[0]
        # Verify twist + independent second point Q has [r]Q = O
        for x in range(P[0] + 1, P[0] + 500):
            y = mod_sqrt((x * x * x + a * x + b) % p, p)
            if y is not None and y != 0:
                if ec_mul(r, (x, y), a, p) is None:
                    return r, P
                return None, None
    return None, None


def bsgs_solve(P, Q, a: int, p: int, M: int, G: int):
    """Deterministic BSGS with baby-step table size M and giant-step bound G."""
    table = {}
    cur = None
    for j in range(M):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, P, a, p)
    giant_step = ec_neg(ec_mul(M, P, a, p), p)
    gamma = Q
    for i in range(G):
        if gamma in table:
            return i * M + table[gamma], i
        gamma = ec_add(gamma, giant_step, a, p)
    return None, G


def find_five_certified_curves():
    """Deterministically discover 5 certified prime-order curves across 16..20 bits."""
    primes = [65537, 131071, 262147, 524309, 1048583]
    curves = []
    for p in primes:
        assert is_probable_prime(p)
        a = 1
        found = None
        for b in range(1, 500):
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            r, P = bsgs_order_prime_cert(a, b, p)
            if r is not None and r != p:
                found = (p, a, b, r, P)
                break
        assert found is not None
        curves.append(found)
    return curves


def main():
    t0 = time.perf_counter()
    curves = find_five_certified_curves()
    violations = 0
    total_solves = 0
    uncovered_checks = 0
    amgm_checks = 0
    avg_bound_checks = 0

    regime_ops = {"half_sqrt": [], "sqrt": [], "double_sqrt": []}
    regime_amgm_ratio = {"half_sqrt": [], "sqrt": [], "double_sqrt": []}

    for c_idx, (p, a, b, r, P) in enumerate(curves):
        # Certify curve and generator unreduced
        if not on_curve(P, a, b, p) or ec_mul(r, P, a, p) is not None or not is_probable_prime(r):
            violations += 1

        s = math.isqrt(r)
        if s * s < r:
            s += 1  # ceil(sqrt(r))

        configs = [
            ("half_sqrt", max(1, s // 2)),
            ("sqrt", s),
            ("double_sqrt", 2 * s),
        ]

        # 20 deterministic targets spread evenly across [0, r-1], including edge exponents
        targets = [0, 1, r - 1]
        for k_idx in range(1, 18):
            targets.append(((k_idx * 2654435761 + c_idx * 97 + 13) % (r - 2)) + 1)

        for label, M in configs:
            G = (r + M - 1) // M
            # Check M*G >= r, minimality M*(G-1) < r, (M+G)^2 >= 4*r, (2*M+G)^2 >= 8*r
            if not (M * G >= r and M * (G - 1) < r):
                violations += 1
            if (M + G) ** 2 < 4 * r:
                violations += 1
            amgm_checks += 1
            if (2 * M + G) ** 2 < 8 * r:
                violations += 1
            avg_bound_checks += 1
            regime_amgm_ratio[label].append(((M + G) ** 2) / (4.0 * r))

            # Explicit uncovered-exponent necessity check: reduce G by 1 => n_uncov = M*(G-1) < r
            G_short = G - 1
            n_uncov = M * G_short
            if not (n_uncov < r):
                violations += 1
            Q_uncov = ec_mul(n_uncov, P, a, p)
            rec_short, _ = bsgs_solve(P, Q_uncov, a, p, M, G_short)
            if rec_short is not None:
                violations += 1
            uncovered_checks += 1

            # Complete BSGS solves on all 20 targets
            giants_sum = 0
            for n_true in targets:
                Q = ec_mul(n_true, P, a, p)
                n_rec, i_steps = bsgs_solve(P, Q, a, p, M, G)
                if n_rec != n_true:
                    violations += 1
                # Unreduced verification [n_rec]P == Q
                if ec_mul(n_rec, P, a, p) != Q:
                    violations += 1
                giants_sum += i_steps
                total_solves += 1

            mean_total_ops = M + giants_sum / len(targets)
            regime_ops[label].append(mean_total_ops / math.sqrt(r))

    # Also verify exact algebraic counterexample to unshifted (2M+G-1)^2 >= 8r at M=1..20, G=2M, r=2M^2
    shifted_obstruction_verified = True
    for M_test in range(1, 21):
        G_test = 2 * M_test
        r_test = 2 * M_test * M_test
        if not ((2 * M_test + G_test - 1) ** 2 < 8 * r_test and (2 * M_test + G_test) ** 2 == 8 * r_test):
            shifted_obstruction_verified = False
            violations += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9382_bsgs.py completed in {elapsed:.3f}s\n")

    out = {
        "task": "T-9382",
        "curves_certified": len(curves),
        "curve_orders": [c[3] for c in curves],
        "total_bsgs_solves_verified": total_solves,
        "uncovered_exponent_checks": uncovered_checks,
        "amgm_bound_checks": amgm_checks,
        "avg_bound_checks": avg_bound_checks,
        "mean_ops_over_sqrt_r_half_sqrt": round(sum(regime_ops["half_sqrt"]) / len(curves), 4),
        "mean_ops_over_sqrt_r_sqrt": round(sum(regime_ops["sqrt"]) / len(curves), 4),
        "mean_ops_over_sqrt_r_double_sqrt": round(sum(regime_ops["double_sqrt"]) / len(curves), 4),
        "mean_amgm_ratio_half_sqrt": round(sum(regime_amgm_ratio["half_sqrt"]) / len(curves), 4),
        "mean_amgm_ratio_sqrt": round(sum(regime_amgm_ratio["sqrt"]) / len(curves), 4),
        "mean_amgm_ratio_double_sqrt": round(sum(regime_amgm_ratio["double_sqrt"]) / len(curves), 4),
        "shifted_obstruction_verified": shifted_obstruction_verified,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
