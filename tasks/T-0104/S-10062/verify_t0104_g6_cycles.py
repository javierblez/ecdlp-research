#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-0104 (G_6 fruitless-cycle algebra,
CM-specific 3/6-cycle census, and doubling-step escape on prime-order j=0 CM
curves y^2 = x^3 + b over pseudo-Mersenne primes p = 2^k - c == 1 (mod 3)).
"""

import json
import math
import random
import sys
import time

SEED = 1046
BIT_SIZES = (14, 16, 18, 20, 22)
TARGETS_BY_K = {14: 40, 16: 40, 18: 40, 20: 40, 22: 20}
BRANCHES = 16


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_dbl(P, p: int):
    if P is None:
        return None
    x1, y1 = P
    if y1 == 0:
        return None
    lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    x3 = (lam * lam - 2 * x1) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k: int, P, p: int):
    """Unreduced binary double-and-add scalar multiplication (NO k %= r)."""
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_dbl(Q, p)
        k >>= 1
    return R


def ec_phi(P, beta: int, p: int):
    if P is None:
        return None
    return ((beta * P[0]) % p, P[1])


def sqrt_mod_p(a: int, p: int):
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


def find_cube_root_unity(p: int) -> int:
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    raise RuntimeError(f"No primitive cube root mod {p}")


def cornacchia_4p(p: int):
    """Solve 4*p = L^2 + 27*M^2 (i.e. 4*p = a^2 + 3*b^2 with 3|b or L^2+3*V^2) for p == 1 (mod 3)."""
    # Find r0 with r0^2 == -3 (mod p), then adjust parity so r0^2 == -3 (mod 4p)
    r0 = sqrt_mod_p(p - 3, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    v = math.isqrt(rem // 3)
    assert b * b + 3 * v * v == 4 * p
    # Six possible traces for j=0 curves over F_p:
    # t in {+-b, +-(b + 3v)/2, +-(b - 3v)/2}
    traces = set()
    traces.add(b)
    traces.add(-b)
    if (b + 3 * v) % 2 == 0:
        traces.add((b + 3 * v) // 2)
        traces.add(-(b + 3 * v) // 2)
    if (b - 3 * v) % 2 == 0:
        traces.add((b - 3 * v) // 2)
        traces.add(-(b - 3 * v) // 2)
    return sorted(traces)


def exact_order_legendre(p: int, b: int) -> int:
    total = 1 + p
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            continue
        leg = pow(rhs, exp, p)
        if leg == 1:
            total += 1
        else:
            total -= 1
    return total


def find_curve_point(p: int, b: int, x_start: int = 1):
    x = x_start
    while True:
        rhs = (x * x * x + b) % p
        y = sqrt_mod_p(rhs, p)
        if y is not None and y != 0:
            return (x, y)
        x += 1


def generate_pm_j0_curve(k: int):
    """Find smallest sparse c >= 1 with p = 2^k - c prime, p == 1 (mod 3),
    and smallest b >= 1 such that E/F_p : y^2 = x^3 + b has prime order r (h=1)."""
    base = 1 << k
    for c in range(1, 2000):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        traces = cornacchia_4p(p)
        candidate_orders = [p + 1 - t for t in traces if is_prime(p + 1 - t)]
        if not candidate_orders:
            continue
        for b in range(1, 200):
            # Sample 3 deterministic points and find unique candidate order annihilating all 3
            pts = []
            x0 = 1
            for _ in range(3):
                pt = find_curve_point(p, b, x0)
                pts.append(pt)
                x0 = pt[0] + 1
            matched = []
            for r in candidate_orders:
                if all(ec_mul(r, pt, p) is None for pt in pts):
                    matched.append(r)
            if len(matched) == 1:
                r = matched[0]
                # Hasse uniqueness check: r > 4 * sqrt(p)
                assert r * r > 16 * p
                if k <= 16:
                    assert exact_order_legendre(p, b) == r
                beta = find_cube_root_unity(p)
                P = pts[0]
                # Find lambda satisfying lambda^2 + lambda + 1 == 0 (mod r) and phi(P) == [lam]P
                lam = find_cube_root_unity(r)
                phiP = ec_phi(P, beta, p)
                if ec_mul(lam, P, p) != phiP:
                    lam = (r - 1 - lam) % r
                assert ec_mul(lam, P, p) == phiP
                assert (lam * lam + lam + 1) % r == 0
                return {
                    "k": k,
                    "c": c,
                    "p": p,
                    "b": b,
                    "r": r,
                    "beta": beta,
                    "lam": lam,
                    "P": P,
                }
    raise RuntimeError(f"Failed to generate PM j=0 curve for k={k}")


def g6_canonical(R, beta: int, beta2: int, lam: int, lam2: int, p: int, r: int):
    """Return (canonical_point, mu_scalar) such that canonical_point = [mu_scalar]R
    with mu_scalar in {1, -1, lam, -lam, lam^2, -lam^2} mod r."""
    if R is None:
        return None, 1
    x, y = R
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    if x <= x1 and x <= x2:
        cx, cmu = x, 1
    elif x1 <= x and x1 <= x2:
        cx, cmu = x1, lam
    else:
        cx, cmu = x2, lam2
    ny = (-y) % p
    if y <= ny:
        return (cx, y), cmu
    else:
        return (cx, ny), (-cmu) % r


def apply_unit_ec(R, unit_idx: int, beta: int, beta2: int, p: int):
    """unit_idx in 0..5 corresponds to (1, -1, lam, -lam, lam^2, -lam^2)."""
    if R is None:
        return None
    x, y = R
    if unit_idx == 0:
        return (x, y)
    if unit_idx == 1:
        return (x, (-y) % p)
    if unit_idx == 2:
        return ((beta * x) % p, y)
    if unit_idx == 3:
        return ((beta * x) % p, (-y) % p)
    if unit_idx == 4:
        return ((beta2 * x) % p, y)
    return ((beta2 * x) % p, (-y) % p)


def verify_universal_cycles(curve, rng: random.Random):
    p = curve["p"]
    r = curve["r"]
    beta = curve["beta"]
    beta2 = (beta * beta) % p
    lam = curve["lam"]
    lam2 = (lam * lam) % r
    P = curve["P"]

    # Non-identity units: (unit_idx, scalar_mu, expected_period)
    unit_specs = [
        (1, (-1) % r, 2),
        (2, lam, 3),
        (4, lam2, 3),
        (3, (-lam) % r, 6),
        (5, (-lam2) % r, 6),
    ]
    cycle_checks = 0
    cycle_passed = 0
    dbl_checks = 0
    dbl_passed = 0

    for _ in range(20):
        a0 = rng.randrange(1, r)
        b0 = rng.randrange(1, r)
        al = rng.randrange(1, r)
        be = rng.randrange(1, r)
        n_test = rng.randrange(1, r)
        Q_test = ec_mul(n_test, P, p)
        R0 = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q_test, p), p)
        M = ec_add(ec_mul(al, P, p), ec_mul(be, Q_test, p), p)

        for uidx, mu, period in unit_specs:
            cycle_checks += 1
            R = R0
            a, b = a0, b0
            for _step in range(period):
                R = apply_unit_ec(ec_add(R, M, p), uidx, beta, beta2, p)
                a = (mu * (a + al)) % r
                b = (mu * (b + be)) % r
            # Exact return of BOTH point and (a, b), guaranteeing 0-info extraction
            if R == R0 and a == a0 and b == b0:
                cycle_passed += 1

        # Doubling escape: 0 returns at d in {2, 3, 6} for all 6 units on nonzero R0
        if R0 is not None:
            for uidx, mu in (
                (0, 1),
                (1, (-1) % r),
                (2, lam),
                (3, (-lam) % r),
                (4, lam2),
                (5, (-lam2) % r),
            ):
                dbl_checks += 1
                R = R0
                hit_short = False
                for step in range(1, 7):
                    R = apply_unit_ec(ec_dbl(R, p), uidx, beta, beta2, p)
                    if step in (2, 3, 6) and R == R0:
                        hit_short = True
                if not hit_short:
                    dbl_passed += 1

    return cycle_checks, cycle_passed, dbl_checks, dbl_passed


def make_branches(P, Q, p: int, r: int, rng: random.Random):
    branches = []
    for _ in range(BRANCHES):
        al = rng.randrange(1, r)
        be = rng.randrange(1, r)
        M = ec_add(ec_mul(al, P, p), ec_mul(be, Q, p), p)
        branches.append((M, al, be))
    return branches


def solve_plain_rho(P, Q, p: int, r: int, rng: random.Random):
    total_steps = 0
    for _attempt in range(20):
        branches = make_branches(P, Q, p, r, rng)
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        R = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p)
        seen = {}
        while True:
            if R is None:
                break
            if R in seen:
                a0, b0 = seen[R]
                db = (b - b0) % r
                if db != 0:
                    n = ((a0 - a) * pow(db, -1, r)) % r
                    return n, total_steps
                break
            seen[R] = (a, b)
            idx = (R[0] ^ (R[1] >> 1)) & (BRANCHES - 1)
            M, al, be = branches[idx]
            R = ec_add(R, M, p)
            a = (a + al) % r
            b = (b + be) % r
            total_steps += 1
    return None, total_steps


def probe_naive_g6_first_collision(curve, Q, rng: random.Random):
    """Run ONE naive G_6-class 16-adding walk (no cycle escape) until its first
    G_6-orbit collision; classify whether productive or fruitless and record
    exact cycle length L if fruitless."""
    p = curve["p"]
    r = curve["r"]
    beta = curve["beta"]
    beta2 = (beta * beta) % p
    lam = curve["lam"]
    lam2 = (lam * lam) % r
    P = curve["P"]

    branches = make_branches(P, Q, p, r, rng)
    a = rng.randrange(1, r)
    b = rng.randrange(1, r)
    R = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p)
    R, mu = g6_canonical(R, beta, beta2, lam, lam2, p, r)
    a = (a * mu) % r
    b = (b * mu) % r

    seen = {}
    step = 0
    while True:
        if R is None:
            return "infinity", 0, None, step
        if R in seen:
            prev_step, a0, b0 = seen[R]
            cycle_len = step - prev_step
            db = (b - b0) % r
            da = (a - a0) % r
            if db == 0 and da == 0:
                return "fruitless", cycle_len, None, step
            if db != 0:
                n = ((a0 - a) * pow(db, -1, r)) % r
                return "productive", cycle_len, n, step
            return "degenerate", cycle_len, None, step
        seen[R] = (step, a, b)
        idx = (R[0] ^ (R[1] >> 1)) & (BRANCHES - 1)
        M, al, be = branches[idx]
        R1 = ec_add(R, M, p)
        R, mu = g6_canonical(R1, beta, beta2, lam, lam2, p, r)
        a = (mu * (a + al)) % r
        b = (mu * (b + be)) % r
        step += 1


def probe_g2_only_escaped_s4(curve, Q, rng: random.Random):
    """Run ONE G_6-class 4-branch walk that ONLY suppresses G_2-style 2-cycles
    (window size 2, escaping via doubling only if R_cand == prev_R), isolating
    the emergence of CM-specific 3-cycles (mu in {lam, lam^2}) and 6-cycles
    (mu in {-lam, -lam^2}) that survive 2-cycle-only negation-map defenses."""
    p = curve["p"]
    r = curve["r"]
    beta = curve["beta"]
    beta2 = (beta * beta) % p
    lam = curve["lam"]
    lam2 = (lam * lam) % r
    P = curve["P"]

    branches = []
    for _ in range(4):
        al = rng.randrange(1, r)
        be = rng.randrange(1, r)
        M = ec_add(ec_mul(al, P, p), ec_mul(be, Q, p), p)
        branches.append((M, al, be))

    a = rng.randrange(1, r)
    b = rng.randrange(1, r)
    R = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p)
    R, mu = g6_canonical(R, beta, beta2, lam, lam2, p, r)
    a = (a * mu) % r
    b = (b * mu) % r

    seen = {}
    prev_R = None
    step = 0
    while True:
        if R is None:
            return "infinity", 0, None
        if R in seen:
            prev_step, a0, b0 = seen[R]
            clen = step - prev_step
            da = (a - a0) % r
            db = (b - b0) % r
            if da == 0 and db == 0:
                return "fruitless", clen, None
            if db != 0:
                n = ((a0 - a) * pow(db, -1, r)) % r
                return "productive", clen, n
            return "degenerate", clen, None
        seen[R] = (step, a, b)
        idx = (R[0] ^ (R[1] >> 1)) & 3
        M, al, be = branches[idx]
        R_cand, mu_cand = g6_canonical(ec_add(R, M, p), beta, beta2, lam, lam2, p, r)
        if R_cand == prev_R or R_cand == R:
            # G_2-style 2-cycle-only defense: escape via doubling ONLY on lag <= 2
            R_next, mu_next = g6_canonical(ec_dbl(R, p), beta, beta2, lam, lam2, p, r)
            prev_R = R
            R = R_next
            a = (mu_next * (2 * a)) % r
            b = (mu_next * (2 * b)) % r
        else:
            prev_R = R
            R = R_cand
            a = (mu_cand * (a + al)) % r
            b = (mu_cand * (b + be)) % r
        step += 1


def solve_escaped_g6_rho(curve, Q, rng: random.Random):
    """G_6-class 16-adding walk with short-cycle lookahead (window 6) +
    doubling-step escape R -> rep_{G_6}(2R), directly instantiating our Lean 4
    doubling_escape_no_2_3_6_cycles theorem."""
    p = curve["p"]
    r = curve["r"]
    beta = curve["beta"]
    beta2 = (beta * beta) % p
    lam = curve["lam"]
    lam2 = (lam * lam) % r
    P = curve["P"]

    total_steps = 0
    escapes = 0
    fruitless_aborts = 0

    for _attempt in range(20):
        branches = make_branches(P, Q, p, r, rng)
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        R = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p)
        R, mu = g6_canonical(R, beta, beta2, lam, lam2, p, r)
        a = (a * mu) % r
        b = (b * mu) % r

        seen = {}
        recent = []
        while True:
            if R is None:
                break
            if R in seen:
                a0, b0 = seen[R]
                db = (b - b0) % r
                if db != 0:
                    n = ((a0 - a) * pow(db, -1, r)) % r
                    return n, total_steps, escapes, fruitless_aborts
                fruitless_aborts += 1
                break
            seen[R] = (a, b)
            recent.append(R)
            if len(recent) > 6:
                recent.pop(0)

            idx = (R[0] ^ (R[1] >> 1)) & (BRANCHES - 1)
            M, al, be = branches[idx]
            R_cand, mu_cand = g6_canonical(ec_add(R, M, p), beta, beta2, lam, lam2, p, r)
            total_steps += 1
            if R_cand in recent:
                # Apply Lean-certified doubling escape R -> rep_{G_6}(2R)
                R, mu = g6_canonical(ec_dbl(R, p), beta, beta2, lam, lam2, p, r)
                a = (mu * (2 * a)) % r
                b = (mu * (2 * b)) % r
                escapes += 1
                total_steps += 1
            else:
                R = R_cand
                a = (mu_cand * (a + al)) % r
                b = (mu_cand * (b + be)) % r
    return None, total_steps, escapes, fruitless_aborts


def linreg_slope(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    total_cycle_checks = 0
    total_cycle_passed = 0
    total_dbl_checks = 0
    total_dbl_passed = 0

    total_targets = 0
    plain_solved = 0
    escaped_solved = 0
    escaped_fruitless_aborts = 0
    escaped_total_escapes = 0

    naive_productive = 0
    naive_fruitless = 0
    naive_f_len2 = 0
    naive_f_len3 = 0
    naive_f_len6 = 0
    naive_f_other = 0

    g2only_s4_probes = 0
    g2only_s4_productive = 0
    g2only_s4_fruitless = 0
    g2only_s4_len3 = 0
    g2only_s4_len6 = 0
    g2only_s4_other = 0

    log_rs = []
    log_plain_means = []
    log_escaped_means = []

    flat = {}

    for k in BIT_SIZES:
        curve = generate_pm_j0_curve(k)
        p, r, b_coeff, P = curve["p"], curve["r"], curve["b"], curve["P"]
        cc, cp, dc, dp = verify_universal_cycles(curve, rng)
        total_cycle_checks += cc
        total_cycle_passed += cp
        total_dbl_checks += dc
        total_dbl_passed += dp
        if cc != cp or dc != dp:
            violations += 1

        nt = TARGETS_BY_K[k]
        plain_steps_sum = 0
        escaped_steps_sum = 0
        k_naive_f = 0
        k_naive_f2 = 0
        k_naive_f3 = 0
        k_naive_f6 = 0

        for _ in range(nt):
            total_targets += 1
            n_true = rng.randrange(1, r)
            Q = ec_mul(n_true, P, p)

            n_plain, st_plain = solve_plain_rho(P, Q, p, r, rng)
            if n_plain == n_true and ec_mul(n_plain, P, p) == Q:
                plain_solved += 1
            else:
                violations += 1
            plain_steps_sum += st_plain

            kind, clen, n_naive, _st_naive = probe_naive_g6_first_collision(curve, Q, rng)
            if kind == "productive":
                if n_naive == n_true and ec_mul(n_naive, P, p) == Q:
                    naive_productive += 1
                else:
                    violations += 1
            elif kind == "fruitless":
                naive_fruitless += 1
                k_naive_f += 1
                if clen == 2:
                    naive_f_len2 += 1
                    k_naive_f2 += 1
                elif clen == 3:
                    naive_f_len3 += 1
                    k_naive_f3 += 1
                elif clen == 6:
                    naive_f_len6 += 1
                    k_naive_f6 += 1
                else:
                    naive_f_other += 1
            else:
                naive_fruitless += 1
                naive_f_other += 1
                k_naive_f += 1

            n_esc, st_esc, esc_cnt, fab = solve_escaped_g6_rho(curve, Q, rng)
            if n_esc == n_true and ec_mul(n_esc, P, p) == Q:
                escaped_solved += 1
            else:
                violations += 1
            escaped_steps_sum += st_esc
            escaped_total_escapes += esc_cnt
            escaped_fruitless_aborts += fab

        if k in (18, 20, 22):
            for _ in range(40):
                g2only_s4_probes += 1
                n_p = rng.randrange(1, r)
                Q_p = ec_mul(n_p, P, p)
                gk, gclen, gn = probe_g2_only_escaped_s4(curve, Q_p, rng)
                if gk == "productive":
                    if gn == n_p and ec_mul(gn, P, p) == Q_p:
                        g2only_s4_productive += 1
                    else:
                        violations += 1
                else:
                    g2only_s4_fruitless += 1
                    if gclen == 3:
                        g2only_s4_len3 += 1
                    elif gclen == 6:
                        g2only_s4_len6 += 1
                    else:
                        g2only_s4_other += 1

        plain_mean = plain_steps_sum / nt
        escaped_mean = escaped_steps_sum / nt
        speedup = plain_mean / escaped_mean
        th_plain = math.sqrt(math.pi * r / 2.0)
        th_g6 = math.sqrt(math.pi * r / 12.0)

        log_rs.append(math.log(r))
        log_plain_means.append(math.log(plain_mean))
        log_escaped_means.append(math.log(escaped_mean))

        flat[f"k{k}_p"] = p
        flat[f"k{k}_c"] = curve["c"]
        flat[f"k{k}_b"] = b_coeff
        flat[f"k{k}_r"] = r
        flat[f"k{k}_plain_ratio_theory"] = round(plain_mean / th_plain, 4)
        flat[f"k{k}_escaped_g6_ratio_theory"] = round(escaped_mean / th_g6, 4)
        flat[f"k{k}_speedup_plain_over_g6"] = round(speedup, 4)
        flat[f"k{k}_naive_fruitless_count"] = k_naive_f
        flat[f"k{k}_naive_f2_count"] = k_naive_f2
        flat[f"k{k}_naive_f3_count"] = k_naive_f3
        flat[f"k{k}_naive_f6_count"] = k_naive_f6

        print(
            f"[k={k}] p=2^{k}-{curve['c']}={p} b={b_coeff} r={r} | "
            f"plain={plain_mean:.1f} ({plain_mean/th_plain:.3f}x) | "
            f"esc_g6={escaped_mean:.1f} ({escaped_mean/th_g6:.3f}x, speedup={speedup:.3f}x) | "
            f"naive_fruitless={k_naive_f}/{nt} (L2={k_naive_f2}, L3={k_naive_f3}, L6={k_naive_f6})",
            file=sys.stderr,
        )

    slope_plain = linreg_slope(log_rs, log_plain_means)
    slope_escaped = linreg_slope(log_rs, log_escaped_means)
    mean_speedup = sum(flat[f"k{k}_speedup_plain_over_g6"] for k in BIT_SIZES) / len(BIT_SIZES)

    elapsed_s = time.perf_counter() - t0
    print(
        f"[verify_t0104_g6_cycles] elapsed_s={elapsed_s:.4f} "
        f"slope_plain={slope_plain:.4f} slope_escaped={slope_escaped:.4f} "
        f"mean_speedup={mean_speedup:.4f}",
        file=sys.stderr,
    )

    result = {
        "task": "T-0104",
        "seed": SEED,
        "curves_tested": len(BIT_SIZES),
        "universal_cycle_checks": total_cycle_checks,
        "universal_cycle_passed": total_cycle_passed,
        "doubling_escape_checks": total_dbl_checks,
        "doubling_escape_passed": total_dbl_passed,
        "total_targets": total_targets,
        "plain_rho_solved": plain_solved,
        "escaped_g6_solved": escaped_solved,
        "escaped_g6_total_escapes": escaped_total_escapes,
        "escaped_g6_fruitless_aborts": escaped_fruitless_aborts,
        "naive_g6_productive": naive_productive,
        "naive_g6_fruitless_total": naive_fruitless,
        "naive_g6_fruitless_len2": naive_f_len2,
        "naive_g6_fruitless_len3": naive_f_len3,
        "naive_g6_fruitless_len6": naive_f_len6,
        "naive_g6_fruitless_other": naive_f_other,
        "g2only_s4_probes": g2only_s4_probes,
        "g2only_s4_productive": g2only_s4_productive,
        "g2only_s4_fruitless_total": g2only_s4_fruitless,
        "g2only_s4_fruitless_len3": g2only_s4_len3,
        "g2only_s4_fruitless_len6": g2only_s4_len6,
        "g2only_s4_fruitless_other": g2only_s4_other,
        "mean_speedup_plain_over_escaped_g6": round(mean_speedup, 4),
        "loglog_slope_plain": round(slope_plain, 4),
        "loglog_slope_escaped_g6": round(slope_escaped, 4),
        "violations": violations,
        "ok": (
            violations == 0
            and total_cycle_passed == total_cycle_checks
            and total_dbl_passed == total_dbl_checks
            and plain_solved == total_targets
            and escaped_solved == total_targets
        ),
    }
    result.update(flat)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
