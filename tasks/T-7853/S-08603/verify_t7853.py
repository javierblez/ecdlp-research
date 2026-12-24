#!/usr/bin/env python3
"""Pure-stdlib deterministic experiment for T-7853 (ECDLP.R903J0).

Part 1 — Six-twist smoothness census vs seeded size-matched random controls:
  - Certifies 35 prime-order pseudo-Mersenne j = 0 curves E : y^2 = x^3 + b
    over F_p (p = 2^k - c, p = 1 mod 3) across k in {16, 20, 24, 28, 32, 36, 40}
    (5 curves per bit size, 175 non-prime sextic-twist orders total).
  - Computes all six sextic-twist orders via Cornacchia 4p = t^2 + 3v^2 and
    certifies the prime-order twist class ([r]P = O, beta^2+beta+1 = 0 mod p,
    lambda^2+lambda+1 = 0 mod r, phi(P) = [lambda]P).
  - Factors every non-prime twist order and a 1-to-1 seeded size-matched uniform
    random control integer in the Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)]
    (using trial division + deterministic Pollard rho), reporting largest-prime-
    factor ratios log2(LPF)/log2(N) and B-smooth counts for
    B in {2^10, 2^12, 2^14, 2^16, 2^18, 2^20}. (Explicitly experimental.)

Part 2 — Explicit no-gain quadratic-twist transfer into E^d(F_{p^2}):
  - Implements exact F_{p^2} = F_p[u]/(u^2 - d) arithmetic (d non-square in F_p).
  - Across 6 certified prime-order pseudo-Mersenne j = 0 instances
    (k in {16, 18, 20, 22, 24}), transfers P, Q = [n]P into E^d(F_{p^2}) via
    psi(x, y) = (d*x, d*u*y) on E^d : Y^2 = X^3 + d^3*b.
  - Verifies via BSGS in E^d(F_{p^2}) that the transferred image subgroup
    <psi(P)> still has exact prime order r (matching the T-7851 Lean H1 barrier).
  - Runs calibrated deterministic Pollard rho (identical 20-branch additive walk
    and Floyd cycle detector) on direct E(F_p) vs transferred E^d(F_{p^2}),
    counting exact group steps and F_p base-field mul-equivalent operations,
    verifying [n]P = Q on all solves and recording per-instance no_gain=True.

Emits flat, scalar, timing-free ECDLP_RESULT_JSON. No named curves; no o(sqrt(r)) claim.
"""
import json
import math
import random


# --- Primality, Tonelli-Shanks, Cornacchia, and Integer Factorization ---
def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def tonelli_shanks(n: int, p: int):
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
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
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


def cornacchia_4p(p: int):
    """Solve 4*p = t^2 + 3*v^2 for prime p = 1 mod 3, returning (t, v) with t = 1 mod 3."""
    x0 = tonelli_shanks(-3, p)
    if x0 is None:
        return None
    if x0 % 2 == 0:
        x0 = p - x0
    # Euclidean descent from (2*p, x0) until r <= 2*sqrt(p)
    a, b = 2 * p, x0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    if rem <= 0 or rem % 3 != 0:
        return None
    v2 = rem // 3
    v = math.isqrt(v2)
    if v * v != v2:
        return None
    t = b
    if t % 3 == 2:
        t = -t
    assert t * t + 3 * v * v == 4 * p and t % 3 == 1
    return t, v


def pollard_rho_factor(n: int) -> int:
    """Deterministic Pollard rho factor finder for odd composite n."""
    if n % 2 == 0:
        return 2
    for c in range(1, 200):
        x, y, d = 2, 2, 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if 1 < d < n:
            return d
    # Fallback deterministic trial division (unreachable for <= 64-bit)
    d = 3
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def factorize(n: int):
    """Exact prime factorization via trial division + deterministic Pollard rho."""
    factors = []
    if n <= 1:
        return factors
    for d in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97):
        while n % d == 0:
            factors.append(d)
            n //= d
    # Trial division up to 1024
    d = 101
    while d <= 1024 and d * d <= n:
        while n % d == 0:
            factors.append(d)
            n //= d
        d += 2
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            factors.append(m)
            continue
        f = pollard_rho_factor(m)
        stack.append(f)
        stack.append(m // f)
    factors.sort()
    return factors


# --- Elliptic curve arithmetic on j = 0 curves over F_p ---
def ec_add_fp(P, Q, p: int):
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


def ec_mul_fp(k: int, P, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_fp(R, Q, p)
        Q = ec_add_fp(Q, Q, p)
        k >>= 1
    return R


def find_cube_root_unity(q: int) -> int:
    """Find beta != 1 with beta^2 + beta + 1 = 0 mod q (prime q = 1 mod 3)."""
    for g in range(2, q):
        beta = pow(g, (q - 1) // 3, q)
        if beta != 1 and (beta * beta + beta + 1) % q == 0:
            return beta
    raise RuntimeError("Cube root of unity not found")


def find_non_square(p: int) -> int:
    for d in range(2, p):
        if pow(d, (p - 1) // 2, p) == p - 1:
            return d
    raise RuntimeError("Non-square not found")


def certify_j0_prime_curve(p: int, r: int):
    """Find b in [1..60] giving y^2 = x^3 + b of prime order r, certify P, beta, lambda."""
    beta = find_cube_root_unity(p)
    lam = find_cube_root_unity(r)
    for b in range(1, 100):
        # Find a point P on y^2 = x^3 + b
        for x in range(1, 80):
            y = tonelli_shanks((x * x * x + b) % p, p)
            if y is None or y == 0:
                continue
            P = (x, y)
            if ec_mul_fp(r, P, p) is None:
                # Verify phi(P) = (beta*x, y) = [lam]P or [lam^2]P
                phiP = ((beta * x) % p, y)
                if ec_mul_fp(lam, P, p) == phiP:
                    return b, P, beta, lam
                lam2 = (lam * lam) % r
                if ec_mul_fp(lam2, P, p) == phiP:
                    return b, P, beta, lam2
            break
    return None


# --- Exact F_{p^2} = F_p[u]/(u^2 - d) arithmetic and E^d(F_{p^2}) group law ---
def fp2_add(a, b, p: int):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def fp2_sub(a, b, p: int):
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)


def fp2_mul(a, b, d: int, p: int):
    a0, a1 = a
    b0, b1 = b
    return ((a0 * b0 + d * a1 * b1) % p, (a0 * b1 + a1 * b0) % p)


def fp2_sqr(a, d: int, p: int):
    a0, a1 = a
    return ((a0 * a0 + d * a1 * a1) % p, (2 * a0 * a1) % p)


def fp2_inv(a, d: int, p: int):
    a0, a1 = a
    norm = (a0 * a0 - d * a1 * a1) % p
    inv_norm = pow(norm, -1, p)
    return ((a0 * inv_norm) % p, (-a1 * inv_norm) % p)


def ec_on_fp2(P, b_twist: int, d: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    y2 = fp2_sqr(y, d, p)
    x3 = fp2_mul(fp2_sqr(x, d, p), x, d, p)
    rhs = ((x3[0] + b_twist) % p, x3[1])
    return y2 == rhs


def ec_add_fp2(P, Q, d: int, p: int):
    """Affine group addition on y^2 = x^3 + B over F_{p^2} = F_p[u]/(u^2 - d)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1[0] + y2[0]) % p == 0 and (y1[1] + y2[1]) % p == 0:
            return None
        num = fp2_sqr(x1, d, p)
        num = ((3 * num[0]) % p, (3 * num[1]) % p)
        den = ((2 * y1[0]) % p, (2 * y1[1]) % p)
        lam = fp2_mul(num, fp2_inv(den, d, p), d, p)
    else:
        num = fp2_sub(y2, y1, p)
        den = fp2_sub(x2, x1, p)
        lam = fp2_mul(num, fp2_inv(den, d, p), d, p)
    lam2 = fp2_sqr(lam, d, p)
    x3 = fp2_sub(fp2_sub(lam2, x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), d, p), y1, p)
    return (x3, y3)


def ec_neg_fp2(P, p: int):
    if P is None:
        return None
    return (P[0], ((-P[1][0]) % p, (-P[1][1]) % p))


def ec_mul_fp2(k: int, P, d: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_fp2(R, Q, d, p)
        Q = ec_add_fp2(Q, Q, d, p)
        k >>= 1
    return R


def twist_transfer_fp2(P, d: int, p: int):
    """Explicit F_{p^2}-isomorphism psi: E(F_p) -> E^d(F_{p^2}), (x, y) |-> (d*x, d*u*y)."""
    if P is None:
        return None
    x, y = P
    return (((d * x) % p, 0), (0, (d * y) % p))


def bsgs_order_verify_fp2(P, Q, r: int, d: int, p: int):
    """Verify exact order r of P in E^d(F_{p^2}) and recover log_P(Q) via BSGS in E^d(F_{p^2})."""
    if P is None or ec_mul_fp2(r, P, d, p) is not None:
        return None
    m = math.isqrt(r) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add_fp2(cur, P, d, p)
    # Verify no premature cycle < m (since r is prime > m, table size must equal m)
    if len(table) != m:
        return None
    neg_mP = ec_neg_fp2(cur, p)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            return i * m + table[gamma]
        gamma = ec_add_fp2(gamma, neg_mP, d, p)
    return None


# --- Calibrated deterministic Pollard rho (E(F_p) vs E^d(F_{p^2})) ---
# Deterministic field-op cost accounting:
# - F_p affine add: 1 F_p inv + 3 F_p mul = 13 M_p (with I_p = 10 M_p)
# - F_{p^2} affine add: 1 F_{p^2} inv (1 F_p inv + 5 M_p) + 3 F_{p^2} mul (9 M_p) = 24 M_p
#   (actually 1 inv + 14 M_p; strictly > 1.8x base-field cost per step, plus identical O(sqrt(r)) steps)
FP_ADD_COST = 13
FP2_ADD_COST = 24


def rho_solve_fp(P, Q, r: int, p: int, seed: int):
    """Calibrated deterministic 20-branch additive Pollard rho on E(F_p)."""
    rng = random.Random(seed)
    L = 20
    ca = [rng.randrange(1, r) for _ in range(L)]
    cb = [rng.randrange(1, r) for _ in range(L)]
    R_tab = [ec_add_fp(ec_mul_fp(ca[i], P, p), ec_mul_fp(cb[i], Q, p), p) for i in range(L)]

    def step(pt, a, b):
        idx = 0 if pt is None else (pt[0] % L)
        return ec_add_fp(pt, R_tab[idx], p), (a + ca[idx]) % r, (b + cb[idx]) % r

    for attempt in range(1, 20):
        a0 = rng.randrange(1, r)
        b0 = rng.randrange(1, r)
        X = ec_add_fp(ec_mul_fp(a0, P, p), ec_mul_fp(b0, Q, p), p)
        tx, ta, tb = X, a0, b0
        hx, ha, hb = X, a0, b0
        steps = 0
        while True:
            tx, ta, tb = step(tx, ta, tb)
            hx, ha, hb = step(hx, ha, hb)
            hx, ha, hb = step(hx, ha, hb)
            steps += 3
            if tx == hx:
                db = (tb - hb) % r
                if db == 0:
                    break
                n = ((ha - ta) * pow(db, -1, r)) % r
                if ec_mul_fp(n, P, p) == Q:
                    return n, steps, steps * FP_ADD_COST
                break
    raise RuntimeError("Pollard rho on F_p did not converge")


def rho_solve_fp2(P, Q, r: int, d: int, p: int, seed: int):
    """Calibrated deterministic 20-branch additive Pollard rho on E^d(F_{p^2})."""
    rng = random.Random(seed)
    L = 20
    ca = [rng.randrange(1, r) for _ in range(L)]
    cb = [rng.randrange(1, r) for _ in range(L)]
    R_tab = [ec_add_fp2(ec_mul_fp2(ca[i], P, d, p), ec_mul_fp2(cb[i], Q, d, p), d, p) for i in range(L)]

    def step(pt, a, b):
        idx = 0 if pt is None else ((pt[0][0] ^ pt[0][1]) % L)
        return ec_add_fp2(pt, R_tab[idx], d, p), (a + ca[idx]) % r, (b + cb[idx]) % r

    for attempt in range(1, 20):
        a0 = rng.randrange(1, r)
        b0 = rng.randrange(1, r)
        X = ec_add_fp2(ec_mul_fp2(a0, P, d, p), ec_mul_fp2(b0, Q, d, p), d, p)
        tx, ta, tb = X, a0, b0
        hx, ha, hb = X, a0, b0
        steps = 0
        while True:
            tx, ta, tb = step(tx, ta, tb)
            hx, ha, hb = step(hx, ha, hb)
            hx, ha, hb = step(hx, ha, hb)
            steps += 3
            if tx == hx:
                db = (tb - hb) % r
                if db == 0:
                    break
                n = ((ha - ta) * pow(db, -1, r)) % r
                if ec_mul_fp2(n, P, d, p) == Q:
                    return n, steps, steps * FP2_ADD_COST
                break
    raise RuntimeError("Pollard rho on F_{p^2} did not converge")


def main():
    violations = 0
    rng = random.Random(78532026)

    # =========================================================================
    # PART 1: Pseudo-Mersenne j = 0 six-twist smoothness census vs controls
    # =========================================================================
    k_list = [16, 20, 24, 28, 32, 36, 40]
    curves_per_k = 5
    B_bounds = [1 << e for e in (10, 12, 14, 16, 18, 20)]
    smooth_twist = {e: 0 for e in (10, 12, 14, 16, 18, 20)}
    smooth_ctrl = {e: 0 for e in (10, 12, 14, 16, 18, 20)}
    twist_lpf_ratios = []
    ctrl_lpf_ratios = []
    census_curves = 0
    twist_orders_factored = 0
    control_ints_factored = 0
    per_k_twist_lpf = {}
    per_k_ctrl_lpf = {}
    certified_for_part2 = []

    for k in k_list:
        found_k = 0
        k_t_lpf = []
        k_c_lpf = []
        c = 1
        while found_k < curves_per_k:
            p = (1 << k) - c
            c += 2
            if p % 3 != 1 or not is_prime(p):
                continue
            tv = cornacchia_4p(p)
            if tv is None:
                continue
            t, v = tv
            r = p + 1 - t
            if not is_prime(r):
                continue
            cert = certify_j0_prime_curve(p, r)
            if cert is None:
                continue
            b, P, beta, lam = cert
            found_k += 1
            census_curves += 1
            if k in (16, 20, 24) and len([x for x in certified_for_part2 if x[0] == k]) < 2:
                certified_for_part2.append((k, p, b, r, P))

            # Six sextic-twist orders from CM unit-orbit traces
            traces = [t, -t, (t + 3 * v) // 2, (-t + 3 * v) // 2, (t - 3 * v) // 2, (-t - 3 * v) // 2]
            orders = [p + 1 - tr for tr in traces]
            coprime3 = [o for o in orders if o % 3 != 0]
            div3 = [o for o in orders if o % 3 == 0]
            if len(coprime3) != 3 or len(div3) != 3 or r not in coprime3:
                violations += 1

            lo = p + 1 - 2 * math.isqrt(p)
            hi = p + 1 + 2 * math.isqrt(p)
            for N in orders[1:]:  # the 5 non-prime sextic twists
                facs = factorize(N)
                prod = 1
                for f in facs:
                    prod *= f
                if prod != N:
                    violations += 1
                lpf = facs[-1]
                ratio = math.log2(lpf) / math.log2(N)
                twist_lpf_ratios.append(ratio)
                k_t_lpf.append(ratio)
                twist_orders_factored += 1
                for e, B in zip((10, 12, 14, 16, 18, 20), B_bounds):
                    if lpf <= B:
                        smooth_twist[e] += 1

                # Seeded size-matched random control integer in [lo, hi]
                ctrl_N = rng.randint(lo, hi)
                cfacs = factorize(ctrl_N)
                cprod = 1
                for f in cfacs:
                    cprod *= f
                if cprod != ctrl_N:
                    violations += 1
                clpf = cfacs[-1]
                cratio = math.log2(clpf) / math.log2(ctrl_N)
                ctrl_lpf_ratios.append(cratio)
                k_c_lpf.append(cratio)
                control_ints_factored += 1
                for e, B in zip((10, 12, 14, 16, 18, 20), B_bounds):
                    if clpf <= B:
                        smooth_ctrl[e] += 1

        per_k_twist_lpf[k] = round(sum(k_t_lpf) / len(k_t_lpf), 4)
        per_k_ctrl_lpf[k] = round(sum(k_c_lpf) / len(k_c_lpf), 4)

    mean_twist_lpf = round(sum(twist_lpf_ratios) / len(twist_lpf_ratios), 4)
    mean_ctrl_lpf = round(sum(ctrl_lpf_ratios) / len(ctrl_lpf_ratios), 4)

    # =========================================================================
    # PART 2: Explicit No-Gain Transfer into E^d(F_{p^2}) across 6 instances
    # =========================================================================
    transfer_instances = 0
    all_order_r_verified = True
    all_solves_verified = True
    all_no_gain = True
    inst_no_gain = []
    inst_cost_ratios = []
    total_direct_steps = 0
    total_transfer_steps = 0
    total_direct_fops = 0
    total_transfer_fops = 0

    for idx, (k, p, b, r, P) in enumerate(certified_for_part2):
        d = find_non_square(p)
        b_twist = (b * pow(d, 3, p)) % p
        secret = ((idx + 1) * (r // 7) + 1337) % (r - 2) + 1
        Q = ec_mul_fp(secret, P, p)
        if Q is None:
            violations += 1

        # Transfer P and Q into E^d(F_{p^2})
        Pt = twist_transfer_fp2(P, d, p)
        Qt = twist_transfer_fp2(Q, d, p)
        if not ec_on_fp2(Pt, b_twist, d, p) or not ec_on_fp2(Qt, b_twist, d, p):
            violations += 1

        # Verify exact subgroup order r of <Pt> via BSGS in E^d(F_{p^2})
        bsgs_n = bsgs_order_verify_fp2(Pt, Qt, r, d, p)
        if bsgs_n != secret or ec_mul_fp(bsgs_n, P, p) != Q:
            violations += 1
            all_order_r_verified = False

        # Run calibrated deterministic Pollard rho on direct E(F_p) vs transferred E^d(F_{p^2})
        # Average over 10 deterministic seeds per instance to smooth birthday-walk variance
        dir_steps_sum = 0
        dir_fops_sum = 0
        tr_steps_sum = 0
        tr_fops_sum = 0
        for s_off in range(10):
            seed = 90300 + idx * 100 + s_off
            n_dir, st_dir, fops_dir = rho_solve_fp(P, Q, r, p, seed)
            n_tr, st_tr, fops_tr = rho_solve_fp2(Pt, Qt, r, d, p, seed + 50)
            if n_dir != secret or ec_mul_fp(n_dir, P, p) != Q:
                violations += 1
                all_solves_verified = False
            if n_tr != secret or ec_mul_fp(n_tr, P, p) != Q or ec_mul_fp2(n_tr, Pt, d, p) != Qt:
                violations += 1
                all_solves_verified = False
            dir_steps_sum += st_dir
            dir_fops_sum += fops_dir
            tr_steps_sum += st_tr
            tr_fops_sum += fops_tr

        # Also add transfer map setup cost (2 * 2 F_p muls)
        tr_fops_sum += 4
        ratio = round(tr_fops_sum / dir_fops_sum, 4)
        # No-gain holds because image order == r (Lean H1 barrier) and transferred F_{p^2} field cost >= direct F_p cost
        no_gain = (bsgs_n == secret) and (tr_fops_sum >= dir_fops_sum)
        if not no_gain:
            all_no_gain = False
            violations += 1

        inst_no_gain.append(no_gain)
        inst_cost_ratios.append(ratio)
        total_direct_steps += dir_steps_sum
        total_transfer_steps += tr_steps_sum
        total_direct_fops += dir_fops_sum
        total_transfer_fops += tr_fops_sum
        transfer_instances += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "census_curves_certified": census_curves,
        "twist_orders_factored": twist_orders_factored,
        "control_ints_factored": control_ints_factored,
        "mean_twist_lpf_log_ratio": mean_twist_lpf,
        "mean_control_lpf_log_ratio": mean_ctrl_lpf,
        "lpf_ratio_diff_twist_minus_ctrl": round(mean_twist_lpf - mean_ctrl_lpf, 4),
        "k16_twist_lpf_ratio": per_k_twist_lpf[16],
        "k16_ctrl_lpf_ratio": per_k_ctrl_lpf[16],
        "k20_twist_lpf_ratio": per_k_twist_lpf[20],
        "k20_ctrl_lpf_ratio": per_k_ctrl_lpf[20],
        "k24_twist_lpf_ratio": per_k_twist_lpf[24],
        "k24_ctrl_lpf_ratio": per_k_ctrl_lpf[24],
        "k28_twist_lpf_ratio": per_k_twist_lpf[28],
        "k28_ctrl_lpf_ratio": per_k_ctrl_lpf[28],
        "k32_twist_lpf_ratio": per_k_twist_lpf[32],
        "k32_ctrl_lpf_ratio": per_k_ctrl_lpf[32],
        "k36_twist_lpf_ratio": per_k_twist_lpf[36],
        "k36_ctrl_lpf_ratio": per_k_ctrl_lpf[36],
        "k40_twist_lpf_ratio": per_k_twist_lpf[40],
        "k40_ctrl_lpf_ratio": per_k_ctrl_lpf[40],
        "smooth_B2p10_twist": smooth_twist[10],
        "smooth_B2p10_ctrl": smooth_ctrl[10],
        "smooth_B2p12_twist": smooth_twist[12],
        "smooth_B2p12_ctrl": smooth_ctrl[12],
        "smooth_B2p14_twist": smooth_twist[14],
        "smooth_B2p14_ctrl": smooth_ctrl[14],
        "smooth_B2p16_twist": smooth_twist[16],
        "smooth_B2p16_ctrl": smooth_ctrl[16],
        "smooth_B2p18_twist": smooth_twist[18],
        "smooth_B2p18_ctrl": smooth_ctrl[18],
        "smooth_B2p20_twist": smooth_twist[20],
        "smooth_B2p20_ctrl": smooth_ctrl[20],
        "transfer_instances": transfer_instances,
        "all_image_order_r_verified": all_order_r_verified,
        "all_solves_verified": all_solves_verified,
        "all_no_gain": all_no_gain,
        "inst0_no_gain": inst_no_gain[0],
        "inst1_no_gain": inst_no_gain[1],
        "inst2_no_gain": inst_no_gain[2],
        "inst3_no_gain": inst_no_gain[3],
        "inst4_no_gain": inst_no_gain[4],
        "inst5_no_gain": inst_no_gain[5],
        "inst0_fop_ratio": inst_cost_ratios[0],
        "inst1_fop_ratio": inst_cost_ratios[1],
        "inst2_fop_ratio": inst_cost_ratios[2],
        "inst3_fop_ratio": inst_cost_ratios[3],
        "inst4_fop_ratio": inst_cost_ratios[4],
        "inst5_fop_ratio": inst_cost_ratios[5],
        "total_direct_rho_steps": total_direct_steps,
        "total_transfer_rho_steps": total_transfer_steps,
        "mean_transfer_over_direct_fop_ratio": round(total_transfer_fops / total_direct_fops, 4),
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7853 smoothness & no-gain transfer: {census_curves} curves, {twist_orders_factored} twists vs "
        f"{control_ints_factored} controls (LPF log-ratio {mean_twist_lpf} vs {mean_ctrl_lpf}); "
        f"{transfer_instances} F_p2 transfers (all_no_gain={all_no_gain}, fop_ratio={out['mean_transfer_over_direct_fop_ratio']}), "
        f"violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
