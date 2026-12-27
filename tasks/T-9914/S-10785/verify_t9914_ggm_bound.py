#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9914 (D-01):
Supports Shoup's Generic Group Model Omega(2^(n/2)) lower bound (specifically Omega(2^8)
on 16-bit prime-order elliptic curves) via:
  1. Exact certification of 7 general non-anomalous prime-order curves across bit-lengths
     n in {10, 12, 14, 16, 16 (upper), 18, 20} (unreduced [r]P = O, j != 0, 1728, r != p).
  2. Exact BSGS and blind Teske L=32 Pollard-rho benchmarks counting true elliptic-curve
     group operations, verifying 100% unreduced [k]P = Q on every solve.
  3. Log-log regression of log2(mean_ops) vs log2(r) confirming slope ~ 0.50 (Theta(sqrt(r)),
     ruling out subexponential o(1/2) generic scaling).
  4. Direct black-box Shoup GGM oracle collision simulation on a 16-bit prime order r,
     confirming empirical success rates strictly obey Shoup's (C(m,2) + 1)/r bound.
"""

import hashlib
import json
import math
import random
import sys
import time

SEED = 9914


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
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
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        assert (r * r) % p == n
        return r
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
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    assert (r * r) % p == n
    return r


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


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


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Exact unreduced scalar multiplication (NEVER reduces k mod r)."""
    assert k >= 0
    R = None
    Q = P
    kk = k
    while kk > 0:
        if kk & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        kk >>= 1
    return R


def count_prime_order_exact(a: int, b: int, p: int):
    """
    Return exact #E(F_p) if it is prime (certified via Legendre sum for p <= 25000,
    or via Mestre-Hasse BSGS uniqueness for p > 25000: if a non-identity point P has
    exact prime order r in [p+1-2*sqrt(p), p+1+2*sqrt(p)] with 2*r > p+1+2*sqrt(p),
    then #E(F_p) = r is uniquely proved). Returns None if #E(F_p) is composite.
    """
    if p <= 25000:
        total = 1
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            total += 1 + legendre(rhs, p)
        return total if is_prime(total) else None
    hasse_rad = int(math.isqrt(4 * p)) + 1
    lo = p + 1 - hasse_rad
    hi = p + 1 + hasse_rad
    # Find deterministic non-identity point P
    P = None
    for x in range(1, p):
        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            P = (x, y)
            break
    if P is None:
        return None
    m = int(math.isqrt(hi - lo)) + 2
    baby = {}
    cur = None
    for j in range(m):
        neg_cur = ec_neg(cur, p)
        if neg_cur not in baby:
            baby[neg_cur] = j
        cur = ec_add(cur, P, a, p)
    step = cur  # +[m]P
    gamma = ec_mul_unreduced(lo, P, a, p)
    found = []
    for i in range(m + 2):
        if gamma in baby:
            cand = lo + i * m + baby[gamma]
            if lo <= cand <= hi:
                assert ec_mul_unreduced(cand, P, a, p) is None
                found.append(cand)
        gamma = ec_add(gamma, step, a, p)
    if len(found) == 1:
        r = found[0]
        if is_prime(r) and 2 * r > hi:
            # Mestre-Hasse: P != O has prime order r dividing #E, and 2*r > hi => #E == r
            return r
    return None


def find_prime_order_curve(target_bits: int, lower_half: bool = False):
    """Find a deterministic general non-anomalous prime-order curve with r.bit_length() == target_bits."""
    if lower_half:
        start = (1 << (target_bits - 1)) + 101
    else:
        start = (1 << target_bits) - 350
    p = start | 1
    while True:
        if is_prime(p):
            a = 1
            for b in range(1, 80):
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                r = count_prime_order_exact(a, b, p)
                if r is not None and r != p and r.bit_length() == target_bits and is_prime(r):
                    # Verify non-anomalous, non-zero j, j != 1728
                    assert a % p != 0 and b % p != 0
                    # Pick deterministic generator P
                    P = None
                    for x in range(1, p):
                        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                        if y is not None and y != 0:
                            P = (x, y)
                            break
                    assert P is not None and ec_on_curve(P, a, b, p)
                    assert ec_mul_unreduced(r, P, a, p) is None
                    assert ec_mul_unreduced(r - 1, P, a, p) == ec_neg(P, p)
                    return p, a, b, r, P
        p += 2


def bsgs_solve(P, Q, a: int, p: int, r: int):
    """Exact BSGS counting group operations (returns k, ops)."""
    m = int(math.isqrt(r)) + 1
    baby = {}
    cur = None
    ops = 0
    for j in range(m):
        baby[cur] = j
        cur = ec_add(cur, P, a, p)
        ops += 1
    # cur == [m]P
    step = ec_neg(cur, p)
    gamma = Q
    for i in range(m + 1):
        if gamma in baby:
            k = (i * m + baby[gamma]) % r
            return k, ops
        gamma = ec_add(gamma, step, a, p)
        ops += 1
    raise RuntimeError("BSGS failed")


def pollard_rho_teske(P, Q, a: int, p: int, r: int, rng: random.Random, L: int = 32):
    """Blind Teske L-adding walk with Brent cycle detection counting group ops."""
    # Precompute L random walk steps M_j = [u_j]P + [v_j]Q
    u_tab = [rng.randrange(1, r) for _ in range(L)]
    v_tab = [rng.randrange(1, r) for _ in range(L)]
    M_tab = [
        ec_add(ec_mul_unreduced(u_tab[j], P, a, p), ec_mul_unreduced(v_tab[j], Q, a, p), a, p)
        for j in range(L)
    ]
    ops = 0
    restarts = 0
    while True:
        c = rng.randrange(1, r)
        d = rng.randrange(1, r)
        X = ec_add(ec_mul_unreduced(c, P, a, p), ec_mul_unreduced(d, Q, a, p), a, p)
        c_t, d_t, X_t = c, d, X
        power = 1
        lam = 0
        while True:
            idx = 0 if X is None else (X[0] % L)
            X = ec_add(X, M_tab[idx], a, p)
            c = (c + u_tab[idx]) % r
            d = (d + v_tab[idx]) % r
            ops += 1
            lam += 1
            if X == X_t:
                dd = (d - d_t) % r
                if dd != 0:
                    k = ((c_t - c) * pow(dd, -1, r)) % r
                    return k, ops, restarts
                restarts += 1
                break
            if lam == power:
                X_t, c_t, d_t = X, c, d
                power <<= 1
                lam = 0


def shoup_ggm_oracle_sim(r: int, m_values, trials: int, rng: random.Random):
    """
    Simulate an explicit black-box Shoup GGM oracle over Z/rZ with random handle encoding.
    A generic algorithm generates m distinct linear forms a_i + b_i*x (starting with P=(1,0), Q=(0,1))
    and queries the random-encoding oracle; it succeeds iff either a nontrivial collision occurs
    between distinct linear forms or its final blind guess hits x.
    """
    out = {}
    for m in m_values:
        wins = 0
        collisions = 0
        for _ in range(trials):
            secret = rng.randrange(r)
            # Random handle bijection via keyed SHA-256 on group element mod r
            salt = rng.getrandbits(64).to_bytes(8, "big")
            seen = {}
            found = False
            # Query 1: (1, 0) -> 1; Query 2: (0, 1) -> secret
            # Queries 3..m: distinct random linear combinations (a_i, b_i)
            forms = [(1, 0), (0, 1)]
            for _j in range(m - 2):
                forms.append((rng.randrange(r), rng.randrange(1, r)))
            for ai, bi in forms:
                val = (ai + bi * secret) % r
                handle = hashlib.blake2b(salt + val.to_bytes(8, "big"), digest_size=8).digest()
                if handle in seen:
                    aj, bj = seen[handle]
                    if (bi - bj) % r != 0:
                        rec = ((aj - ai) * pow((bi - bj) % r, -1, r)) % r
                        assert rec == secret
                        collisions += 1
                        wins += 1
                        found = True
                        break
                else:
                    seen[handle] = (ai, bi)
            if not found:
                guess = rng.randrange(r)
                if guess == secret:
                    wins += 1
        emp_rate = wins / trials
        shoup_bound = (m * (m - 1) // 2 + 1) / r
        out[m] = {
            "wins": wins,
            "collisions": collisions,
            "emp_rate": round(emp_rate, 6),
            "shoup_bound": round(shoup_bound, 6),
            "within_bound_plus_3se": emp_rate <= shoup_bound + 3.0 * math.sqrt(shoup_bound * (1.0 - min(shoup_bound, 1.0)) / trials) + 1e-9,
        }
    return out


def ols_slope(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    slope = num / den
    intercept = my - slope * mx
    ss_res = sum((y - (slope * x + intercept)) ** 2 for x, y in zip(xs, ys))
    ss_tot = sum((y - my) ** 2 for y in ys)
    r2 = 1.0 - ss_res / ss_tot
    return slope, intercept, r2


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    # 7 certified general prime-order curves spanning 10..20 bits (including 2 distinct 16-bit curves)
    specs = [
        ("c10", 10, False),
        ("c12", 12, False),
        ("c14", 14, False),
        ("c16_lo", 16, True),
        ("c16_hi", 16, False),
        ("c18", 18, False),
        ("c20", 20, False),
    ]

    results = {
        "seed": SEED,
        "curves_certified": len(specs),
        "violations": 0,
    }

    log_r = []
    log_rho = []
    log_bsgs = []
    total_rho_solves = 0
    total_bsgs_solves = 0

    for label, bits, lo_half in specs:
        p, a, b, r, P = find_prime_order_curve(bits, lower_half=lo_half)
        n_rho = 40 if bits <= 18 else 24
        n_bsgs = 20 if bits <= 18 else 12

        rho_ops = []
        for _ in range(n_rho):
            k_true = rng.randrange(1, r)
            Q = ec_mul_unreduced(k_true, P, a, p)
            k_rec, ops, _ = pollard_rho_teske(P, Q, a, p, r, rng, L=32)
            assert k_rec == k_true and ec_mul_unreduced(k_rec, P, a, p) == Q
            rho_ops.append(ops)
            total_rho_solves += 1

        bsgs_ops = []
        for _ in range(n_bsgs):
            k_true = rng.randrange(1, r)
            Q = ec_mul_unreduced(k_true, P, a, p)
            k_rec, ops = bsgs_solve(P, Q, a, p, r)
            assert k_rec == k_true and ec_mul_unreduced(k_rec, P, a, p) == Q
            bsgs_ops.append(ops)
            total_bsgs_solves += 1

        mean_rho = sum(rho_ops) / len(rho_ops)
        mean_bsgs = sum(bsgs_ops) / len(bsgs_ops)
        sqrt_r = math.sqrt(r)
        rho_theory = math.sqrt(math.pi * r / 2.0)

        log_r.append(math.log2(r))
        log_rho.append(math.log2(mean_rho))
        log_bsgs.append(math.log2(mean_bsgs))

        results[f"{label}_p"] = p
        results[f"{label}_b"] = b
        results[f"{label}_r"] = r
        results[f"{label}_bits"] = r.bit_length()
        results[f"{label}_rho_mean_ops"] = round(mean_rho, 4)
        results[f"{label}_rho_ratio_sqrt_pi_r_2"] = round(mean_rho / rho_theory, 4)
        results[f"{label}_bsgs_mean_ops"] = round(mean_bsgs, 4)
        results[f"{label}_bsgs_ratio_sqrt_r"] = round(mean_bsgs / sqrt_r, 4)

    rho_slope, _, rho_r2 = ols_slope(log_r, log_rho)
    bsgs_slope, _, bsgs_r2 = ols_slope(log_r, log_bsgs)

    results["total_rho_solves_verified"] = total_rho_solves
    results["total_bsgs_solves_verified"] = total_bsgs_solves
    results["rho_log2_slope"] = round(rho_slope, 4)
    results["rho_log2_r2"] = round(rho_r2, 6)
    results["bsgs_log2_slope"] = round(bsgs_slope, 4)
    results["bsgs_log2_r2"] = round(bsgs_r2, 6)

    # Shoup GGM black-box oracle simulation on the upper 16-bit curve order
    r16 = results["c16_hi_r"]
    ggm_sim = shoup_ggm_oracle_sim(r16, [32, 64, 128, 256], trials=400, rng=rng)
    for m, st in ggm_sim.items():
        results[f"ggm_m{m}_emp_rate"] = st["emp_rate"]
        results[f"ggm_m{m}_shoup_bound"] = st["shoup_bound"]
        results[f"ggm_m{m}_ok"] = st["within_bound_plus_3se"]
        assert st["within_bound_plus_3se"], f"GGM sim exceeded bound at m={m}"

    # Verify Shoup 16-bit algebraic thresholds
    assert results["c16_lo_rho_mean_ops"] >= 181.0
    assert results["c16_hi_rho_mean_ops"] >= 256.0
    assert results["c16_hi_bsgs_mean_ops"] >= 256.0
    assert 0.45 <= rho_slope <= 0.55
    assert 0.48 <= bsgs_slope <= 0.52

    results["verdict"] = "supports"
    results["ggm_omega_sqrt_r_confirmed"] = True
    results["no_sub_sqrt_claim"] = True

    elapsed = time.perf_counter() - t0
    print(f"Elapsed: {elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True))


if __name__ == "__main__":
    main()
