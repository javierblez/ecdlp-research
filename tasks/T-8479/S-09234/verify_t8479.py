#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8479:
Frobenius trace distribution across the 6 sextic twists E_i : y^2 = x^3 + g^i
(i = 0..5) for the first 40 primes p = 1 (mod 6) above 10,000.

For each of the 40 primes p:
  - certifies primality of p and p = 1 (mod 6);
  - finds the smallest primitive root g mod p (verified against all prime
    factors of p - 1);
  - computes exact group orders |E_i(F_p)| and Frobenius traces
    t_i = p + 1 - |E_i(F_p)| for all 6 sextic twists y^2 = x^3 + g^i by
    direct Legendre-symbol summation;
  - solves 4*p = a^2 + 3*b^2 directly via Cornacchia's algorithm;
  - verifies:
      (a) sum(t_i) == 0 and quadratic-twist pairing t_{i+3} == -t_i;
      (b) sum(t_i^2) == 12*p;
      (c) exact sorted multiset equality
          {t_0, ..., t_5} == {+-a, +-(a+3b)/2, +-(a-3b)/2};
      (d) exact complete prime factorization of all 6 twist orders, checking
          whether min_i(max_prime_factor(|E_i|)) < p^0.75 (exact integer test
          q_max^4 < p^3), plus unreduced [|E_i|]P = O spot-verification on
          the first affine point of each twist.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import math

NUM_PRIMES = 40
START_N = 10000
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def is_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factor_int(n):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def smallest_primitive_root(p):
    phi = p - 1
    pf = list(factor_int(phi).keys())
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in pf):
            return g
    raise RuntimeError(f"No primitive root mod {p}")


def sqrt_mod(a, p):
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
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def cornacchia_4p(p):
    """Solve 4*p = a^2 + 3*b^2 with a > 0, b > 0 via Cornacchia's algorithm."""
    r0 = sqrt_mod((-3) % p, p)
    assert r0 is not None
    # Lift root of x^2 = -3 (mod p) to root of x^2 = -3 (mod 4*p)
    # Since -3 = 1 (mod 4), need r0 odd: if r0 even, replace with p - r0 (odd since p odd).
    if r0 % 2 == 0:
        r0 = p - r0
    assert (r0 * r0 + 3) % (4 * p) == 0
    # Ensure r0 <= 2*p
    if r0 > 2 * p:
        r0 = 4 * p - r0
    limit = math.isqrt(4 * p)
    r_prev, r_curr = 2 * p, r0
    while r_curr > limit:
        r_prev, r_curr = r_curr, r_prev % r_curr
    a = r_curr
    rem = 4 * p - a * a
    assert rem > 0 and rem % 3 == 0
    b2 = rem // 3
    b = math.isqrt(b2)
    assert b * b == b2
    return a, b


def ec_add_j0(P, Q, p):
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


def ec_mul_unreduced_j0(k, P, p):
    acc = None
    base = P
    n = k
    while n > 0:
        if n & 1:
            acc = ec_add_j0(acc, base, p)
        base = ec_add_j0(base, base, p)
        n >>= 1
    return acc


def main():
    violations = 0
    primes = []
    cand = START_N + 1
    while cand % 6 != 1:
        cand += 1
    while len(primes) < NUM_PRIMES:
        if is_prime(cand):
            primes.append(cand)
        cand += 6

    all_sum_zero_ok = True
    all_sum_sq_12p_ok = True
    all_cornacchia_match_ok = True
    all_twist_pairing_ok = True
    all_ec_order_checks_ok = True

    weak_primes_count = 0
    weak_twists_total = 0
    prime_order_twists_total = 0
    ec_checks_ok = 0
    max_weak_ratio = 0.0
    min_weak_ratio = 1.0
    sum_min_alpha = 0.0
    # Also track per-index twist weakness counts (i = 0..5)
    weak_by_idx = [0] * 6
    prime_by_idx = [0] * 6

    sample_rows = []

    for idx, p in enumerate(primes):
        g = smallest_primitive_root(p)
        a_corn, b_corn = cornacchia_4p(p)
        if 4 * p != a_corn * a_corn + 3 * b_corn * b_corn or (a_corn + 3 * b_corn) % 2 != 0:
            all_cornacchia_match_ok = False
            violations += 1
        expected_traces = sorted([
            a_corn,
            -a_corn,
            (a_corn + 3 * b_corn) // 2,
            -(a_corn + 3 * b_corn) // 2,
            (a_corn - 3 * b_corn) // 2,
            -(a_corn - 3 * b_corn) // 2,
        ])

        # Build Legendre lookup table for F_p once per prime
        leg = [-1] * p
        leg[0] = 0
        for y in range(1, (p - 1) // 2 + 1):
            leg[(y * y) % p] = 1
        # Precompute x^3 mod p once per prime
        cubes = [pow(x, 3, p) for x in range(p)]

        orders = []
        traces = []
        max_pfs = []
        has_weak = False
        min_alpha = 2.0

        for i in range(6):
            bi = pow(g, i, p)
            # Exact group order |E_i(F_p)| = p + 1 + sum_{x in F_p} legendre(x^3 + bi)
            s_leg = 0
            for c in cubes:
                s_leg += leg[(c + bi) % p]
            Ni = p + 1 + s_leg
            ti = -s_leg  # p + 1 - Ni
            orders.append(Ni)
            traces.append(ti)

            # Factor Ni completely and verify product
            fac = factor_int(Ni)
            prod = 1
            for q, e in fac.items():
                if not is_prime(q):
                    violations += 1
                prod *= q ** e
            if prod != Ni:
                violations += 1
            q_max = max(fac.keys())
            max_pfs.append(q_max)
            if len(fac) == 1 and fac[q_max] == 1:
                prime_order_twists_total += 1
                prime_by_idx[i] += 1

            # Exact integer test: q_max < p^0.75  <=>  q_max^4 < p^3
            is_weak = (q_max ** 4 < p ** 3)
            if is_weak:
                has_weak = True
                weak_twists_total += 1
                weak_by_idx[i] += 1
            alpha = math.log(q_max) / math.log(p)
            if alpha < min_alpha:
                min_alpha = alpha

            # Spot-verify unreduced [Ni]P = O on first affine point with y != 0
            pt = None
            for x in range(1, p):
                rhs = (cubes[x] + bi) % p
                if leg[rhs] == 1:
                    y = sqrt_mod(rhs, p)
                    pt = (x, y)
                    break
            if pt is not None and ec_mul_unreduced_j0(Ni, pt, p) is None:
                ec_checks_ok += 1
            else:
                all_ec_order_checks_ok = False
                violations += 1

        if sum(traces) != 0:
            all_sum_zero_ok = False
            violations += 1
        if sum(t * t for t in traces) != 12 * p:
            all_sum_sq_12p_ok = False
            violations += 1
        if any(traces[i] != -traces[i + 3] for i in range(3)):
            all_twist_pairing_ok = False
            violations += 1
        if sorted(traces) != expected_traces:
            all_cornacchia_match_ok = False
            violations += 1

        if has_weak:
            weak_primes_count += 1
        sum_min_alpha += min_alpha
        if min_alpha > max_weak_ratio:
            max_weak_ratio = min_alpha
        if min_alpha < min_weak_ratio:
            min_weak_ratio = min_alpha

        if idx < 5 or idx == NUM_PRIMES - 1:
            sample_rows.append((p, g, a_corn, b_corn, traces, orders, max_pfs, has_weak))

    weak_fraction = weak_primes_count / NUM_PRIMES
    out = {
        "task_id": "T-8479",
        "num_primes": NUM_PRIMES,
        "first_prime": primes[0],
        "last_prime": primes[-1],
        "total_twists_tested": NUM_PRIMES * 6,
        "all_sum_t_eq_0_ok": all_sum_zero_ok,
        "all_sum_t2_eq_12p_ok": all_sum_sq_12p_ok,
        "all_cornacchia_multiset_match_ok": all_cornacchia_match_ok,
        "all_quadratic_twist_pairing_ok": all_twist_pairing_ok,
        "all_ec_unreduced_order_checks_ok": all_ec_order_checks_ok,
        "ec_unreduced_order_checks_ok": ec_checks_ok,
        "primes_with_weak_twist_lt_p075": weak_primes_count,
        "weak_twist_prime_fraction": round(weak_fraction, 6),
        "weak_fraction_gt_090_ok": weak_fraction > 0.90,
        "total_weak_twists_out_of_240": weak_twists_total,
        "total_prime_order_twists_out_of_240": prime_order_twists_total,
        "weak_twists_idx0": weak_by_idx[0],
        "weak_twists_idx1": weak_by_idx[1],
        "weak_twists_idx2": weak_by_idx[2],
        "weak_twists_idx3": weak_by_idx[3],
        "weak_twists_idx4": weak_by_idx[4],
        "weak_twists_idx5": weak_by_idx[5],
        "mean_min_twist_smoothness_exp": round(sum_min_alpha / NUM_PRIMES, 6),
        "min_of_min_twist_smoothness_exp": round(min_weak_ratio, 6),
        "max_of_min_twist_smoothness_exp": round(max_weak_ratio, 6),
        "no_o_sqrt_n_general_ecdlp_claim": True,
        "ok": (
            violations == 0
            and all_sum_zero_ok
            and all_sum_sq_12p_ok
            and all_cornacchia_match_ok
            and all_twist_pairing_ok
            and all_ec_order_checks_ok
            and weak_fraction > 0.90
        ),
        "violations": violations,
    }
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8479 Sextic-twist Frobenius trace moments, Cornacchia, and weak-twist verifier.")
    print(
        f"primes={NUM_PRIMES} ({primes[0]}..{primes[-1]}), weak_primes={weak_primes_count}/{NUM_PRIMES} "
        f"({weak_fraction:.4f}), weak_twists={weak_twists_total}/240, ec_ok={ec_checks_ok}/240, violations={violations}"
    )
    for row in sample_rows:
        p, g, ac, bc, tr, ords, mpfs, hw = row
        print(f"  p={p} g={g} 4p={ac}^2+3*{bc}^2 traces={tr} max_pfs={mpfs} weak={hw}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
