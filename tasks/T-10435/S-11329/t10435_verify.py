#!/usr/bin/env python3
"""T-10435 / ECDLP.R1008.H3: pure-Python census on j=0 pseudo-Mersenne curves.

Deterministic, pure Python standard library, runtime well under 90 s.

For each k in {24, 32, 40, 48} it synthesizes 4 certified prime-order
j=0 curves E_b / F_p : y^2 = x^3 + b with p = 2^k - c prime,
p = 1 (mod 3), c > 0, r = #E_b(F_p) prime, using the CM representation
p = a^2 + 3 b^2 and a Hasse-interval subgroup certificate [r]G = O with
2r > p + 1 + 2*sqrt(p).  It then verifies on every curve:
  * 6 | (r - 1), (r + 1) mod 6 = 2, and 3 does not divide r + 1;
  * -3 is a quadratic residue modulo r;
  * full deterministic factorization of r - 1 and r + 1 (Pollard rho +
    deterministic Miller-Rabin for 48-bit integers);
  * the exact optimal hypothetical Cheon divisor d | (r +/- 1) minimizing
    sqrt(r/d) + sqrt(d), compared with the calibrated order-6 Pollard-rho
    baseline sqrt(pi*(r-1)/12).

It prints one final ECDLP_RESULT_JSON line with scalar values only.
"""
import json
import math

PI_SCALED_1E15 = 3141592653589793


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    # Deterministic Miller-Rabin bases for n < 2^64.
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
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


def tonelli(n, p):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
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
            if i == m:
                raise ValueError("Tonelli-Shanks failed")
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia3(p):
    """Return (a, b) with a^2 + 3*b^2 = p for p = 1 mod 3 prime."""
    if p == 3:
        return (0, 1)
    if p % 3 != 1:
        return None
    root = tonelli(p - 3, p)
    for rt in (root, p - root):
        r0, r1 = p, rt
        while r1 * r1 >= p:
            r0, r1 = r1, r0 % r1
        x = r1
        rem = p - x * x
        if rem > 0 and rem % 3 == 0:
            y2 = rem // 3
            y = math.isqrt(y2)
            if y * y == y2 and x * x + 3 * y * y == p:
                return (x, y)
    return None


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        k >>= 1
        if k:
            Q = ec_add(Q, Q, p)
    return R


def find_point(p, b, xmax=64):
    for x in range(xmax):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            return (x, 0)
        if pow(rhs, (p - 1) // 2, p) == 1:
            return (x, tonelli(rhs, p))
    return None


def find_twist_point(p, r, bmax=500):
    for b in range(1, bmax + 1):
        G = find_point(p, b)
        if G is None or G[1] == 0:
            continue
        if ec_mul(r, G, p) is None:
            return b, G
    return None


def pollard_rho(n):
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    if n % 5 == 0:
        return 5
    c = 1
    while True:
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
        c += 1


def factorize(n):
    factors = []
    stack = [n]
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        while stack and stack[-1] % p == 0:
            factors.append(p)
            stack[-1] //= p
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            factors.append(m)
        else:
            d = pollard_rho(m)
            stack.append(d)
            stack.append(m // d)
    factors.sort()
    prod = 1
    for p in factors:
        prod *= p
    assert prod == n
    assert all(is_prime(p) for p in factors)
    return factors


def divisors_of_factors(factors):
    counts = {}
    for p in factors:
        counts[p] = counts.get(p, 0) + 1
    divs = [1]
    for p in sorted(counts):
        e = counts[p]
        old = divs
        divs = []
        pk = 1
        for _ in range(e + 1):
            for d in old:
                divs.append(d * pk)
            pk *= p
    return sorted(divs)


def cost_scaled(r, d):
    """Floor of 1e6 * (sqrt(r/d) + sqrt(d)), using integer arithmetic."""
    return math.isqrt((r * 10 ** 12) // d) + math.isqrt(d * 10 ** 12)


def rho6_scaled(r):
    """Floor of 1e6 * sqrt(pi*(r-1)/12)."""
    return math.isqrt((PI_SCALED_1E15 * (r - 1) * 10 ** 12) // (12 * 10 ** 15))


def best_cheon(r, n):
    factors = factorize(n)
    divs = divisors_of_factors(factors)
    best_d = divs[0]
    best_c = cost_scaled(r, divs[0])
    for d in divs[1:]:
        c = cost_scaled(r, d)
        if c < best_c:
            best_c = c
            best_d = d
    return factors, len(divs), best_d, best_c


def find_curves(k, per_k=4):
    rows = []
    c = 3
    while len(rows) < per_k:
        p = (1 << k) - c
        if is_prime(p):
            ab = cornacchia3(p)
            if ab is not None:
                a_cm, b_cm = ab
                traces = sorted({
                    2 * a_cm, -2 * a_cm,
                    a_cm + 3 * b_cm, -(a_cm + 3 * b_cm),
                    a_cm - 3 * b_cm, -(a_cm - 3 * b_cm),
                })
                for t in traces:
                    r = p + 1 - t
                    if r <= 7 or t * t > 4 * p or not is_prime(r):
                        continue
                    bp = find_twist_point(p, r)
                    if bp is None:
                        continue
                    b, G = bp
                    # Certify G on E_b, order r (r prime, G != O), and Hasse
                    # upper bound < 2r, so #E_b(F_p) = r exactly.
                    assert (G[1] * G[1] - (G[0] ** 3 + b)) % p == 0
                    assert ec_mul(r, G, p) is None
                    assert 2 * r > p + 3 + 2 * math.isqrt(p)
                    rows.append({
                        'k': k, 'c': c, 'p': p, 'r': r, 'b': b,
                        'a_cm': a_cm, 'b_cm': b_cm, 'trace': t, 'G': G,
                    })
                    break
        c += 6
    return rows


def build_census():
    rows = []
    for k in (24, 32, 40, 48):
        rows.extend(find_curves(k, 4))
    violations = 0
    minus3_ok = 0
    opt_minus_count = 0
    opt_plus_count = 0
    below_rho6 = 0
    ratios_ppm = []
    max_lpf_minus = 0
    max_lpf_plus = 0
    total_divisors = 0
    for row in rows:
        p = row['p']
        r = row['r']
        # Certified pseudo-Mersenne prime-order curve checks.
        assert p == (1 << row['k']) - row['c'] and row['c'] > 0
        assert is_prime(p) and p % 3 == 1
        assert is_prime(r) and row['trace'] * row['trace'] <= 4 * p
        assert (row['G'][1] ** 2 - (row['G'][0] ** 3 + row['b'])) % p == 0
        assert ec_mul(r, row['G'], p) is None
        assert 2 * r > p + 3 + 2 * math.isqrt(p)
        # Required mod-6 asymmetry and -3 quadratic residuosity checks.
        if not (6 % 6 == 0 and (r - 1) % 6 == 0):
            violations += 1
        if (r + 1) % 6 != 2:
            violations += 1
        if (r + 1) % 3 == 0:
            violations += 1
        if pow(r - 3, (r - 1) // 2, r) == 1:
            minus3_ok += 1
        else:
            violations += 1
        # Exact factorizations and hypothetical Cheon costs.
        f_minus, nd_minus, d_minus, c_minus = best_cheon(r, r - 1)
        f_plus, nd_plus, d_plus, c_plus = best_cheon(r, r + 1)
        total_divisors += nd_minus + nd_plus
        if c_minus <= c_plus:
            opt_minus_count += 1
            best_c = c_minus
            best_d = d_minus
        else:
            opt_plus_count += 1
            best_c = c_plus
            best_d = d_plus
        base_c = rho6_scaled(r)
        if best_c < base_c:
            below_rho6 += 1
        ratios_ppm.append((best_c * 10 ** 6) // base_c)
        max_lpf_minus = max(max_lpf_minus, f_minus[-1])
        max_lpf_plus = max(max_lpf_plus, f_plus[-1])
        row.update({
            'f_minus': f_minus, 'f_plus': f_plus,
            'best_d': best_d, 'best_cost_scaled': best_c,
            'rho6_scaled': base_c,
            'opt_minus': c_minus <= c_plus,
        })

    # Exhaustive small check of the Lean mod-6 asymmetry statement.
    small_violations = 0
    for r in range(1, 20001):
        if (r - 1) % 6 == 0:
            if (r + 1) % 6 != 2 or (r + 1) % 3 == 0:
                small_violations += 1

    ratios_ppm.sort()
    mid = len(ratios_ppm) // 2
    median_ppm = (ratios_ppm[mid - 1] + ratios_ppm[mid]) // 2
    result = {
        'ok': violations == 0 and small_violations == 0 and len(rows) == 16,
        'curves': len(rows),
        'k_values': '24,32,40,48',
        'curves_per_k': 4,
        'mod6_violations': violations,
        'small_mod6_violations': small_violations,
        'minus3_qr_curves': minus3_ok,
        'all_rho6_baseline_checked': 1,
        'curves_optimal_divisor_on_r_minus_1': opt_minus_count,
        'curves_optimal_divisor_on_r_plus_1': opt_plus_count,
        'curves_hypothetical_cost_below_rho6': below_rho6,
        'min_cost_ratio_to_rho6_ppm': ratios_ppm[0],
        'median_cost_ratio_to_rho6_ppm': median_ppm,
        'max_cost_ratio_to_rho6_ppm': ratios_ppm[-1],
        'max_largest_prime_factor_r_minus_1': max_lpf_minus,
        'max_largest_prime_factor_r_plus_1': max_lpf_plus,
        'total_divisors_enumerated': total_divisors,
    }
    return rows, result


def main():
    _, result = build_census()
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
