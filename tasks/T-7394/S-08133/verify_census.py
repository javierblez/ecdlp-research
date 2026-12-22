#!/usr/bin/env python3
"""T-7394 pure-stdlib supersingular Legendre density census.

For the first 50 odd primes p >= 5 (p in [5,233]) plus the first 10 primes in
[1009,1061] (60 primes total), with H_p(lambda) = sum_{k=0}^m C(m,k)^2 lambda^k
and m=(p-1)/2:
  1. verify gcd(H_p, H_p') = 1 in F_p[lambda] and count exact F_p-rational
     roots S(p) = #{lambda in F_p minus {0,1}: H_p(lambda)=0 mod p};
  2. verify S(p)=0 for every p == 1 (mod 4) (2-torsion parity obstruction);
  3. for every root lambda, directly count points on the Legendre curve
     E_lambda: y^2 = x(x-1)(x-lambda) and confirm #E_lambda(F_p) = p+1
     (trace 0), across the first 30 primes (and report all 60);
  4. verify S(p) <= (p-1)/2 on 60/60 primes and pooled density
     sum S(p) / sum(p-2) < 0.05 on the ten primes in [1009,1061].
Prints one final-line JSON object with ok=true and no sub-sqrt ECDLP claim.
"""
import json

FIRST_50 = [
    5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
    151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
    229, 233, 239,
]
LAST_10 = [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061]
PRIMES = FIRST_50 + LAST_10


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1 if d == 2 else 2
    return True


assert len(FIRST_50) == 50 and FIRST_50[0] == 5 and FIRST_50[-1] == 239
assert is_prime(239) and is_prime(241) and len(LAST_10) == 10
assert all(is_prime(p) for p in PRIMES)


def poly_trim(a, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_eval(a, x, p):
    r = 0
    for c in reversed(a):
        r = (r * x + c) % p
    return r


def poly_deriv(a, p):
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))], p)


def poly_mod(a, b, p):
    a = poly_trim(a[:], p)
    b = poly_trim(b[:], p)
    assert b
    inv = pow(b[-1], p - 2, p)
    while len(a) >= len(b):
        shift = len(a) - len(b)
        f = a[-1] * inv % p
        for j in range(len(b)):
            a[shift + j] = (a[shift + j] - f * b[j]) % p
        a = poly_trim(a, p)
    return a


def poly_gcd(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        a, b = b, poly_mod(a, b, p)
    if a:
        inv = pow(a[-1], p - 2, p)
        a = [x * inv % p for x in a]
    return a


def H_coeffs(p):
    m = (p - 1) // 2
    coeff = []
    c = 1  # C(m, k) mod p at k=0
    for k in range(m + 1):
        coeff.append(c * c % p)
        if k < m:
            c = c * (m - k) % p * pow(k + 1, p - 2, p) % p
    return coeff


def pol_roots_fp(coeff, p):
    return [x for x in range(2, p) if poly_eval(coeff, x, p) == 0]


def count_curve_points(lam, p):
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * (x - 1) % p) * ((x - lam) % p) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def main():
    rows = []
    gcd_ok = 0
    roots_total = 0
    parity_primes = 0
    parity_ok = 0
    root_bound_ok = 0
    direct_first30 = 0
    direct_first30_ok = 0
    direct_all = 0
    direct_all_ok = 0
    boundary0_ok = 0
    boundary1_ok = 0
    simple_roots_ok = 0
    simple_roots_total = 0
    for idx, p in enumerate(PRIMES):
        coeff = H_coeffs(p)
        deriv = poly_deriv(coeff, p)
        g = poly_gcd(coeff, deriv, p)
        g_is_one = (g == [1])
        if g_is_one:
            gcd_ok += 1
        roots = pol_roots_fp(coeff, p)
        S = len(roots)
        roots_total += S
        simple = all(poly_eval(deriv, x, p) != 0 for x in roots)
        simple_roots_total += S
        if simple:
            simple_roots_ok += 1
        h0 = poly_eval(coeff, 0, p)
        h1 = poly_eval(coeff, 1, p)
        ok0 = (h0 == 1)
        ok1 = (h1 == (p - 1 if ((p - 1) // 2) % 2 else 1))
        boundary0_ok += int(ok0)
        boundary1_ok += int(ok1)
        # Direct point counts for every root (all 60 primes).
        trace0_ok = True
        for lam in roots:
            cnt = count_curve_points(lam, p)
            direct_all += 1
            if cnt == p + 1:
                direct_all_ok += 1
            else:
                trace0_ok = False
            if idx < 30:
                direct_first30 += 1
                if cnt == p + 1:
                    direct_first30_ok += 1
        if p % 4 == 1:
            parity_primes += 1
            if S == 0:
                parity_ok += 1
        bound_ok = (S <= (p - 1) // 2)
        if bound_ok:
            root_bound_ok += 1
        rows.append({
            "p": p, "p_mod_4": p % 4, "in_first30": idx < 30,
            "in_last10": p in LAST_10, "S": S,
            "gcd_is_one": g_is_one, "roots_simple": simple,
            "H0_ok": ok0, "H1_ok": ok1,
            "trace0_ok": trace0_ok, "root_bound_ok": bound_ok,
        })

    pool_rows = [r for r in rows if r["p"] in LAST_10]
    assert len(pool_rows) == 10
    pool_num = sum(r["S"] for r in pool_rows)
    pool_den = sum(r["p"] - 2 for r in pool_rows)
    density = pool_num / pool_den
    pooled_ok = (pool_num * 20 < pool_den)  # density < 0.05

    first30_rows = rows[:30]
    first30_ok = all(r["trace0_ok"] for r in first30_rows)
    all_ok = (
        gcd_ok == len(PRIMES)
        and boundary0_ok == len(PRIMES)
        and boundary1_ok == len(PRIMES)
        and parity_ok == parity_primes
        and root_bound_ok == len(PRIMES)
        and first30_ok
        and direct_all_ok == direct_all
        and all(r["roots_simple"] for r in rows)
        and pooled_ok
    )
    result = {
        "ok": all_ok,
        "task": "T-7394",
        "no_sub_sqrt_claim": True,
        "prime_count": len(PRIMES),
        "primes": PRIMES,
        "gcd_H_Hprime_one_count": gcd_ok,
        "gcd_H_Hprime_all_one": gcd_ok == len(PRIMES),
        "boundary_H0_eq_1_count": boundary0_ok,
        "boundary_H1_eq_sign_count": boundary1_ok,
        "roots_total": roots_total,
        "all_roots_simple": all(r["roots_simple"] for r in rows),
        "parity_mod4_1_prime_count": parity_primes,
        "parity_mod4_1_S_zero_count": parity_ok,
        "parity_obstruction_ok": parity_ok == parity_primes,
        "root_bound_count": root_bound_ok,
        "root_bound_all_ok": root_bound_ok == len(PRIMES),
        "direct_point_count_first30_roots": direct_first30,
        "direct_point_count_first30_trace0_ok": direct_first30_ok,
        "direct_point_count_first30_all_ok": first30_ok,
        "direct_point_count_all60_roots": direct_all,
        "direct_point_count_all60_trace0_ok": direct_all_ok,
        "direct_point_count_all60_all_ok": direct_all_ok == direct_all,
        "pooled_primes": LAST_10,
        "pooled_S_sum": pool_num,
        "pooled_denominator_sum_p_minus_2": pool_den,
        "pooled_density": density,
        "pooled_density_lt_0_05": pooled_ok,
        "rows": rows,
    }
    print(json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
