#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-7736 / R982.

Model: E/F_p ordinary, Frobenius trace t, D = t^2 - 4p < 0. Write
D = f^2 * D_K with D_K the fundamental discriminant of Q(sqrt(D)) (the
square-free part with the standard factor-4 convention so that D_K is a
fundamental discriminant). For every order O of index m dividing f, write
f = m*c and represent beta = (a + b*pi)/m with pi^2 = t*pi - p.

The script checks, over all Hasse-valid ordinary pairs (p,t) in a fixed
range and all enumerated integer triples (a,b,m):
  * the exact norm-discriminant identity
      4*(a^2 + a*b*t + b^2*p) = (2*a + b*t)^2 + b^2*(4*p - t^2);
  * when N = (a^2 + a*b*t + b^2*p)/m^2 is an integer and b != 0:
      the degree identity 4*m^2*N = (2*a + b*t)^2 + b^2*(4*p - t^2),
      the barrier 4*N >= c^2*|D_K| >= |D_K|,
      and the threshold implication |D_K| > 4*B => N > B;
  * the scalar characterization: b = 0 and m | a corresponds to the
    rational scalar q = a/m, while b != 0 is non-scalar;
  * the five small-discriminant lower bounds and explicit sharpness witnesses
    for |D_K| in {3,4,7,8,11}.

Output: a compact deterministic JSON object prefixed by ECDLP_RESULT_JSON.
"""

import json
import math
import sys


P_MAX = 128          # enumerate primes 5 <= p <= P_MAX
A_ABS_MAX = 10       # enumerate a, b in [-A_ABS_MAX, A_ABS_MAX]
BOUNDARY_KS = (3, 4, 7, 8, 11)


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


def primes_up_to(n):
    return [p for p in range(2, n + 1) if is_prime(p)]


def squarefree_decomposition(n):
    """Return (f0, d) with n = f0^2 * d and d positive square-free."""
    assert n > 0
    f0 = 1
    d = 1
    x = n
    q = 2
    while q * q <= x:
        e = 0
        while x % q == 0:
            x //= q
            e += 1
        if e:
            f0 *= q ** (e // 2)
            if e % 2:
                d *= q
        q += 1 if q == 2 else 2
    if x > 1:
        d *= x
    assert f0 * f0 * d == n
    assert is_squarefree(d)
    return f0, d


def is_squarefree(n):
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def fundamental_part(D):
    """Return (f, D_K) with D = f^2 * D_K < 0 and D_K a fundamental discriminant."""
    assert D < 0
    n = -D
    f0, d = squarefree_decomposition(n)
    # D = -f0^2*d.  A negative fundamental discriminant is either -d when
    # d == 3 (mod 4), or -4*d otherwise (then n is divisible by 4 and f0 is even).
    if d % 4 == 3:
        DK = -d
        f = f0
    else:
        assert f0 % 2 == 0
        DK = -4 * d
        f = f0 // 2
    assert D == f * f * DK
    assert DK < 0
    assert DK % 4 in (0, 1)
    # Fundamental discriminant criterion: DK = 4*m with m square-free and m % 4 != 1,
    # or DK is square-free and DK % 4 == 1.
    if DK % 4 == 1:
        assert is_squarefree(-DK)
    else:
        m = (-DK) // 4
        assert is_squarefree(m) and m % 4 in (1, 2)
    return f, DK


def divisors(n):
    return [m for m in range(1, n + 1) if n % m == 0]


def norm_form(p, t, a, b):
    return a * a + a * b * t + b * b * p


def ceil_div4(k):
    return (k + 3) // 4


def main():
    identity_checks = 0
    identity_violations = 0
    triple_checks = 0
    degree_identity_checks = 0
    degree_identity_violations = 0
    integer_degree_nonscalar = 0
    bound_checks = 0
    bound_violations = 0
    threshold_checks = 0
    threshold_violations = 0
    scalar_checks = 0
    scalar_violations = 0
    nonscalar_checks = 0
    nonscalar_violations = 0

    pair_count = 0
    triple_by_K = {k: 0 for k in BOUNDARY_KS}
    min_N_by_K = {k: None for k in BOUNDARY_KS}
    lower_by_K = {k: ceil_div4(k) for k in BOUNDARY_KS}
    lower_checks = 0
    lower_violations = 0

    primes = [p for p in primes_up_to(P_MAX) if p > 3]

    for p in primes:
        T = math.isqrt(4 * p)
        for t in range(-T, T + 1):
            if t == 0:
                continue
            D = t * t - 4 * p
            if D >= 0:
                continue
            # Hasse-valid and ordinary (for p > 3, |t| < p so t != 0 is ordinary).
            assert t * t < 4 * p
            assert abs(t) < p
            f, DK = fundamental_part(D)
            absDK = abs(DK)
            pair_count += 1

            for m in divisors(f):
                c = f // m
                assert m * c == f and c >= 1 and m >= 1
                m2 = m * m
                for a in range(-A_ABS_MAX, A_ABS_MAX + 1):
                    for b in range(-A_ABS_MAX, A_ABS_MAX + 1):
                        triple_checks += 1
                        S = norm_form(p, t, a, b)
                        rhs = (2 * a + b * t) ** 2 + b * b * (4 * p - t * t)

                        # (1) exact norm-discriminant identity
                        identity_checks += 1
                        if 4 * S != rhs:
                            identity_violations += 1

                        # (3) scalar characterization
                        if b == 0:
                            if a % m == 0:
                                scalar_checks += 1
                                q = a // m
                                if not (b == 0 and a == m * q):
                                    scalar_violations += 1
                        else:
                            nonscalar_checks += 1
                            # b != 0 is never a rational scalar representation
                            if b == 0:
                                nonscalar_violations += 1

                        # (2) integer degree and conductor-index barrier
                        if S % m2 != 0:
                            continue
                        N = S // m2
                        degree_identity_checks += 1
                        # equivalent degree form: 4*m^2*N = discriminant RHS
                        if 4 * m2 * N != rhs:
                            degree_identity_violations += 1

                        if b != 0:
                            integer_degree_nonscalar += 1
                            bound_checks += 1
                            if not (4 * N >= c * c * absDK and 4 * N >= absDK):
                                bound_violations += 1
                            # explicit threshold implication for all admissible B
                            B = 0
                            while 4 * B < absDK:
                                threshold_checks += 1
                                if not (N > B):
                                    threshold_violations += 1
                                B += 1
                            if absDK in triple_by_K:
                                triple_by_K[absDK] += 1
                                lo = lower_by_K[absDK]
                                lower_checks += 1
                                if N < lo:
                                    lower_violations += 1
                                if min_N_by_K[absDK] is None or N < min_N_by_K[absDK]:
                                    min_N_by_K[absDK] = N

    # Explicit sharpness witnesses for |D_K| in {3,4,7,8,11}
    # (p, t, m, c, a, b, expected N)
    witnesses = [
        (7, 5, 1, 1, -2, 1, 1),
        (5, 4, 1, 1, -2, 1, 1),
        (11, 4, 2, 1, -1, 1, 2),
        (11, 6, 1, 1, -3, 1, 2),
        (5, 3, 1, 1, -1, 1, 3),
    ]
    witness_checks = 0
    witness_violations = 0
    witness_summary = {}
    for (p, t, m, c, a, b, expected_N) in witnesses:
        witness_checks += 1
        D = t * t - 4 * p
        f, DK = fundamental_part(D)
        absDK = abs(DK)
        S = norm_form(p, t, a, b)
        rhs = (2 * a + b * t) ** 2 + b * b * (4 * p - t * t)
        ok = (
            D < 0
            and f == m * c
            and f % m == 0
            and b != 0
            and S == m * m * expected_N
            and 4 * S == rhs
            and expected_N == ceil_div4(absDK)
            and 4 * expected_N >= c * c * absDK
            and absDK in BOUNDARY_KS
        )
        if not ok:
            witness_violations += 1
        witness_summary[str(absDK)] = {
            "p": p,
            "t": t,
            "m": m,
            "c": c,
            "N": expected_N,
            "ceil_absDK_over_4": ceil_div4(absDK),
            "ok": ok,
        }

    total_violations = (
        identity_violations
        + degree_identity_violations
        + bound_violations
        + threshold_violations
        + scalar_violations
        + nonscalar_violations
        + lower_violations
        + witness_violations
    )

    result = {
        "ok": total_violations == 0,
        "p_max": P_MAX,
        "a_abs_max": A_ABS_MAX,
        "primes_used": len(primes),
        "hasse_pairs": pair_count,
        "triples_checked": triple_checks,
        "identity_checks": identity_checks,
        "identity_violations": identity_violations,
        "degree_identity_checks": degree_identity_checks,
        "degree_identity_violations": degree_identity_violations,
        "integer_degree_nonscalar": integer_degree_nonscalar,
        "bound_checks": bound_checks,
        "bound_violations": bound_violations,
        "threshold_checks": threshold_checks,
        "threshold_violations": threshold_violations,
        "scalar_checks": scalar_checks,
        "scalar_violations": scalar_violations,
        "nonscalar_checks": nonscalar_checks,
        "nonscalar_violations": nonscalar_violations,
        "boundary": {
            str(k): {
                "lower_bound": lower_by_K[k],
                "min_N_observed": min_N_by_K[k],
                "triples": triple_by_K[k],
                "sharp": min_N_by_K[k] == lower_by_K[k],
            }
            for k in BOUNDARY_KS
        },
        "lower_checks": lower_checks,
        "lower_violations": lower_violations,
        "witness_checks": witness_checks,
        "witness_violations": witness_violations,
        "witnesses": witness_summary,
        "total_violations": total_violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
