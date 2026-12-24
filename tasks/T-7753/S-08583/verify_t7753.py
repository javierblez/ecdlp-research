#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for ECDLP.R901J0.H2.

Computes exact rational G_n(u) for n = 1..40 for several rational b values and
checks exact degrees, leading coefficients, compression degree relation, and
the quadratic degree barrier.  Also computes the x-polynomial F_n(x) and
G_n(u) mod p independently for primes p = 41, 43, verifying the exact u=x^3
compression F_n(x) = x^(delta3 n) G_n(x^3), matching monomial counts, and
non-vanishing of G_n mod p for p > n (including p = 47).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
from fractions import Fraction
import json


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def add(a, b):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] += b[i]
    return trim(out)


def sub(a, b):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] -= b[i]
    return trim(out)


def mul(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return trim(out)


def power(a, k):
    res = [1]
    base = a
    while k:
        if k & 1:
            res = mul(res, base)
        k //= 2
        if k:
            base = mul(base, base)
    return res


def shift(a, k):
    return [0] * k + a


def scalar(c, a):
    return trim([c * x for x in a])


def delta3(n):
    return 1 if n % 3 == 0 else 0


def targetDegX(n):
    return (n * n - 1) // 2 if n % 2 == 1 else (n * n - 4) // 2


def targetDegU(n):
    return (targetDegX(n) - delta3(n)) // 3


def targetLC(n):
    return n if n % 2 == 1 else n // 2


def compute_G(N, b):
    G = {0: [], 1: [1], 2: [1], 3: [12 * b, 3], 4: [-16 * b * b, 40 * b, 2]}
    xb = [b, 1]

    def get(n):
        if n in G:
            return G[n]
        m = n // 2
        if n % 2 == 1:
            xb2 = power(xb, 2)
            if m % 2 == 0:
                A = mul(mul(scalar(16, mul(xb2, shift([1], delta3(m)))),
                            get(m + 2)), power(get(m), 3))
                B = mul(mul(shift([1], delta3(m + 1)), get(m - 1)),
                        power(get(m + 1), 3))
                val = sub(A, B)
            else:
                A = mul(mul(shift([1], delta3(m)), get(m + 2)),
                        power(get(m), 3))
                B = mul(mul(scalar(16, mul(xb2, shift([1], delta3(m + 1)))),
                            get(m - 1)), power(get(m + 1), 3))
                val = sub(A, B)
        else:
            A = mul(shift([1], delta3(m + 2)),
                    mul(get(m + 2), power(get(m - 1), 2)))
            B = mul(shift([1], delta3(m + 1)),
                    mul(get(m - 2), power(get(m + 1), 2)))
            val = mul(get(m), sub(A, B))
        G[n] = val
        return val

    for n in range(1, N + 1):
        get(n)
    return G


# ---------- modular polynomial arithmetic over F_p ----------

def mtrim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def msub(a, b, mod):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] -= b[i]
    return mtrim([x % mod for x in out])


def mmul(a, b, mod):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] = (out[i + j] + x * y) % mod
    return mtrim(out)


def mpower(a, k, mod):
    res = [1]
    base = a
    while k:
        if k & 1:
            res = mmul(res, base, mod)
        k //= 2
        if k:
            base = mmul(base, base, mod)
    return res


def mscalar(c, a, mod):
    c %= mod
    return mtrim([(c * x) % mod for x in a])


def mcube(a, mod):
    return mmul(mmul(a, a, mod), a, mod)


def compute_F_mod(N, bmod, mod):
    F = {0: [], 1: [1], 2: [1],
         3: mtrim([0, (12 * bmod) % mod, 0, 0, 3]),
         4: mtrim([(-16 * bmod * bmod) % mod, 0, 0, (40 * bmod) % mod,
                   0, 0, 2])}
    x3b = [bmod % mod, 0, 0, 1]
    x3b2 = mmul(x3b, x3b, mod)

    def get(n):
        if n in F:
            return F[n]
        m = n // 2
        if n % 2 == 1:
            if m % 2 == 0:
                A = mmul(mscalar(16, mmul(x3b2, get(m + 2), mod), mod),
                         mcube(get(m), mod), mod)
                B = mmul(get(m - 1), mcube(get(m + 1), mod), mod)
                val = msub(A, B, mod)
            else:
                A = mmul(get(m + 2), mcube(get(m), mod), mod)
                B = mmul(mmul(mscalar(16, x3b2, mod), get(m - 1), mod),
                         mcube(get(m + 1), mod), mod)
                val = msub(A, B, mod)
        else:
            A = mmul(get(m + 2), mpower(get(m - 1), 2, mod), mod)
            B = mmul(get(m - 2), mpower(get(m + 1), 2, mod), mod)
            val = mmul(get(m), msub(A, B, mod), mod)
        F[n] = val
        return val

    for n in range(1, N + 1):
        get(n)
    return F


def main():
    N = 40
    violations = 0

    exact_bs = [Fraction(0), Fraction(1), Fraction(1, 2), Fraction(-3, 5)]
    exact_degree_checks = 0
    exact_lc_checks = 0
    exact_barrier_checks = 0
    exact_compression_degree_checks = 0

    G_exact_one = None
    for b in exact_bs:
        G = compute_G(N, b)
        if b == 1:
            G_exact_one = G
        for n in range(1, N + 1):
            p = G[n]
            deg = len(p) - 1
            exact_degree_checks += 1
            if deg != targetDegU(n):
                violations += 1
            exact_lc_checks += 1
            if not p or p[-1] != targetLC(n):
                violations += 1
            exact_compression_degree_checks += 1
            if 3 * deg + delta3(n) != targetDegX(n):
                violations += 1
            exact_barrier_checks += 1
            if n * n > 6 * deg + 6:
                violations += 1

    mod_compression_checks = 0
    mod_monomial_checks = 0
    mod_x_degree_checks = 0
    mod_nonvanishing_checks = 0

    for mod in (41, 43):
        G = G_exact_one
        F = compute_F_mod(N, 1, mod)
        for n in range(1, N + 1):
            Gmod = mtrim([x % mod for x in G[n]])
            delta = delta3(n)
            lifted = [0] * (3 * (len(Gmod) - 1) + delta + 1) if Gmod else []
            if Gmod:
                for i, c in enumerate(Gmod):
                    if c:
                        lifted[3 * i + delta] = c
            lifted = mtrim(lifted)
            mod_compression_checks += 1
            if F[n] != lifted:
                violations += 1
            mod_monomial_checks += 1
            if sum(1 for c in F[n] if c) != sum(1 for c in Gmod if c):
                violations += 1
            mod_x_degree_checks += 1
            fdeg = len(F[n]) - 1 if F[n] else 0
            if fdeg != targetDegX(n):
                violations += 1

    for mod in (41, 43, 47):
        G = G_exact_one
        for n in range(1, N + 1):
            Gmod = mtrim([x % mod for x in G[n]])
            mod_nonvanishing_checks += 1
            if not Gmod:
                violations += 1
            if Gmod and Gmod[-1] % mod == 0:
                violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "n_max": N,
        "exact_rational_b_values_checked": len(exact_bs),
        "exact_degree_checks": exact_degree_checks,
        "exact_leading_coeff_checks": exact_lc_checks,
        "exact_compression_degree_checks": exact_compression_degree_checks,
        "exact_barrier_checks": exact_barrier_checks,
        "mod_compression_primes_checked": 2,
        "mod_compression_checks": mod_compression_checks,
        "mod_monomial_count_checks": mod_monomial_checks,
        "mod_x_degree_checks": mod_x_degree_checks,
        "mod_nonvanishing_primes_checked": 3,
        "mod_nonvanishing_checks": mod_nonvanishing_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_claim": True,
    }
    print("T-7753 H2 verifier: exact rational and mod-p G_n(u) for n=1..40.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
