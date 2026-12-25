#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8649:
Complex multiplication Hilbert class polynomial H_{-D}(x) = x - j_D roots mod p
generate j-invariants with exact CM Frobenius trace |p + 1 - |E(F_p)|| = |t|
where 4*p = t^2 + D*y^2 is solved by Cornacchia's algorithm.
Covers all 7 non-trivial class-number-1 discriminants D in {7,8,11,19,43,67,163}
(first 5 splitting primes p > 1000 each -> 35 CM curves), plus quadratic-twist
opposite-sign trace cross-check and unreduced [N]P = O group-law verification.
"""
import json
import math
import random

# The 7 non-trivial class-number-1 discriminants D and exact integer j-invariants j_{-D}
CM_DISCRIMINANTS = (
    (7, -3375),
    (8, 8000),
    (11, -32768),
    (19, -884736),
    (43, -884736000),
    (67, -147197952000),
    (163, -262537412640768000),
)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def tonelli_shanks(n: int, p: int):
    """Return x in [0, p-1] with x^2 = n (mod p), or None if n is a non-residue."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2i = (t * t) % p
        while t2i != 1:
            t2i = (t2i * t2i) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_4p(p: int, D: int):
    """Solve 4*p = t^2 + D*y^2 in positive integers (t, y) via Cornacchia's algorithm.
    Returns (t, y) or None if no solution exists.
    """
    neg_d = (-D) % p
    if pow(neg_d, (p - 1) // 2, p) != 1:
        return None
    x0 = tonelli_shanks(neg_d, p)
    if x0 is None:
        return None
    # Match parity of D so x0^2 = -D (mod 4*p)
    if (x0 & 1) != (D & 1):
        x0 = p - x0
    assert (x0 * x0 + D) % (4 * p) == 0
    a = 2 * p
    b = x0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    if rem <= 0 or rem % D != 0:
        return None
    q = rem // D
    y = math.isqrt(q)
    if y * y != q:
        return None
    assert b * b + D * y * y == 4 * p
    return (b, y)


def count_points_exact(p: int, a: int, b: int) -> int:
    """Exact group order |E(F_p)| = p + 1 + sum_{x=0}^{p-1} (x^3 + a*x + b / p)."""
    # Build exact quadratic character table in O(p)
    chi = [-1] * p
    chi[0] = 0
    for k in range(1, (p + 1) // 2):
        chi[(k * k) % p] = 1
    s = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        s += chi[rhs]
    return p + 1 + s


def ec_add(p1, p2, a: int, p: int):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, a: int, p: int):
    """Exact unreduced binary double-and-add (no modular reduction on k)."""
    res = None
    addend = pt
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        n >>= 1
    return res


def find_point(p: int, a: int, b: int, rng: random.Random):
    for _ in range(200):
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            return (x, y)
    return None


def main() -> None:
    violations = 0
    rng = random.Random(20268649)

    total_curves = 0
    cornacchia_ok = 0
    j_inv_ok = 0
    nonsingular_ok = 0
    trace_match_ok = 0
    twist_opposite_trace_ok = 0
    group_order_annihilation_ok = 0

    per_d_summary = {}

    for D, j_val in CM_DISCRIMINANTS:
        primes_found = []
        cand = 1001
        while len(primes_found) < 5:
            if is_prime(cand):
                sol = cornacchia_4p(cand, D)
                if sol is not None:
                    primes_found.append((cand, sol[0], sol[1]))
            cand += 2

        d_matches = 0
        for p, t, y in primes_found:
            total_curves += 1
            if t * t + D * y * y == 4 * p and t >= 0 and y >= 1:
                cornacchia_ok += 1
            else:
                violations += 1

            j_mod = j_val % p
            denom = (1728 - j_mod) % p
            if j_mod == 0 or denom == 0:
                violations += 1
                continue

            c = (j_mod * pow(denom, p - 2, p)) % p
            a = (3 * c) % p
            b = (2 * c) % p

            # Verify nonsingularity and exact j-invariant j(E) == j_D (mod p)
            disc_inner = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
            if disc_inner != 0:
                nonsingular_ok += 1
            else:
                violations += 1
                continue

            j_computed = (1728 * 4 * pow(a, 3, p) * pow(disc_inner, p - 2, p)) % p
            if j_computed == j_mod:
                j_inv_ok += 1
            else:
                violations += 1

            # Exact point count
            order_e = count_points_exact(p, a, b)
            trace_e = p + 1 - order_e
            if abs(trace_e) == t:
                trace_match_ok += 1
                d_matches += 1
            else:
                violations += 1

            # Verify quadratic twist E': y^2 = x^3 + a*d^2*x + b*d^3 has exact opposite trace
            d_nr = 2
            while pow(d_nr, (p - 1) // 2, p) != p - 1:
                d_nr += 1
            a_tw = (a * d_nr * d_nr) % p
            b_tw = (b * d_nr * d_nr * d_nr) % p
            order_tw = count_points_exact(p, a_tw, b_tw)
            trace_tw = p + 1 - order_tw
            if trace_tw == -trace_e and {trace_e, trace_tw} == {t, -t}:
                twist_opposite_trace_ok += 1
            else:
                violations += 1

            # Unreduced group-order annihilation check [|E(F_p)|]P = O on 3 random points
            pts_ok = True
            for _ in range(3):
                pt = find_point(p, a, b, rng)
                if pt is None or ec_mul_unreduced(order_e, pt, a, p) is not None:
                    pts_ok = False
                    break
            if pts_ok:
                group_order_annihilation_ok += 1
            else:
                violations += 1

        per_d_summary[D] = (d_matches, primes_found[0][0], primes_found[-1][0])

    res = {
        "cornacchia_ok": cornacchia_ok,
        "d11_first_p": per_d_summary[11][1],
        "d11_last_p": per_d_summary[11][2],
        "d11_matches": per_d_summary[11][0],
        "d163_first_p": per_d_summary[163][1],
        "d163_last_p": per_d_summary[163][2],
        "d163_matches": per_d_summary[163][0],
        "d19_first_p": per_d_summary[19][1],
        "d19_last_p": per_d_summary[19][2],
        "d19_matches": per_d_summary[19][0],
        "d43_first_p": per_d_summary[43][1],
        "d43_last_p": per_d_summary[43][2],
        "d43_matches": per_d_summary[43][0],
        "d67_first_p": per_d_summary[67][1],
        "d67_last_p": per_d_summary[67][2],
        "d67_matches": per_d_summary[67][0],
        "d7_first_p": per_d_summary[7][1],
        "d7_last_p": per_d_summary[7][2],
        "d7_matches": per_d_summary[7][0],
        "d8_first_p": per_d_summary[8][1],
        "d8_last_p": per_d_summary[8][2],
        "d8_matches": per_d_summary[8][0],
        "discriminants_tested": len(CM_DISCRIMINANTS),
        "group_order_annihilation_ok": group_order_annihilation_ok,
        "j_inv_ok": j_inv_ok,
        "nonsingular_ok": nonsingular_ok,
        "total_curves": total_curves,
        "trace_match_ok": trace_match_ok,
        "twist_opposite_trace_ok": twist_opposite_trace_ok,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
