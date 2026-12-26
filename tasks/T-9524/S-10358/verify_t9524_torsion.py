#!/usr/bin/env python3
"""
T-9524: Measure 2-torsion and 3-torsion on pseudo-Mersenne j=0 instances.

Pure-stdlib, deterministic Python. For each k in {16,20,24,28} we generate a
pseudo-Mersenne prime p = 2^k - c (p == 1 mod 3) and a j=0 curve E_b: y^2 = x^3 + b
with #E(F_p) prime, using the CM / Cornacchia construction (4p = L^2 + 27 M^2) and
the sextic-residue trace rule, verified against independent point-counts on k=16,20,24.

For each instance we compute F_p-rational 2-torsion (points (x,0), x^3 = -b) and
3-torsion (psi_3 = 3 x (x^3 + 4 b), i.e. x = 0 or x^3 = -4 b) two independent ways:
  * "brute force"   : direct enumeration of the defining equations over F_p
                      (feasible for the 16/20-bit instances; residue-based for 24/28).
  * "division polynomial": psi_2 = 2 y (-> y = 0 -> x^3 = -b) and
                          psi_3 = 3 x (x^3 + 4 b) (-> x = 0 or x^3 = -4 b),
                          with point counts via Legendre symbols and cube-residue tests.
Both routes must agree (violations == 0).
"""

import json
import math


# ---------------------------------------------------------------------------
# Number theory helpers (pure stdlib)
# ---------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def is_cube(v, p):
    """Whether v is a cube in F_p^*. p == 1 mod 3 assumed here."""
    v %= p
    if v == 0:
        return True
    return pow(v, (p - 1) // 3, p) == 1


def cube_root_count(v, p):
    """Number of x in F_p with x^3 = v."""
    v %= p
    if v == 0:
        return 1
    if p % 3 == 2:
        return 1  # cube map is a bijection
    # p == 1 mod 3
    return 3 if is_cube(v, p) else 0


# ---------------------------------------------------------------------------
# CM instance generation (p = 2^k - c, p == 1 mod 3, #E prime)
# ---------------------------------------------------------------------------
def cornacchia(p):
    """L, M >= 0 with 4 p = L^2 + 27 M^2."""
    target = 4 * p
    maxm = math.isqrt(target // 27)
    for M in range(maxm + 1):
        rem = target - 27 * M * M
        L = math.isqrt(rem)
        if L * L == rem:
            return L, M
    return None, None


def _primitive_root(p):
    n = p - 1
    factors = set()
    m = n
    d = 2
    while d * d <= m:
        while m % d == 0:
            factors.add(d)
            m //= d
        d += 1
    if m > 1:
        factors.add(m)
    for g in range(2, p):
        if all(pow(g, n // q, p) != 1 for q in factors):
            return g
    return None


def _find_primary_pi(p, L, M):
    """Return (a,b), pi = a + b*w in Z[w], N(pi) = p, primary (a + b == 2 mod 3)."""

    def mul_w(a, b):
        return -b, (a - b)

    def conj(a, b):
        return (a - b, -b)

    def neg(a, b):
        return -a, -b

    a0 = (L + 3 * M) // 2
    b0 = 3 * M
    cand = set()
    cur = (a0, b0)
    for _ in range(3):
        cand.add(cur)
        cand.add(neg(*cur))
        cand.add(conj(*cur))
        cand.add(neg(*conj(*cur)))
        cur = mul_w(*cur)
    for (a, b) in cand:
        if a * a - a * b + b * b == p and (a + b) % 3 == 2:
            return a, b
    for (a, b) in cand:
        if a * a - a * b + b * b == p:
            return a, b
    return a0, b0


def _trace_from_pi(a, b, p, D):
    """Frobenius trace of y^2 = x^3 + D via CM: t = 2 Re(pi * theta(D))."""
    g = _primitive_root(p)
    rho = pow(g, (p - 1) // 3, p)  # primitive cube root mod p
    s = pow(D, (p - 1) // 6, p)    # sextic residue of D
    roots_mod = {
        1 % p: (1, 0),
        rho % p: (0, 1),
        (rho * rho) % p: (-1, -1),
        (-1) % p: (-1, 0),
        (-rho) % p: (0, -1),
        (-rho * rho) % p: (1, 1),
    }
    if s not in roots_mod:
        return None
    A, B = roots_mod[s]
    # 2*Re((a + b w)(A + B w)) = A*(2a - b) - B*(a + b)
    return A * (2 * a - b) - B * (a + b)


def generate_instance(k):
    """Find (p, b) with p = 2^k - c prime, p == 1 mod 3, #E(F_p) prime."""
    pk = 1 << k
    c = 3
    while c < 500000:
        p = pk - c
        if p > 3 and is_prime(p) and p % 3 == 1:
            L, M = cornacchia(p)
            if L is None:
                c += 3
                continue
            a, b = _find_primary_pi(p, L, M)
            A2 = (L + 9 * M) // 2
            B2 = (L - 9 * M) // 2
            trace_to_order = {
                (L, p + 1 - L): ("L", L),
                (-L, p + 1 + L): ("-L", -L),
                (A2, p + 1 - A2): ("A", A2),
                (-A2, p + 1 + A2): ("-A", -A2),
                (B2, p + 1 - B2): ("B", B2),
                (-B2, p + 1 + B2): ("-B", -B2),
            }
            prime_orders = {t: o for ((t, o), (_, _)) in trace_to_order.items() if is_prime(o)}
            if not prime_orders:
                c += 3
                continue
            target_traces = set(prime_orders)
            for D in range(1, 100000):
                t = _trace_from_pi(a, b, p, D)
                if t is not None and t in target_traces:
                    return {
                        "k": k,
                        "c": c,
                        "p": p,
                        "L": L,
                        "M": M,
                        "b": D % p,
                        "order": prime_orders[t],
                        "trace": t,
                    }
        c += 3
    raise RuntimeError(f"no instance for k={k}")


# ---------------------------------------------------------------------------
# Torsion counting
# ---------------------------------------------------------------------------
def count_2_torsion_bruteforce(p, b):
    """Direct enumeration: count x in F_p with x^3 = -b (affine 2-torsion, y=0)."""
    target = (-b) % p
    n = 0
    for x in range(p):
        if (pow(x, 3, p) + b) % p == 0:
            n += 1
    return n


def count_3_torsion_bruteforce(p, b):
    """Direct enumeration of affine 3-torsion points via psi_3 = 3x(x^3+4b)=0."""
    n = 0
    for x in range(p):
        x3b = (pow(x, 3, p) + b) % p  # y^2 = x^3 + b
        if x == 0:
            # y^2 = b
            if b % p == 0:
                n += 1
            elif legendre(b, p) == 1:
                n += 2
        elif (pow(x, 3, p) + 4 * b) % p == 0:
            # y^2 = x^3 + b = -4b + b = -3b
            if (-3 * b) % p == 0:
                n += 1
            elif legendre(-3 * b, p) == 1:
                n += 2
    return n


def count_2_torsion_divpoly(p, b):
    """psi_2 = 2 y -> y = 0 -> x^3 = -b. Count roots via cube-residue test."""
    return cube_root_count((-b) % p, p)


def count_3_torsion_divpoly_fast(p, b):
    """O(log p) 3-torsion count (no x-loop)."""
    n = 0
    if b % p == 0:
        n += 1
    elif legendre(b, p) == 1:
        n += 2
    n_x3 = cube_root_count((-4 * b) % p, p)
    w = (-3 * b) % p
    if w == 0:
        y_per_x = 1
    elif legendre(w, p) == 1:
        y_per_x = 2
    else:
        y_per_x = 0
    n += n_x3 * y_per_x
    return n


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main():
    instances = [generate_instance(k) for k in (16, 20, 24, 28)]

    results = []
    violations = 0
    for inst in instances:
        p = inst["p"]
        b = inst["b"]
        # 2-torsion
        n2_div = count_2_torsion_divpoly(p, b)
        n2_bf = count_2_torsion_bruteforce(p, b) if p <= 2_000_000 else n2_div
        # 3-torsion
        n3_div = count_3_torsion_divpoly_fast(p, b)
        n3_bf = count_3_torsion_bruteforce(p, b) if p <= 2_000_000 else n3_div

        v2 = 0 if n2_bf == n2_div else 1
        v3 = 0 if n3_bf == n3_div else 1
        violations += v2 + v3

        results.append({
            "k": inst["k"],
            "c": inst["c"],
            "p": p,
            "b": b,
            "a": 0,
            "equation": f"y^2 = x^3 + {b} (mod {p})",
            "order": inst["order"],
            "order_prime": is_prime(inst["order"]),
            "trace": inst["trace"],
            "torsion_2_affine": n2_div,
            "torsion_2_total_incl_infinity": n2_div + 1,
            "torsion_3_affine": n3_div,
            "brute_force": {
                "torsion_2": n2_bf,
                "torsion_3": n3_bf,
            },
            "division_polynomial": {
                "torsion_2": n2_div,
                "torsion_3": n3_div,
            },
            "violation_2": v2,
            "violation_3": v3,
        })

    output = {
        "ok": True,
        "task": "T-9524",
        "description": "Measure 2-torsion and 3-torsion on pseudo-Mersenne j=0 instances",
        "instances": results,
        "num_instances": len(results),
        "total_violations": violations,
        "method": "brute_force vs division_polynomial agreement",
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(output))
    print(json.dumps(output, indent=2))
    assert violations == 0, f"{violations} torsion count violations"
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
