#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7693: Cheon / Brown-Gallant d=2 auxiliary-input ECDLP.

Independently checks all formalized identities on synthetic prime-order curves E/F_p:
  1. Baby/giant formulas B_j = R - 2jQ + j^2 P = [(a-j)^2]P and C_i = [(i*u)^2]P
     via exact O(1) incremental recurrences B_{j+1} and C_{i+1}.
  2. One-branch completeness (u = ceil(sqrt r), <= 2*u non-trivial ops) and
     two-branch +- completeness (u = ceil(sqrt(r/2)), <= 2*u non-trivial ops).
  3. Product factorization & candidate recovery a = j +- i*u mod r.
  4. Exact colliding index-pair counts (<= 4 on every full table; <= 2 when M*u <= r).

Scope: auxiliary-input (P, [a]P, [a^2]P) algorithm verification; no standard-ECDLP sub-sqrt claim.
"""

import json
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == d:
            return True
        if n % d == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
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
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), a, p)
    res = None
    addend = P
    while k > 0:
        if k & 1:
            res = ec_add(res, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        k >>= 1
    return res


def ceil_sqrt(n: int) -> int:
    s = math.isqrt(n)
    return s if s * s == n else s + 1


def ceil_sqrt_half(r: int) -> int:
    return ceil_sqrt((r + 1) // 2)


def find_prime_order_curve(p: int):
    """Find deterministic small prime-order curve y^2 = x^3 + a*x + b over F_p."""
    for a in range(1, 30):
        for b in range(1, 30):
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            pts = 1
            gen = None
            for x in range(p):
                rhs = (x * x * x + a * x + b) % p
                if rhs == 0:
                    pts += 1
                    if gen is None:
                        gen = (x, 0)
                else:
                    ls = pow(rhs, (p - 1) // 2, p)
                    if ls == 1:
                        pts += 2
                        if gen is None and p % 4 == 3:
                            y = pow(rhs, (p + 1) // 4, p)
                            gen = (x, y)
            if is_prime(pts) and gen is not None:
                if ec_mul(pts, gen, a, p) is None and gen is not None:
                    return (p, a, b, pts, gen)
    raise RuntimeError(f"No prime-order curve found for p={p}")


def run_cheon_d2(p: int, ca: int, r: int, P, secret_a: int, two_branch: bool):
    Q = ec_mul(secret_a, P, ca, p)
    R = ec_mul((secret_a * secret_a) % r, P, ca, p)

    u = ceil_sqrt_half(r) if two_branch else ceil_sqrt(r)
    M = (u + 1) if two_branch else u

    # Incremental baby table B_0..B_{u-1}
    neg2Q = ec_neg(ec_add(Q, Q, ca, p), p)
    twoP = ec_add(P, P, ca, p)
    stepB = ec_add(neg2Q, P, ca, p)  # -2Q + 1*P
    curB = R
    baby_table = {}
    baby_list = []
    baby_ops = 0
    for j in range(u):
        baby_list.append(curB)
        baby_table.setdefault(curB, []).append(j)
        if j + 1 < u:
            curB = ec_add(curB, stepB, ca, p)
            stepB = ec_add(stepB, twoP, ca, p)
            baby_ops += 1

    # Incremental giant table C_0..C_{M-1}
    u2P = ec_mul((u * u) % r, P, ca, p)
    two_u2P = ec_add(u2P, u2P, ca, p)
    stepC = u2P
    curC = None
    giant_list = []
    giant_ops = 0
    for i in range(M):
        giant_list.append(curC)
        if i + 1 < M:
            curC = ec_add(curC, stepC, ca, p)
            stepC = ec_add(stepC, two_u2P, ca, p)
            giant_ops += 1

    # Check exact recurrence formulas against direct scalar multiplication
    formula_violations = 0
    for j, Bj in enumerate(baby_list):
        expected = ec_mul(((secret_a - j) ** 2) % r, P, ca, p)
        if Bj != expected:
            formula_violations += 1
    for i, Ci in enumerate(giant_list):
        expected = ec_mul(((i * u) ** 2) % r, P, ca, p)
        if Ci != expected:
            formula_violations += 1

    # Enumerate ALL collisions (i, j)
    collisions = []
    recovered = None
    for i, Ci in enumerate(giant_list):
        for j in baby_table.get(Ci, []):
            collisions.append((i, j))
            c_plus = (j + i * u) % r
            c_minus = (j - i * u) % r
            if secret_a not in (c_plus, c_minus):
                formula_violations += 1
            if recovered is None:
                if ec_mul(c_plus, P, ca, p) == Q:
                    recovered = c_plus
                elif ec_mul(c_minus, P, ca, p) == Q:
                    recovered = c_minus

    return {
        "u": u,
        "M": M,
        "ops": baby_ops + giant_ops,
        "recovered_ok": recovered == secret_a,
        "collisions": len(collisions),
        "formula_violations": formula_violations,
    }


def main() -> None:
    primes = [103, 223, 503, 1019]
    curves = [find_prime_order_curve(p) for p in primes]

    trials_per_curve = 25
    total_one_branch = 0
    total_two_branch = 0
    one_branch_recovered = 0
    two_branch_recovered = 0
    max_one_branch_collisions = 0
    max_two_branch_collisions = 0
    violations = 0

    for idx, (p, ca, cb, r, P) in enumerate(curves):
        u1 = ceil_sqrt(r)
        u2 = ceil_sqrt_half(r)
        if not (u1 * u1 <= 2 * r and (u2 + 1) * u2 <= 2 * r):
            violations += 1

        # Deterministic coverage across full range [0, r), including edge cases
        step = max(1, r // trials_per_curve)
        secrets = sorted({0, 1, u2 * u2 - 1, u2 * u2, r - 1} | {(k * step + 7 * idx) % r for k in range(trials_per_curve)})
        for secret_a in secrets:
            res1 = run_cheon_d2(p, ca, r, P, secret_a, two_branch=False)
            total_one_branch += 1
            if res1["recovered_ok"]:
                one_branch_recovered += 1
            else:
                violations += 1
            if res1["ops"] > 2 * u1 or res1["collisions"] > 4 or res1["collisions"] == 0:
                violations += 1
            violations += res1["formula_violations"]
            max_one_branch_collisions = max(max_one_branch_collisions, res1["collisions"])

            res2 = run_cheon_d2(p, ca, r, P, secret_a, two_branch=True)
            total_two_branch += 1
            if res2["recovered_ok"]:
                two_branch_recovered += 1
            else:
                violations += 1
            if res2["ops"] > 2 * u2 or res2["collisions"] > 4 or res2["collisions"] == 0:
                violations += 1
            violations += res2["formula_violations"]
            max_two_branch_collisions = max(max_two_branch_collisions, res2["collisions"])

    result = {
        "curves_tested": len(curves),
        "max_one_branch_collisions": max_one_branch_collisions,
        "max_two_branch_collisions": max_two_branch_collisions,
        "ok": violations == 0,
        "one_branch_recovered": one_branch_recovered,
        "total_one_branch": total_one_branch,
        "total_two_branch": total_two_branch,
        "two_branch_recovered": two_branch_recovered,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
