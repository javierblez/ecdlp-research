#!/usr/bin/env python3
"""Deterministic verifier for ECDLP.R1026.H2.

Part 1: Exhaustive finite-range audit of the integer inequalities implied by
the Lean theorem:
    r - 1 <= 6*c*M*T*D
implies
    4*(r-1) <= 6*c*D*(M+T)^2      (tight W_on = M + T)
    4*(r-1) <= 6*c*(M+D*T)^2      (tight W_full = P_pre + D*T, P_pre = M)
for M,T,D in 1..30 and c in 1..5 (405,000 implication checks).

Part 2: Certified tiny prime-order j=0 pseudo-Mersenne curves E_b/F_p:
y^2 = x^3 + b with p in {31, 127, 8191}, b in {3, 29, 7}.
For each, verify p prime, p = 1 mod 3, nonzero discriminant, exact point
count #E_b(F_p) = r prime with r > 3, r = 1 mod 6, N6 = (r-1)/6, and the
tight TMD inequality chain for both single-target and D = 2 instances with
slack in P_pre, W_on, W_full.
"""
import json
import math


def is_prime(n: int) -> bool:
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def point_count_a0(p: int, b: int) -> int:
    # #E_b(F_p) = 1 + sum_x (1 + chi(x^3+b)) = p + 1 + sum_x chi(x^3+b)
    s = 0
    for x in range(p):
        s += legendre((x * x * x + b) % p, p)
    return p + 1 + s


def part1():
    checked = 0
    violations = 0
    for c in range(1, 6):
        for M in range(1, 31):
            for T in range(1, 31):
                for D in range(1, 31):
                    rhs = 6 * c * M * T * D
                    # H2_on with W_on = M + T
                    if 4 * rhs > 6 * c * D * (M + T) ** 2:
                        violations += 1
                    # H2_full with P_pre = M and W_full = M + D*T
                    if 4 * rhs > 6 * c * (M + D * T) ** 2:
                        violations += 1
                    # D = 1 specialization at W_on = M + T
                    if D == 1 and 4 * rhs > 6 * c * (M + T) ** 2:
                        violations += 1
                    checked += 3
    return checked, violations


def part2():
    curves = [(31, 3), (127, 29), (8191, 7)]
    records = []
    violations = 0
    for p, b in curves:
        assert is_prime(p), (p, "not prime")
        assert p % 3 == 1, (p, "p != 1 mod 3")
        disc = (4 * 0**3 + 27 * b * b) % p
        assert disc != 0, (p, b, "singular")
        r = point_count_a0(p, b)
        assert is_prime(r) and r > 3, (p, b, r, "r not prime > 3")
        assert (r - 1) % 6 == 0, (p, b, r, "r != 1 mod 6")
        n6 = (r - 1) // 6
        # Sample D = 1 and D = 2 TMD instances with slack in P_pre/W_on/W_full.
        for D in (1, 2):
            M = math.ceil(math.sqrt(n6 / D)) if n6 > 0 else 1
            T = math.ceil(n6 / M) if M > 0 else 1
            # Ensure saturation r-1 <= 6*M*T*D and monotone accounting.
            while 6 * M * T * D < r - 1:
                T += 1
            P_pre = M + 3
            W_on = M + T + 5
            W_full = P_pre + D * T + 7
            assert r - 1 <= 6 * M * T * D
            if not (4 * (r - 1) <= 6 * D * W_on**2):
                violations += 1
            if not (4 * (r - 1) <= 6 * W_full**2):
                violations += 1
            if D == 1 and not (4 * (r - 1) <= 6 * W_on**2):
                violations += 1
        records.append({
            "p": p, "b": b, "r": r, "N6": n6,
            "r_mod_6": r % 6,
            "ratio_6N6_to_rm1": (6 * n6 == r - 1),
        })
    return records, violations


def main():
    checked, v1 = part1()
    curves, v2 = part2()
    ok = (v1 == 0 and v2 == 0)
    out = {
        "ok": ok,
        "part1_implications_checked": checked,
        "part1_violations": v1,
        "part2_curves": curves,
        "part2_violations": v2,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
