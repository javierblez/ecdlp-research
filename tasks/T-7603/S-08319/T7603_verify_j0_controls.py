#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7603 j=0 CM Legendre invariance and y-parity involution."""
import json

SECP256K1_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F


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
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def nontrivial_cube_root(p: int) -> int:
    """For p == 1 mod 3, find beta != 1 with beta^3 == 1 mod p."""
    exp = (p - 1) // 3
    g = 2
    while True:
        beta = pow(g, exp, p)
        if beta != 1:
            assert pow(beta, 3, p) == 1
            assert beta != 1
            return beta
        g += 1


def deterministic_samples(p: int, count: int):
    """Deterministic nonzero/zero field samples without randomness."""
    vals = [0, 1, 2, 3, 5, 7, 11, 13, 17, 19, p - 1, p - 2]
    state = 0x7603_2026_1223
    while len(vals) < count:
        state = (1103515245 * state + 12345) & ((1 << 63) - 1)
        vals.append(state % p)
    return [v % p for v in vals[:count]]


def main() -> None:
    # First 20 primes p == 1 (mod 3), starting from p=7.
    primes = []
    n = 7
    while len(primes) < 20:
        if is_prime(n) and n % 3 == 1:
            primes.append(n)
        n += 1

    total_x_checks = 0
    total_y_checks = 0
    violations = 0
    per_prime = []

    def check_prime(p: int, exhaustive: bool):
        nonlocal total_x_checks, total_y_checks, violations
        beta = nontrivial_cube_root(p)
        if legendre(beta, p) != 1:
            violations += 1
        if exhaustive:
            xs = list(range(p))
            ys = list(range(1, p))
        else:
            xs = deterministic_samples(p, 64)
            ys = deterministic_samples(p, 64)
        for x in xs:
            total_x_checks += 1
            if legendre((beta * x) % p, p) != legendre(x, p):
                violations += 1
        for y in ys:
            if y % p == 0:
                continue
            total_y_checks += 1
            if (((-y) % p) % 2) + ((y % p) % 2) != 1:
                violations += 1
        per_prime.append({
            "p": p,
            "p_mod_3": p % 3,
            "beta": beta,
            "x_checks": len(xs),
            "y_checks": sum(1 for y in ys if y % p != 0),
        })

    # Small primes: exhaustive over all x and all nonzero y.
    for p in primes:
        check_prime(p, exhaustive=True)

    # secp256k1: sampled deterministic x/y checks with a nontrivial cube root.
    check_prime(SECP256K1_P, exhaustive=False)

    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "all_primes_p_1_mod_3": all(p % 3 == 1 for p in primes),
        "secp256k1_p_mod_3": SECP256K1_P % 3,
        "secp256k1_included": any(row["p"] == SECP256K1_P for row in per_prime),
        "beta_legendre_all_one": all(
            legendre(row["beta"], row["p"]) == 1 for row in per_prime
        ),
        "total_x_checks": total_x_checks,
        "total_y_checks": total_y_checks,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
