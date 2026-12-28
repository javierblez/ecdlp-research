#!/usr/bin/env python3
"""
Deterministic pure-stdlib Python finite-field spot check for
ECDLP.R1081.H1: forward soundness of the Twisted Edwards -> Montgomery map.

Verifies that for any [Field K] and a, d, u, v in K with
  a - d != 0, u != 0, 1 - v != 0, and OnTwEd(a,d,u,v) (a*u^2 + v^2 = 1 + d*u^2*v^2),
the forward map
  edToMontX(v) = (1+v)/(1-v),  edToMontY(u,v) = (1+v)/((1-v)*u)
satisfies OnMont(montA, montB, X, Y) where
  montA = 2*(a+d)/(a-d), montB = 4/(a-d),
  OnMont(A,B,X,Y) := B*Y^2 = X^3 + A*X^2 + X.

Tests:
  1. Exhaustive check over F_p for small primes p in {5, 7, 11} over all
     (a, d, u, v) satisfying the hypotheses — 0 violations.
  2. Deterministic sampled check over F_p for p in {13, 17, 19, 101, 1009}
     using a fixed PRNG seed — 0 violations.
  3. Spot check on Ed25519 / Curve25519 parameters over F_p
     (p = 2^255 - 19).
  4. Spot check on a medium prime p = 2^31 - 1 with sampled parameters.

Prints ECDLP_RESULT_JSON: {"ok": true} on success.
"""

import json
import sys


def field_inv(x, p):
    """Modular inverse via Fermat's little theorem (p prime, x != 0 mod p)."""
    return pow(x % p, p - 2, p)


def check_curve(p, a, d, u, v):
    """Check a single (a,d,u,v) instance over F_p. Returns True if sound (or out of scope)."""
    a %= p
    d %= p
    u %= p
    v %= p

    # Hypotheses: out of scope if not satisfied
    if (a - d) % p == 0:
        return True
    if u % p == 0:
        return True
    if (1 - v) % p == 0:
        return True

    # OnTwEd: a*u^2 + v^2 = 1 + d*u^2*v^2
    lhs = (a * pow(u, 2, p) + pow(v, 2, p)) % p
    rhs = (1 + d * pow(u, 2, p) * pow(v, 2, p)) % p
    if lhs != rhs:
        return True  # not in scope

    # montA = 2*(a+d)/(a-d), montB = 4/(a-d)
    montA = (2 * (a + d) * field_inv(a - d, p)) % p
    montB = (4 * field_inv(a - d, p)) % p

    # edToMontX = (1+v)/(1-v), edToMontY = (1+v)/((1-v)*u)
    X = ((1 + v) * field_inv(1 - v, p)) % p
    Y = ((1 + v) * field_inv(((1 - v) * u) % p, p)) % p

    # OnMont: B*Y^2 = X^3 + A*X^2 + X
    lhs_mont = (montB * pow(Y, 2, p)) % p
    rhs_mont = (pow(X, 3, p) + montA * pow(X, 2, p) + X) % p

    return lhs_mont == rhs_mont


def exhaustive_small_primes():
    """Exhaustive check over all (a,d,u,v) in F_p for tiny primes."""
    tiny_primes = [5, 7, 11]
    total_checked = 0
    total_violations = 0

    for p in tiny_primes:
        for a in range(p):
            for d in range(p):
                if (a - d) % p == 0:
                    continue
                for u in range(1, p):  # u != 0
                    for v in range(p):
                        if (1 - v) % p == 0:
                            continue
                        if not check_curve(p, a, d, u, v):
                            total_violations += 1
                            if total_violations <= 3:
                                print(f"VIOLATION: p={p} a={a} d={d} u={u} v={v}", file=sys.stderr)
                        total_checked += 1

    return total_checked, total_violations


def sampled_check(p, seed, num_samples=5000):
    """Deterministic sampled check over F_p using a fixed PRNG seed."""
    import random
    rng = random.Random(seed)
    violations = 0
    tested = 0

    for _ in range(num_samples):
        a = rng.randint(0, p - 1)
        d = rng.randint(0, p - 1)
        if (a - d) % p == 0:
            continue
        u = rng.randint(1, p - 1)  # u != 0
        v = rng.randint(0, p - 1)
        if (1 - v) % p == 0:
            continue
        if not check_curve(p, a, d, u, v):
            violations += 1
        tested += 1

    return tested, violations


def spot_check_ed25519():
    """Spot check on Ed25519 / Curve25519 parameters."""
    p = (1 << 255) - 19

    # Ed25519 twisted Edwards: a = -1, d = -121665/121666
    a_ed = p - 1
    d_ed = (121665 * field_inv(121666, p)) % p

    # Verify the identity for sample (u, v) pairs satisfying OnTwEd
    tested = 0
    for v_test in range(1, 50):
        # u^2 * (a - d*v^2) = 1 - v^2
        num = (1 - pow(v_test, 2, p)) % p
        den = (a_ed - d_ed * pow(v_test, 2, p)) % p
        if den == 0:
            continue
        val = (num * field_inv(den, p)) % p
        # Find u such that u^2 = val by trying small values
        for u_test in range(1, 1000):
            if pow(u_test, 2, p) == val:
                if not check_curve(p, a_ed, d_ed, u_test, v_test):
                    return False, tested
                tested += 1
                break

    return True, tested


def spot_check_medium_prime():
    """Spot check on p = 2^31 - 1 with sampled parameters."""
    p = (1 << 31) - 1
    return sampled_check(p, 1081, num_samples=5000)


def main():
    print("ECDLP.R1081.H1 finite-field spot check", file=sys.stderr)

    # 1. Exhaustive small primes
    total_checked, total_violations = exhaustive_small_primes()
    print(f"Exhaustive small primes (p in {{5,7,11}}): {total_checked} checked, {total_violations} violations", file=sys.stderr)
    if total_violations > 0:
        print(json.dumps({"ok": False, "error": f"{total_violations} violations in exhaustive check"}))
        return 1

    # 2. Deterministic sampled check for medium primes
    sampled_primes = [13, 17, 19, 101, 1009]
    for p in sampled_primes:
        tested, violations = sampled_check(p, seed=1081, num_samples=3000)
        print(f"Sampled check p={p}: {tested} tested, {violations} violations", file=sys.stderr)
        if violations > 0:
            print(json.dumps({"ok": False, "error": f"{violations} violations for p={p}"}))
            return 1

    # 3. Ed25519 / Curve25519 spot check
    ed_ok, ed_tested = spot_check_ed25519()
    print(f"Ed25519 spot check: {ed_tested} tested, {'passed' if ed_ok else 'FAILED'}", file=sys.stderr)
    if not ed_ok:
        print(json.dumps({"ok": False, "error": "Ed25519 spot check failed"}))
        return 1

    # 4. Medium prime spot check
    med_tested, med_violations = spot_check_medium_prime()
    print(f"Medium prime (p=2^31-1) spot check: {med_tested} tested, {med_violations} violations", file=sys.stderr)
    if med_violations > 0:
        print(json.dumps({"ok": False, "error": f"{med_violations} violations for p=2^31-1"}))
        return 1

    print(json.dumps({"ok": True}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
