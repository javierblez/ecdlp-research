#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11165 (ECDLP.R1036.H1).

Checks:
  1. exact integer algebraic identities underlying the three divisibility
     conclusions for many deterministic random integer tuples;
  2. modular congruence instances over primes r == 1 (mod 3) with a root
     lambda of lambda^2 + lambda + 1 == 0, all six eigenvalues
     eps in {+/-1, +/-lambda, +/-lambda^2}, constructed G6-orbit collision
     hypotheses, and constructed linear-relation/inverse hypotheses;
  3. small-prime j=0 CM curve sanity: existence of beta roots in F_p and
     invariance of y^2 = x^3 + b under phi(x,y) = (beta*x,y).

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import random


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def inv_mod(a, n):
    a %= n
    # Deterministic extended Euclidean algorithm.
    t, newt = 0, 1
    r, newr = n, a
    while newr != 0:
        q = r // newr
        t, newt = newt, t - q * newt
        r, newr = newr, r - q * newr
    if r != 1:
        raise ValueError("not invertible")
    return t % n


def check_integer_identities(rng):
    checks = 0
    violations = 0
    for _ in range(5000):
        lam = rng.randint(-10**6, 10**6)
        a0 = rng.randint(-10**6, 10**6)
        a1 = rng.randint(-10**6, 10**6)
        b0 = rng.randint(-10**6, 10**6)
        b1 = rng.randint(-10**6, 10**6)
        a0p = rng.randint(-10**6, 10**6)
        a1p = rng.randint(-10**6, 10**6)
        b0p = rng.randint(-10**6, 10**6)
        b1p = rng.randint(-10**6, 10**6)
        eps = rng.randint(-10**6, 10**6)
        n = rng.randint(-10**6, 10**6)
        A = rng.randint(-10**6, 10**6)
        B = rng.randint(-10**6, 10**6)
        Binv = rng.randint(-10**6, 10**6)

        # Identity (1): lambda^3 - 1 = (lambda - 1)(lambda^2+lambda+1).
        checks += 1
        if lam ** 3 - 1 != (lam - 1) * (lam ** 2 + lam + 1):
            violations += 1
        # Identity (2): collision expression = collapsed expression.
        lhs2 = ((a0 + a1 * lam) + (b0 + b1 * lam) * n -
                eps * ((a0p + a1p * lam) + (b0p + b1p * lam) * n))
        rhs2 = ((a0 + a1 * lam - eps * (a0p + a1p * lam)) +
                (b0 + b1 * lam - eps * (b0p + b1p * lam)) * n)
        checks += 1
        if lhs2 != rhs2:
            violations += 1
        # Identity (3): n + A*Binv = Binv*(A+B*n) - n*(B*Binv-1).
        checks += 1
        if (n + A * Binv !=
                Binv * (A + B * n) - n * (B * Binv - 1)):
            violations += 1
    return checks, violations


def check_modular_instances(rng):
    primes = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103]
    instances = 0
    hypothesis_checks = 0
    conclusion_checks = 0
    violations = 0
    for r in primes:
        if not is_prime(r) or r % 3 != 1:
            violations += 1
            continue
        # Find a nontrivial cube root of unity lambda mod r.
        lam = None
        for cand in range(2, r):
            if (cand * cand + cand + 1) % r == 0:
                lam = cand
                break
        if lam is None:
            violations += 1
            continue
        lam2 = (lam * lam) % r
        eps_list = [1, r - 1, lam, (-lam) % r, lam2, (-lam2) % r]
        for _ in range(8):
            for eps in eps_list:
                a0 = rng.randrange(r)
                a1 = rng.randrange(r)
                b0 = rng.randrange(r)
                b1 = rng.randrange(r)
                a0p = rng.randrange(r)
                a1p = rng.randrange(r)
                b0p = rng.randrange(r)
                b1p = rng.randrange(r)
                n = rng.randrange(r)
                L = (a0 + a1 * lam + (b0 + b1 * lam) * n) % r
                # Solve for a0' so that the G6-orbit collision holds.
                einv = inv_mod(eps, r)
                tail = (a1p * lam + (b0p + b1p * lam) * n) % r
                a0p = ((L * einv) % r - tail) % r
                hcoll = (L - eps * ((a0p + a1p * lam) +
                          (b0p + b1p * lam) * n)) % r
                # Construct linear relation A + B n == 0 and inverse.
                B = rng.randrange(1, r)
                Binv = inv_mod(B, r)
                A = (-B * n) % r
                hrel = (A + B * n) % r
                hinv = (B * Binv - 1) % r
                hypothesis_checks += 3
                if hcoll != 0 or hrel != 0 or hinv != 0:
                    violations += 1
                    continue
                instances += 1
                c1 = (lam ** 3 - 1) % r
                c2 = ((a0 + a1 * lam - eps * (a0p + a1p * lam)) +
                      (b0 + b1 * lam - eps * (b0p + b1p * lam)) * n) % r
                c3 = (n + A * Binv) % r
                conclusion_checks += 3
                if c1 != 0 or c2 != 0 or c3 != 0:
                    violations += 1
    return instances, hypothesis_checks, conclusion_checks, violations


def check_j0_family():
    primes = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97]
    checks = 0
    violations = 0
    for p in primes:
        if p % 3 != 1:
            violations += 1
            continue
        betas = [b for b in range(p)
                 if (b * b + b + 1) % p == 0]
        if len(betas) != 2:
            violations += 1
            continue
        beta = betas[0]
        for x in range(p):
            for y in range(p):
                for b in (1, 2, 3, 5, 7):
                    b %= p
                    if b == 0:
                        continue
                    on = (y * y - (x ** 3 + b)) % p == 0
                    if not on:
                        continue
                    X = (beta * x) % p
                    checks += 1
                    if (y * y - (X ** 3 + b)) % p != 0:
                        violations += 1
    return checks, violations


def main():
    rng = random.Random(103601)
    int_checks, int_viol = check_integer_identities(rng)
    inst, hyp_checks, concl_checks, mod_viol = check_modular_instances(rng)
    cm_checks, cm_viol = check_j0_family()
    total_viol = int_viol + mod_viol + cm_viol
    out = {
        "task": "T-11165",
        "ok": total_viol == 0,
        "identity_checks": int_checks,
        "identity_violations": int_viol,
        "modular_instances": inst,
        "modular_hypothesis_checks": hyp_checks,
        "modular_conclusion_checks": concl_checks,
        "modular_violations": mod_viol,
        "j0_phi_image_checks": cm_checks,
        "j0_phi_image_violations": cm_viol,
        "total_violations": total_viol,
    }
    print("T-11165 R1036.H1 representation-collapse verifier")
    print(f"identities={int_checks} modular_instances={inst} "
          f"conclusions={concl_checks} j0_checks={cm_checks} "
          f"violations={total_viol} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
