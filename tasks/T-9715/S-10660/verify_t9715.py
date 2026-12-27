#!/usr/bin/env python3
"""Independent finite-field check of ECDLP.R981.H1 (T-9715).

Pure stdlib, deterministic. Checks, for the classical Semaev S_3 of
y^2 = x^3 + b:
  (1) elementary-symmetric form identity,
  (2) full S_3 permutation symmetry (all 5 nontrivial permutations),
  (3) CM diagonal scaling semaev3 b (beta*x1) (beta*x2) (beta*x3)
      = beta * semaev3 b x1 x2 x3 whenever beta^2+beta+1 = 0,
  (4) weighted scaling semaev3 (u^6*b) (u^2*x1) (u^2*x2) (u^2*x3)
      = u^8 * semaev3 b x1 x2 x3.
Exhaustive over F_p for primes p <= 29 (all b, x1, x2, x3; all beta, u
where applicable), plus deterministic synthetic 32/64-bit prime fields.
No real curve, key, or wallet is touched. Prints exactly one JSON object.
"""
import itertools
import json


def semaev3(b, x1, x2, x3, p):
    return ((x1 - x2) ** 2 * x3 ** 2
            - 2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3
            + (x1 * x2) ** 2 - 4 * b * (x1 + x2)) % p


def elementary(b, x1, x2, x3, p):
    return ((x1 * x2 + x2 * x3 + x3 * x1) ** 2
            - 4 * (x1 + x2 + x3) * (x1 * x2 * x3 + b)) % p


def main():
    violations = 0
    identity_cases = symmetry_cases = cm_cases = scaling_cases = 0
    large_cases = 0

    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        betas = [t for t in range(p) if (t * t + t + 1) % p == 0]
        for b, x1, x2, x3 in itertools.product(range(p), repeat=4):
            base = semaev3(b, x1, x2, x3, p)
            identity_cases += 1
            if base != elementary(b, x1, x2, x3, p):
                violations += 1
            for perm in ((x2, x1, x3), (x1, x3, x2), (x3, x2, x1),
                         (x2, x3, x1), (x3, x1, x2)):
                symmetry_cases += 1
                if semaev3(b, *perm, p) != base:
                    violations += 1
            for beta in betas:
                cm_cases += 1
                lhs = semaev3(b, beta * x1 % p, beta * x2 % p,
                              beta * x3 % p, p)
                if lhs != beta * base % p:
                    violations += 1
            for u in range(p):
                scaling_cases += 1
                lhs = semaev3(pow(u, 6, p) * b % p, u * u % p * x1 % p,
                              u * u % p * x2 % p, u * u % p * x3 % p, p)
                if lhs != pow(u, 8, p) * base % p:
                    violations += 1

    # Synthetic 32-bit and 64-bit prime fields, fixed LCG sampling.
    # The 64-bit prime is 1 mod 3, so a primitive cube root of unity
    # exists and the CM scaling is checked there too.
    for p in (4294967291, 18446744069414584321):
        beta = None
        # find beta with beta^2+beta+1=0 via a primitive cube root:
        # beta = g^((p-1)/3) for small g when p = 1 mod 3.
        if (p - 1) % 3 == 0:
            for g in range(2, 50):
                cand = pow(g, (p - 1) // 3, p)
                if cand != 1 and (cand * cand + cand + 1) % p == 0:
                    beta = cand
                    break
        state = 0x2545F4914F6CDD1D % p
        for _ in range(4000):
            vals = []
            for _ in range(5):
                state = (state * 6364136223846793005
                         + 1442695040888963407) % p
                vals.append(state)
            b, x1, x2, x3, u = vals
            base = semaev3(b, x1, x2, x3, p)
            large_cases += 1
            if base != elementary(b, x1, x2, x3, p):
                violations += 1
            if semaev3(b, x3, x1, x2, p) != base:
                violations += 1
            lhs = semaev3(pow(u, 6, p) * b % p, pow(u, 2, p) * x1 % p,
                          pow(u, 2, p) * x2 % p, pow(u, 2, p) * x3 % p, p)
            if lhs != pow(u, 8, p) * base % p:
                violations += 1
            if beta is not None:
                lhs = semaev3(b, beta * x1 % p, beta * x2 % p,
                              beta * x3 % p, p)
                if lhs != beta * base % p:
                    violations += 1

    print(json.dumps({
        "ok": violations == 0,
        "task": "T-9715",
        "identity_cases": identity_cases,
        "symmetry_cases": symmetry_cases,
        "cm_cases": cm_cases,
        "scaling_cases": scaling_cases,
        "large_cases": large_cases,
        "violations": violations,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
