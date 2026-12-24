#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8246 (ECDLP.R394J0.H2):
j = 0 complete rational 2-torsion splitting and cubic non-residue criterion.

For p in {1009, 10009} (both prime, p = 1 mod 3), finds a primitive root g,
enumerates the 6 sextic-twist classes b = g^k (k=0..5) of F_p^*, and verifies:
  1. the 6 representatives are pairwise distinct modulo sixth powers;
  2. exact curve order #E_b(F_p) via Legendre character sum for E_b: y^2=x^3+b;
  3. x^3 + b has 3 roots iff -b is a cube (else 0 roots);
  4. 4 | #E_b(F_p) iff -b is a cube in F_p.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import json

PRIMES = (1009, 10009)


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def factor_distinct(n):
    fs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        fs.append(n)
    return fs


def primitive_root(p):
    fs = factor_distinct(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fs):
            return g
    raise RuntimeError("no primitive root")


def main():
    violations = 0
    out = {
        "task_id": "T-8246",
        "theorem": "ECDLP.R394J0.H2",
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    total_classes = 0
    total_iff_ok = 0
    total_roots_ok = 0

    for p in PRIMES:
        p_prime = is_prime(p)
        p_mod3 = p % 3
        if not (p_prime and p_mod3 == 1):
            violations += 1
        g = primitive_root(p)
        N = p - 1
        bs = [pow(g, k, p) for k in range(6)]

        # Pairwise distinct modulo sixth powers: ratio b_i/b_j is not a 6th power
        distinct_ok = 0
        for i in range(6):
            for j in range(i + 1, 6):
                ratio = (bs[i] * pow(bs[j], -1, p)) % p
                if pow(ratio, N // 6, p) != 1:
                    distinct_ok += 1
                else:
                    violations += 1

        cube_count = 0
        four_div_count = 0
        roots_ok = 0
        iff_ok = 0
        for k, b in enumerate(bs):
            assert b != 0
            cube = (pow((-b) % p, N // 3, p) == 1)
            if cube:
                cube_count += 1

            order = 1
            roots = 0
            for x in range(p):
                rhs = (x * x * x + b) % p
                if rhs == 0:
                    order += 1
                    roots += 1
                elif pow(rhs, N // 2, p) == 1:
                    order += 2

            if order % 4 == 0:
                four_div_count += 1
            expected_roots = 3 if cube else 0
            if roots == expected_roots:
                roots_ok += 1
            else:
                violations += 1
            if (order % 4 == 0) == cube:
                iff_ok += 1
            else:
                violations += 1

        if cube_count != 2 or four_div_count != 2:
            violations += 1

        out[f"p{p}_is_prime"] = p_prime
        out[f"p{p}_mod3"] = p_mod3
        out[f"p{p}_primitive_root"] = g
        out[f"p{p}_classes_tested"] = 6
        out[f"p{p}_distinct_cosets_ok"] = distinct_ok
        out[f"p{p}_cube_classes"] = cube_count
        out[f"p{p}_four_divides_classes"] = four_div_count
        out[f"p{p}_roots_match_cube_ok"] = roots_ok
        out[f"p{p}_four_divides_iff_cube_ok"] = iff_ok
        total_classes += 6
        total_iff_ok += iff_ok
        total_roots_ok += roots_ok

    out["total_classes_tested"] = total_classes
    out["four_divides_iff_cube_ok"] = total_iff_ok
    out["roots_match_cube_ok"] = total_roots_ok
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_iff_ok == total_classes
        and total_roots_ok == total_classes
    )
    print("T-8246 j=0 2-torsion splitting verifier: p=1009,10009 all 6 twist classes.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
