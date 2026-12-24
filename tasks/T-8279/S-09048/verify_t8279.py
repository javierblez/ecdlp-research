#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8279 (ECDLP.R396J0.H2):
Explicit Bezout coprimality gcd(r(z), h1(z)) = 1 for BLS12 G1 cofactor separation.

On BLS12-381 and BLS12-377 (named seeds required by the task), with
  r(z) = z^4 - z^2 + 1, h1(z) = (z - 1)^2 / 3, p = h1(z)*r(z) + z,
verifies:
  1. r(z) - (z^3 + z^2)*(z - 1) = 1;
  2. r(z)*(r(z) - 2*(z^3 + z^2)*(z - 1)) + (z^3 + z^2)^2*(z - 1)^2 = 1;
  3. z = 1 mod 3, h1 = 3*k^2 with k = (z-1)/3 integral, and the explicit
     Bezout identity r*(1 - 3*(z^3+z^2)*k) + 3*(z^3+z^2)^2*h1 = 1;
  4. gcd(r, h1) = 1, p = h1*r + z, and 20-base Miller-Rabin primality of p, r.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import json
import math

SEEDS = [
    ("bls12_381", -0xD201000000010000),
    ("bls12_377", 9586122913090633729),
]


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def main():
    violations = 0
    out = {
        "task_id": "T-8279",
        "theorem": "ECDLP.R396J0.H2",
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    count = 0
    for name, z in SEEDS:
        r = z**4 - z**2 + 1
        s = z**3 + z**2
        id1 = (r - s * (z - 1) == 1)
        id2 = (r * (r - 2 * s * (z - 1)) + s * s * (z - 1) ** 2 == 1)
        z_mod3 = z % 3
        h1_integer = ((z - 1) ** 2 % 3 == 0)
        h1 = (z - 1) ** 2 // 3
        k = (z - 1) // 3
        h1_eq_3k2 = h1_integer and h1 == 3 * k * k
        bezout_h1 = (r * (1 - 3 * s * k) + 3 * s * s * h1 == 1)
        gcd_ok = (math.gcd(abs(r), abs(h1)) == 1)
        p = h1 * r + z
        p_rel = (p == h1 * r + z)
        p_prime = is_probable_prime(p)
        r_prime = is_probable_prime(r)
        if not (
            id1 and id2 and z_mod3 == 1 and h1_eq_3k2 and bezout_h1
            and gcd_ok and p_rel and p_prime and r_prime
        ):
            violations += 1
        count += 1
        out[f"{name}_z_hex"] = hex(z)
        out[f"{name}_z_mod3"] = z_mod3
        out[f"{name}_p_bits"] = p.bit_length()
        out[f"{name}_r_bits"] = r.bit_length()
        out[f"{name}_h1_bits"] = h1.bit_length()
        out[f"{name}_identity1_ok"] = id1
        out[f"{name}_identity2_ok"] = id2
        out[f"{name}_h1_eq_3k2_ok"] = h1_eq_3k2
        out[f"{name}_bezout_h1_ok"] = bezout_h1
        out[f"{name}_gcd_r_h1_eq_1"] = gcd_ok
        out[f"{name}_p_eq_h1r_plus_z"] = p_rel
        out[f"{name}_p_probable_prime"] = p_prime
        out[f"{name}_r_probable_prime"] = r_prime

    out["curves_tested"] = count
    out["violations"] = violations
    out["ok"] = violations == 0
    print("T-8279 BLS12 Bezout coprimality verifier: BLS12-381 and BLS12-377.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
