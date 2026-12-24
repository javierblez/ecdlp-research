#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8323 (ECDLP.R400J0.H2):
universal BLS-6d G_1 cofactor, z = 1 mod 3 integrality, and Bezout coprimality.

For each d in {1, 2, 4, 8, 16}, deterministically scans positive seeds
z = 3*k + 1 until both
  r_d(z) = z^(2d) - z^d + 1
  p_d(z) = ((z - 1)^2 * r_d(z) + 3*z) / 3
are probable prime (20-base Miller-Rabin), then verifies:
  1. universal cofactor identity P_{3,d}(z) + 3 - 3*(z+1) = (z-1)^2*R_d(z);
  2. 3 | (z-1), 3 | P_{3,d}(z), 3 | Y_{3,d}(z), h1=(z-1)^2/3=3*k^2,
     p = h1*r + z, and group-order cofactor p + 1 - (z+1) = h1*r;
  3. Bezout identity R_d(z) - z^d*(z^d - 1) = 1 and gcd(R_d,z)=gcd(R_d,z-1)=1.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import json
import math

DS = (1, 2, 4, 8, 16)
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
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


def r_val(d, z):
    zd = pow(z, d)
    return zd * zd - zd + 1


def p3_val(d, z):
    return (z - 1) ** 2 * r_val(d, z) + 3 * z


def y3_val(d, z):
    return (z - 1) * (2 * pow(z, d) - 1)


def main():
    violations = 0
    out = {
        "task_id": "T-8323",
        "theorem": "ECDLP.R400J0.H2",
        "ds_tested_str": ",".join(str(d) for d in DS),
        "d_count": len(DS),
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    for d in DS:
        found = None
        k = 1
        while k < 30000:
            z = 3 * k + 1
            r = r_val(d, z)
            p3 = p3_val(d, z)
            if p3 % 3 != 0:
                violations += 1
                break
            p = p3 // 3
            if p > 1 and r > 1 and is_probable_prime(p) and is_probable_prime(r):
                found = (z, k, p, r)
                break
            k += 1
        if found is None:
            violations += 1
            out[f"d{d}_found"] = False
            continue
        z, k, p, r = found
        p3 = p3_val(d, z)
        y3 = y3_val(d, z)
        cofactor_identity = (p3 + 3 - 3 * (z + 1) == (z - 1) ** 2 * r)
        bezout_ok = (r - pow(z, d) * (pow(z, d) - 1) == 1)
        h1 = (z - 1) ** 2 // 3
        h1_eq_3k2 = (h1 == 3 * k * k)
        integrality_ok = (
            z % 3 == 1
            and p3 % 3 == 0
            and y3 % 3 == 0
            and h1_eq_3k2
            and p == h1 * r + z
            and p + 1 - (z + 1) == h1 * r
        )
        y = y3 // 3
        cornacchia_ok = (4 * p - (z + 1) ** 2 == 3 * y * y)
        gcd_z_ok = (math.gcd(r, z) == 1)
        gcd_zm1_ok = (math.gcd(r, z - 1) == 1)
        p_prime = is_probable_prime(p)
        r_prime = is_probable_prime(r)
        if not (
            cofactor_identity and bezout_ok and integrality_ok and cornacchia_ok
            and gcd_z_ok and gcd_zm1_ok and p_prime and r_prime
        ):
            violations += 1
        out[f"d{d}_found"] = True
        out[f"d{d}_z"] = z
        out[f"d{d}_z_mod3"] = z % 3
        out[f"d{d}_p_bits"] = p.bit_length()
        out[f"d{d}_r_bits"] = r.bit_length()
        out[f"d{d}_p_hex"] = hex(p)
        out[f"d{d}_r_hex"] = hex(r)
        out[f"d{d}_cofactor_identity_ok"] = cofactor_identity
        out[f"d{d}_integrality_ok"] = integrality_ok
        out[f"d{d}_cofactor_eq_h1r_ok"] = (p + 1 - (z + 1) == h1 * r)
        out[f"d{d}_bezout_ok"] = bezout_ok
        out[f"d{d}_cornacchia_ok"] = cornacchia_ok
        out[f"d{d}_gcd_r_z_eq_1"] = gcd_z_ok
        out[f"d{d}_gcd_r_zm1_eq_1"] = gcd_zm1_ok
        out[f"d{d}_p_probable_prime"] = p_prime
        out[f"d{d}_r_probable_prime"] = r_prime

    out["violations"] = violations
    out["ok"] = violations == 0 and all(out.get(f"d{d}_found", False) for d in DS)
    print("T-8323 universal BLS-6d cofactor/Bezout verifier: d=1,2,4,8,16.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
