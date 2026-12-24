#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8322 (ECDLP.R400J0.H1):
universal BLS-6d Cornacchia j = 0 CM norm identity.

For each d in {1, 2, 4, 8} (BLS6, BLS12, BLS24, BLS48), deterministically
scans positive seeds z = 3*k + 1 (k = 1,2,...) until both
  r_d(z) = z^(2d) - z^d + 1
  p_d(z) = ((z - 1)^2 * r_d(z) + 3*z) / 3
are probable prime (20-base Miller-Rabin), then verifies:
  1. cleared H1 identity 4*P_{3,d}(z) - 3*(z+1)^2 = ((z-1)*(2*z^d - 1))^2;
  2. exact integrality 3*p = P_{3,d}(z), 3*y = Y_{3,d}(z), and
     Cornacchia 4*p - (z+1)^2 = 3*y^2;
  3. p and r primality via 20-base Miller-Rabin.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import json

DS = (1, 2, 4, 8)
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
        "task_id": "T-8322",
        "theorem": "ECDLP.R400J0.H1",
        "ds_tested_str": ",".join(str(d) for d in DS),
        "d_count": len(DS),
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    found_all = 5
    for d in DS:
        found = None
        k = 1
        while k < 20000:
            z = 3 * k + 1
            r = r_val(d, z)
            p3 = p3_val(d, z)
            if p3 % 3 != 0:
                violations += 1
                break
            p = p3 // 3
            if p > 1 and r > 1 and is_probable_prime(p) and is_probable_prime(r):
                found = (z, p, r)
                break
            k += 1
        if found is None:
            violations += 1
            out[f"d{d}_found"] = False
            continue
        z, p, r = found
        p3 = p3_val(d, z)
        y3 = y3_val(d, z)
        t = z + 1
        y = y3 // 3
        cleared_ok = (
            4 * p3 - 3 * t * t == ((z - 1) * (2 * pow(z, d) - 1)) ** 2
        )
        integral_ok = (
            (z - 1) % 3 == 0
            and y3 % 3 == 0
            and 3 * p == p3
            and 3 * y == y3
            and 4 * p - t * t == 3 * y * y
        )
        p_prime = is_probable_prime(p)
        r_prime = is_probable_prime(r)
        if not (cleared_ok and integral_ok and p_prime and r_prime):
            violations += 1
        out[f"d{d}_found"] = True
        out[f"d{d}_z"] = z
        out[f"d{d}_z_mod3"] = z % 3
        out[f"d{d}_p_bits"] = p.bit_length()
        out[f"d{d}_r_bits"] = r.bit_length()
        out[f"d{d}_p_hex"] = hex(p)
        out[f"d{d}_r_hex"] = hex(r)
        out[f"d{d}_y3_div3_ok"] = (y3 % 3 == 0)
        out[f"d{d}_cleared_h1_ok"] = cleared_ok
        out[f"d{d}_integral_cornacchia_ok"] = integral_ok
        out[f"d{d}_p_probable_prime"] = p_prime
        out[f"d{d}_r_probable_prime"] = r_prime

    out["violations"] = violations
    out["ok"] = violations == 0 and all(out.get(f"d{d}_found", False) for d in DS)
    print("T-8322 universal BLS-6d Cornacchia verifier: d=1,2,4,8 concrete prime pairs.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
