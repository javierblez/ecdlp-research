#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8239 (ECDLP.R393J0.H2):
Verifies Chung-Hasan SQR2 cubic squaring in BLS12-381's sextic tower
F_{p^6} = F_{p^2}[v]/(v^3 - xi) where F_{p^2} = F_p[u]/(u^2 + 1) and xi = 1 + u:
  1. Certifies BLS12-381's 381-bit base prime p (20-base Miller-Rabin, p == 3 mod 4);
  2. Tests 100 deterministic random F_{p^6} elements for:
       - Chung-Hasan SQR2 (3S + 2M in F_{p^2} = 12 base F_p-muls) vs schoolbook
         squaring (3S + 3M in F_{p^2} = 15 base F_p-muls);
       - exact H2 polynomial identity evaluated at random v in F_{p^2};
       - 6M Karatsuba F_{p^6} multiplication (18 F_p-muls) vs 9M schoolbook (27 F_p-muls);
       - cubic adjugate-norm inversion A * inv(A) == (1, 0, 0) in F_{p^6}.
"""

import hashlib
import json

Z_BLS12_381 = -0xD201000000010000
R_BLS = Z_BLS12_381**4 - Z_BLS12_381**2 + 1
P = ((Z_BLS12_381 - 1) ** 2 * R_BLS) // 3 + Z_BLS12_381
XI = (1, 1)  # 1 + u in F_{p^2}
NUM_TESTS = 100


def is_probable_prime(n: int) -> bool:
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


def det_fp(label: str) -> int:
    h1 = hashlib.sha256((label + ":0").encode("ascii")).digest()
    h2 = hashlib.sha256((label + ":1").encode("ascii")).digest()
    return int.from_bytes(h1 + h2, "big") % P


def det_fp2(label: str):
    return (det_fp(label + ":re"), det_fp(label + ":im"))


# --- F_{p^2} operations with optional base-F_p multiplication counter ---
def fp2_add(a, b):
    return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)


def fp2_sub(a, b):
    return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)


def fp2_dbl(a):
    return ((a[0] + a[0]) % P, (a[1] + a[1]) % P)


def fp2_mul_xi(a):
    """Multiply by xi = 1 + u using 0 base-field multiplications."""
    return ((a[0] - a[1]) % P, (a[0] + a[1]) % P)


def fp2_mul(a, b, counter=None):
    """3M Karatsuba multiplication in F_{p^2}."""
    if counter is not None:
        counter[0] += 3
    v0 = (a[0] * b[0]) % P
    v1 = (a[1] * b[1]) % P
    v2 = ((a[0] + a[1]) * (b[0] + b[1])) % P
    return ((v0 - v1) % P, (v2 - v0 - v1) % P)


def fp2_sq(a, counter=None):
    """2M complex squaring in F_{p^2}."""
    if counter is not None:
        counter[0] += 2
    re = ((a[0] + a[1]) * (a[0] - a[1])) % P
    ab = (a[0] * a[1]) % P
    return (re, (ab + ab) % P)


def fp2_inv(a):
    norm = (a[0] * a[0] + a[1] * a[1]) % P
    inv_n = pow(norm, -1, P)
    return ((a[0] * inv_n) % P, ((-a[1]) * inv_n) % P)


# --- F_{p^6} = F_{p^2}[v]/(v^3 - xi) operations ---
def fp6_sq_schoolbook(A, counter=None):
    """Schoolbook squaring: 3S + 3M in F_{p^2} = 15 F_p-muls."""
    a0, a1, a2 = A
    c0 = fp2_add(fp2_sq(a0, counter), fp2_mul_xi(fp2_dbl(fp2_mul(a1, a2, counter))))
    c1 = fp2_add(fp2_dbl(fp2_mul(a0, a1, counter)), fp2_mul_xi(fp2_sq(a2, counter)))
    c2 = fp2_add(fp2_sq(a1, counter), fp2_dbl(fp2_mul(a0, a2, counter)))
    return (c0, c1, c2)


def fp6_sq_chung_hasan_sqr2(A, counter=None):
    """Chung-Hasan SQR2: 3S + 2M in F_{p^2} = 12 F_p-muls."""
    a0, a1, a2 = A
    s0 = fp2_sq(a0, counter)
    s1 = fp2_dbl(fp2_mul(a0, a1, counter))
    s2 = fp2_sq(fp2_add(fp2_sub(a0, a1), a2), counter)
    s3 = fp2_dbl(fp2_mul(a1, a2, counter))
    s4 = fp2_sq(a2, counter)
    c0 = fp2_add(s0, fp2_mul_xi(s3))
    c1 = fp2_add(s1, fp2_mul_xi(s4))
    c2 = fp2_sub(fp2_sub(fp2_add(fp2_add(s1, s2), s3), s0), s4)
    return (c0, c1, c2)


def fp6_mul_schoolbook(A, B, counter=None):
    """9M schoolbook F_{p^6} multiplication = 27 F_p-muls."""
    a0, a1, a2 = A
    b0, b1, b2 = B
    c0 = fp2_add(
        fp2_mul(a0, b0, counter),
        fp2_mul_xi(fp2_add(fp2_mul(a1, b2, counter), fp2_mul(a2, b1, counter))),
    )
    c1 = fp2_add(
        fp2_add(fp2_mul(a0, b1, counter), fp2_mul(a1, b0, counter)),
        fp2_mul_xi(fp2_mul(a2, b2, counter)),
    )
    c2 = fp2_add(
        fp2_add(fp2_mul(a0, b2, counter), fp2_mul(a1, b1, counter)),
        fp2_mul(a2, b0, counter),
    )
    return (c0, c1, c2)


def fp6_mul_karatsuba_6m(A, B, counter=None):
    """6M Karatsuba F_{p^6} multiplication = 18 F_p-muls."""
    a0, a1, a2 = A
    b0, b1, b2 = B
    v0 = fp2_mul(a0, b0, counter)
    v1 = fp2_mul(a1, b1, counter)
    v2 = fp2_mul(a2, b2, counter)
    t01 = fp2_sub(fp2_sub(fp2_mul(fp2_add(a0, a1), fp2_add(b0, b1), counter), v0), v1)
    t02 = fp2_sub(fp2_sub(fp2_mul(fp2_add(a0, a2), fp2_add(b0, b2), counter), v0), v2)
    t12 = fp2_sub(fp2_sub(fp2_mul(fp2_add(a1, a2), fp2_add(b1, b2), counter), v1), v2)
    c0 = fp2_add(v0, fp2_mul_xi(t12))
    c1 = fp2_add(t01, fp2_mul_xi(v2))
    c2 = fp2_add(t02, v1)
    return (c0, c1, c2)


def fp6_inv_cubic_norm(A):
    a0, a1, a2 = A
    cA = fp2_sub(fp2_sq(a0), fp2_mul_xi(fp2_mul(a1, a2)))
    cB = fp2_sub(fp2_mul_xi(fp2_sq(a2)), fp2_mul(a0, a1))
    cC = fp2_sub(fp2_sq(a1), fp2_mul(a0, a2))
    N = fp2_add(
        fp2_mul(a0, cA),
        fp2_mul_xi(fp2_add(fp2_mul(a2, cB), fp2_mul(a1, cC))),
    )
    inv_N = fp2_inv(N)
    return (fp2_mul(cA, inv_N), fp2_mul(cB, inv_N), fp2_mul(cC, inv_N))


def main():
    violations = 0
    p_prime = is_probable_prime(P)
    if not (p_prime and P % 4 == 3 and P.bit_length() == 381):
        violations += 1

    sqr2_ok = 0
    h2_poly_ok = 0
    kar6m_ok = 0
    inv_ok = 0
    sqr2_fp_muls = [0]
    sb_sq_fp_muls = [0]
    kar6m_fp_muls = [0]
    sb_mul_fp_muls = [0]

    for i in range(NUM_TESTS):
        A = (det_fp2(f"T-8239:A0:{i}"), det_fp2(f"T-8239:A1:{i}"), det_fp2(f"T-8239:A2:{i}"))
        B = (det_fp2(f"T-8239:B0:{i}"), det_fp2(f"T-8239:B1:{i}"), det_fp2(f"T-8239:B2:{i}"))
        v_eval = det_fp2(f"T-8239:v:{i}")

        # 1. Chung-Hasan SQR2 vs schoolbook squaring
        sq_ch = fp6_sq_chung_hasan_sqr2(A, sqr2_fp_muls)
        sq_sb = fp6_sq_schoolbook(A, sb_sq_fp_muls)
        if sq_ch == sq_sb:
            sqr2_ok += 1
        else:
            violations += 1

        # 2. Exact H2 polynomial identity evaluated at random v in F_{p^2}
        a0, a1, a2 = A
        v2 = fp2_sq(v_eval)
        v3 = fp2_mul(v2, v_eval)
        poly_val = fp2_add(fp2_add(a0, fp2_mul(a1, v_eval)), fp2_mul(a2, v2))
        lhs_poly = fp2_sq(poly_val)
        rem_val = fp2_add(fp2_add(sq_ch[0], fp2_mul(sq_ch[1], v_eval)), fp2_mul(sq_ch[2], v2))
        q_val = fp2_add(fp2_dbl(fp2_mul(a1, a2)), fp2_mul(fp2_sq(a2), v_eval))
        rhs_poly = fp2_mul(fp2_sub(v3, XI), q_val)
        if fp2_sub(lhs_poly, rem_val) == rhs_poly:
            h2_poly_ok += 1
        else:
            violations += 1

        # 3. 6M Karatsuba vs 9M schoolbook multiplication
        p_kar = fp6_mul_karatsuba_6m(A, B, kar6m_fp_muls)
        p_sb = fp6_mul_schoolbook(A, B, sb_mul_fp_muls)
        if p_kar == p_sb:
            kar6m_ok += 1
        else:
            violations += 1

        # 4. Cubic norm inversion in F_{p^6}
        invA = fp6_inv_cubic_norm(A)
        one = ((1, 0), (0, 0), (0, 0))
        if fp6_mul_karatsuba_6m(A, invA) == one:
            inv_ok += 1
        else:
            violations += 1

    result = {
        "curve_tower": "BLS12-381 F_{p^6} = F_{p^2}[v]/(v^3 - (1+u))",
        "h2_poly_identities_ok": h2_poly_ok,
        "inv_cubic_norm_ok": inv_ok,
        "karatsuba_6m_fp_muls_per_op": kar6m_fp_muls[0] // NUM_TESTS,
        "karatsuba_6m_ok": kar6m_ok,
        "p_bits": P.bit_length(),
        "p_probable_prime": p_prime,
        "schoolbook_mul_fp_muls_per_op": sb_mul_fp_muls[0] // NUM_TESTS,
        "schoolbook_sq_fp_muls_per_op": sb_sq_fp_muls[0] // NUM_TESTS,
        "sqr2_fp_muls_per_op": sqr2_fp_muls[0] // NUM_TESTS,
        "sqr2_ok": sqr2_ok,
        "task_id": "T-8239",
        "tests_run": NUM_TESTS,
        "theorem": "ECDLP.R393J0.H2",
        "violations": violations,
    }
    assert violations == 0, f"Violations: {result}"
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
