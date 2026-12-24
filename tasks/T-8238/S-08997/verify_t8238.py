#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8238 (ECDLP.R393J0.H1):
Verifies F_{p^2} = F_p[u]/(u^2 + 1) arithmetic on BLS12-381's 381-bit base prime p:
  1. Certifies BLS12-381 base prime p from seed z = -0xd201000000010000
     (20-base Miller-Rabin, p == 3 mod 4 so u^2 + 1 is irreducible over F_p);
  2. Tests 100 deterministic random F_{p^2} pairs (A_i, B_i) for:
       - 2M complex squaring ((a + b)*(a - b), 2*a*b) vs schoolbook squaring,
         with instrumented base-field multiplication count == 2;
       - 3M Karatsuba multiplication vs 4M schoolbook multiplication,
         with instrumented base-field multiplication count == 3;
       - conjugate-norm inversion A * inv(A) == (1, 0) and inv(A) * A == (1, 0);
       - Brahmagupta-Fibonacci norm multiplicativity N(A*B) == N(A)*N(B) mod p;
       - zero-mul multiplication by BLS12-381 tower non-residue xi = 1 + u;
  3. Verifies live 381-bit Frobenius conjugation A^p == conj(A) on 10 elements.
"""

import hashlib
import json

Z_BLS12_381 = -0xD201000000010000
R_BLS = Z_BLS12_381**4 - Z_BLS12_381**2 + 1
P = ((Z_BLS12_381 - 1) ** 2 * R_BLS) // 3 + Z_BLS12_381
NUM_PAIRS = 100
NUM_FROB = 10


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


def fp2_mul_schoolbook(A, B):
    """4M schoolbook F_{p^2} multiplication."""
    a, b = A
    c, d = B
    return ((a * c - b * d) % P, (a * d + b * c) % P), 4


def fp2_mul_karatsuba(A, B):
    """3M Karatsuba F_{p^2} multiplication with exact base-mul counter."""
    a, b = A
    c, d = B
    muls = 0
    v0 = (a * c) % P
    muls += 1
    v1 = (b * d) % P
    muls += 1
    v2 = ((a + b) * (c + d)) % P
    muls += 1
    return ((v0 - v1) % P, (v2 - v0 - v1) % P), muls


def fp2_sq_complex_2m(A):
    """2M complex squaring (a + b*u)^2 = (a + b)*(a - b) + (2*a*b)*u."""
    a, b = A
    muls = 0
    re = ((a + b) * (a - b)) % P
    muls += 1
    ab = (a * b) % P
    muls += 1
    im = (ab + ab) % P
    return (re, im), muls


def fp2_norm(A) -> int:
    a, b = A
    return (a * a + b * b) % P


def fp2_inv_norm(A):
    a, b = A
    inv_n = pow(fp2_norm(A), -1, P)
    return ((a * inv_n) % P, ((-b) * inv_n) % P)


def fp2_pow(A, exp: int):
    res = (1, 0)
    cur = A
    while exp > 0:
        if exp & 1:
            res, _ = fp2_mul_karatsuba(res, cur)
        cur, _ = fp2_sq_complex_2m(cur)
        exp >>= 1
    return res


def main():
    violations = 0
    p_prime = is_probable_prime(P)
    p_mod4_3 = (P % 4 == 3)
    if not (p_prime and p_mod4_3 and P.bit_length() == 381):
        violations += 1

    sq_2m_ok = 0
    karatsuba_3m_ok = 0
    inv_norm_ok = 0
    norm_mul_ok = 0
    xi_mul_ok = 0
    frob_conj_ok = 0
    sq_muls_total = 0
    kar_muls_total = 0

    for i in range(NUM_PAIRS):
        A = (det_fp(f"T-8238:A0:{i}"), det_fp(f"T-8238:A1:{i}"))
        B = (det_fp(f"T-8238:B0:{i}"), det_fp(f"T-8238:B1:{i}"))
        if A == (0, 0):
            A = (1, 1)

        # 1. 2M complex squaring vs schoolbook
        sq_2m, m_sq = fp2_sq_complex_2m(A)
        sq_ref, _ = fp2_mul_schoolbook(A, A)
        sq_muls_total += m_sq
        if sq_2m == sq_ref and m_sq == 2:
            sq_2m_ok += 1
        else:
            violations += 1

        # 2. 3M Karatsuba vs 4M schoolbook
        prod_3m, m_kar = fp2_mul_karatsuba(A, B)
        prod_4m, _ = fp2_mul_schoolbook(A, B)
        kar_muls_total += m_kar
        if prod_3m == prod_4m and m_kar == 3:
            karatsuba_3m_ok += 1
        else:
            violations += 1

        # 3. Conjugate-norm inversion
        invA = fp2_inv_norm(A)
        p1, _ = fp2_mul_karatsuba(A, invA)
        p2, _ = fp2_mul_karatsuba(invA, A)
        conjA = (A[0], (-A[1]) % P)
        n_prod, _ = fp2_mul_karatsuba(A, conjA)
        if p1 == (1, 0) and p2 == (1, 0) and n_prod == (fp2_norm(A), 0):
            inv_norm_ok += 1
        else:
            violations += 1

        # 4. Brahmagupta-Fibonacci norm multiplicativity
        if fp2_norm(prod_3m) == (fp2_norm(A) * fp2_norm(B)) % P:
            norm_mul_ok += 1
        else:
            violations += 1

        # 5. Zero-mul multiplication by xi = 1 + u
        xi_fast = ((A[0] - A[1]) % P, (A[0] + A[1]) % P)
        xi_ref, _ = fp2_mul_schoolbook(A, (1, 1))
        if xi_fast == xi_ref:
            xi_mul_ok += 1
        else:
            violations += 1

        # 6. Frobenius conjugation A^p == conj(A) for first NUM_FROB elements
        if i < NUM_FROB:
            if fp2_pow(A, P) == conjA:
                frob_conj_ok += 1
            else:
                violations += 1

    result = {
        "curve_prime_source": "BLS12-381",
        "frob_conj_ok": frob_conj_ok,
        "frob_tested": NUM_FROB,
        "inv_norm_ok": inv_norm_ok,
        "karatsuba_3m_ok": karatsuba_3m_ok,
        "karatsuba_muls_per_op": kar_muls_total // NUM_PAIRS,
        "norm_multiplicative_ok": norm_mul_ok,
        "p_bits": P.bit_length(),
        "p_mod4": P % 4,
        "p_probable_prime": p_prime,
        "pairs_tested": NUM_PAIRS,
        "sq_2m_ok": sq_2m_ok,
        "sq_muls_per_op": sq_muls_total // NUM_PAIRS,
        "task_id": "T-8238",
        "theorem": "ECDLP.R393J0.H1",
        "violations": violations,
        "xi_mul_ok": xi_mul_ok,
    }
    assert violations == 0, f"Violations: {result}"
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
