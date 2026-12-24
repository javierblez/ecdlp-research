#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8240 (ECDLP.R393J0.H3):
Verifies 6-multiplication Karatsuba cubic multiplication in
F_{p^6} = F_{p^2}[v]/(v^3 - xi) on BOTH:
  - BLS12-381 (381-bit prime p, xi = 1 + u), and
  - BN254     (254-bit prime p, xi = 9 + u).
Checks across 100 deterministic random F_{p^6} pairs per curve (200 pairs total):
  1. 6M Karatsuba vs 9M schoolbook F_{p^6} multiplication (instrumenting exact
     6 F_{p^2}-muls / 18 F_p-muls vs 9 F_{p^2}-muls / 27 F_p-muls);
  2. Exact H3 polynomial quotient identity evaluated at random v in F_{p^2};
  3. 5M sparse Miller-loop product (b2 = 0) vs full product;
  4. Full F_{p^12} = F_{p^6}[w]/(w^2 - v) 54-F_p-mul Karatsuba product vs
     schoolbook on 20 pairs per curve.
"""

import hashlib
import json

# BLS12-381 base prime (381-bit, p == 3 mod 4)
Z_BLS = -0xD201000000010000
P_BLS = ((Z_BLS - 1) ** 2 * (Z_BLS**4 - Z_BLS**2 + 1)) // 3 + Z_BLS
XI_BLS = (1, 1)  # 1 + u

# BN254 base prime (254-bit, p == 3 mod 4)
U_BN = 4965661367192848881
P_BN = 36 * U_BN**4 + 36 * U_BN**3 + 24 * U_BN**2 + 6 * U_BN + 1
XI_BN = (9, 1)  # 9 + u

NUM_PAIRS = 100
NUM_FP12 = 20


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


def det_fp(label: str, p: int) -> int:
    h1 = hashlib.sha256((label + ":0").encode("ascii")).digest()
    h2 = hashlib.sha256((label + ":1").encode("ascii")).digest()
    return int.from_bytes(h1 + h2, "big") % p


def det_fp2(label: str, p: int):
    return (det_fp(label + ":re", p), det_fp(label + ":im", p))


def fp2_add(a, b, p):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def fp2_sub(a, b, p):
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)


def fp2_mul(a, b, p, ctr=None):
    if ctr is not None:
        ctr[0] += 1  # F_{p^2} mul count
        ctr[1] += 3  # F_p mul count (3M Karatsuba)
    v0 = (a[0] * b[0]) % p
    v1 = (a[1] * b[1]) % p
    v2 = ((a[0] + a[1]) * (b[0] + b[1])) % p
    return ((v0 - v1) % p, (v2 - v0 - v1) % p)


def fp2_mul_xi(a, xi, p):
    # Multiply by xi = c + u (c in {1, 9}): linear-cost scalar shift, zero general F_{p^2} mul
    c = xi[0]
    return ((c * a[0] - a[1]) % p, (a[0] + c * a[1]) % p)


def fp6_add(A, B, p):
    return (fp2_add(A[0], B[0], p), fp2_add(A[1], B[1], p), fp2_add(A[2], B[2], p))


def fp6_sub(A, B, p):
    return (fp2_sub(A[0], B[0], p), fp2_sub(A[1], B[1], p), fp2_sub(A[2], B[2], p))


def fp6_mul_v(A, xi, p):
    return (fp2_mul_xi(A[2], xi, p), A[0], A[1])


def fp6_mul_schoolbook(A, B, xi, p, ctr=None):
    a0, a1, a2 = A
    b0, b1, b2 = B
    c0 = fp2_add(
        fp2_mul(a0, b0, p, ctr),
        fp2_mul_xi(fp2_add(fp2_mul(a1, b2, p, ctr), fp2_mul(a2, b1, p, ctr), p), xi, p),
        p,
    )
    c1 = fp2_add(
        fp2_add(fp2_mul(a0, b1, p, ctr), fp2_mul(a1, b0, p, ctr), p),
        fp2_mul_xi(fp2_mul(a2, b2, p, ctr), xi, p),
        p,
    )
    c2 = fp2_add(
        fp2_add(fp2_mul(a0, b2, p, ctr), fp2_mul(a1, b1, p, ctr), p),
        fp2_mul(a2, b0, p, ctr),
        p,
    )
    return (c0, c1, c2)


def fp6_mul_karatsuba_6m(A, B, xi, p, ctr=None):
    a0, a1, a2 = A
    b0, b1, b2 = B
    v0 = fp2_mul(a0, b0, p, ctr)
    v1 = fp2_mul(a1, b1, p, ctr)
    v2 = fp2_mul(a2, b2, p, ctr)
    t01 = fp2_sub(fp2_sub(fp2_mul(fp2_add(a0, a1, p), fp2_add(b0, b1, p), p, ctr), v0, p), v1, p)
    t02 = fp2_sub(fp2_sub(fp2_mul(fp2_add(a0, a2, p), fp2_add(b0, b2, p), p, ctr), v0, p), v2, p)
    t12 = fp2_sub(fp2_sub(fp2_mul(fp2_add(a1, a2, p), fp2_add(b1, b2, p), p, ctr), v1, p), v2, p)
    c0 = fp2_add(v0, fp2_mul_xi(t12, xi, p), p)
    c1 = fp2_add(t01, fp2_mul_xi(v2, xi, p), p)
    c2 = fp2_add(t02, v1, p)
    return (c0, c1, c2)


def fp6_mul_sparse_5m(A, b0, b1, xi, p, ctr=None):
    a0, a1, a2 = A
    v0 = fp2_mul(a0, b0, p, ctr)
    v1 = fp2_mul(a1, b1, p, ctr)
    t01 = fp2_sub(fp2_sub(fp2_mul(fp2_add(a0, a1, p), fp2_add(b0, b1, p), p, ctr), v0, p), v1, p)
    a2b0 = fp2_mul(a2, b0, p, ctr)
    a2b1 = fp2_mul(a2, b1, p, ctr)
    c0 = fp2_add(v0, fp2_mul_xi(a2b1, xi, p), p)
    c1 = t01
    c2 = fp2_add(a2b0, v1, p)
    return (c0, c1, c2)


def fp12_mul_karatsuba(X, Y, xi, p, ctr=None):
    A0, A1 = X
    B0, B1 = Y
    m0 = fp6_mul_karatsuba_6m(A0, B0, xi, p, ctr)
    m1 = fp6_mul_karatsuba_6m(A1, B1, xi, p, ctr)
    m2 = fp6_mul_karatsuba_6m(fp6_add(A0, A1, p), fp6_add(B0, B1, p), xi, p, ctr)
    c0 = fp6_add(m0, fp6_mul_v(m1, xi, p), p)
    c1 = fp6_sub(fp6_sub(m2, m0, p), m1, p)
    return (c0, c1)


def fp12_mul_schoolbook(X, Y, xi, p):
    A0, A1 = X
    B0, B1 = Y
    c0 = fp6_add(
        fp6_mul_schoolbook(A0, B0, xi, p),
        fp6_mul_v(fp6_mul_schoolbook(A1, B1, xi, p), xi, p),
        p,
    )
    c1 = fp6_add(
        fp6_mul_schoolbook(A0, B1, xi, p),
        fp6_mul_schoolbook(A1, B0, xi, p),
        p,
    )
    return (c0, c1)


def verify_tower(name: str, p: int, xi):
    violations = 0
    p_prime = is_probable_prime(p)
    if not (p_prime and p % 4 == 3):
        violations += 1

    kar6_ok = 0
    h3_poly_ok = 0
    sparse5_ok = 0
    fp12_ok = 0

    ctr_kar = [0, 0]
    ctr_sb = [0, 0]
    ctr_sp = [0, 0]
    ctr_12 = [0, 0]

    for i in range(NUM_PAIRS):
        A = (det_fp2(f"T-8240:{name}:A0:{i}", p), det_fp2(f"T-8240:{name}:A1:{i}", p), det_fp2(f"T-8240:{name}:A2:{i}", p))
        B = (det_fp2(f"T-8240:{name}:B0:{i}", p), det_fp2(f"T-8240:{name}:B1:{i}", p), det_fp2(f"T-8240:{name}:B2:{i}", p))
        v_ev = det_fp2(f"T-8240:{name}:v:{i}", p)

        p_kar = fp6_mul_karatsuba_6m(A, B, xi, p, ctr_kar)
        p_sb = fp6_mul_schoolbook(A, B, xi, p, ctr_sb)
        if p_kar == p_sb:
            kar6_ok += 1
        else:
            violations += 1

        # Exact H3 polynomial quotient check at random v in F_{p^2}
        a0, a1, a2 = A
        b0, b1, b2 = B
        v2 = fp2_mul(v_ev, v_ev, p)
        v3 = fp2_mul(v2, v_ev, p)
        evalA = fp2_add(fp2_add(a0, fp2_mul(a1, v_ev, p), p), fp2_mul(a2, v2, p), p)
        evalB = fp2_add(fp2_add(b0, fp2_mul(b1, v_ev, p), p), fp2_mul(b2, v2, p), p)
        evalRem = fp2_add(fp2_add(p_kar[0], fp2_mul(p_kar[1], v_ev, p), p), fp2_mul(p_kar[2], v2, p), p)
        q_val = fp2_add(
            fp2_add(fp2_mul(a1, b2, p), fp2_mul(a2, b1, p), p),
            fp2_mul(fp2_mul(a2, b2, p), v_ev, p),
            p,
        )
        if fp2_sub(fp2_mul(evalA, evalB, p), evalRem, p) == fp2_mul(fp2_sub(v3, xi, p), q_val, p):
            h3_poly_ok += 1
        else:
            violations += 1

        # Sparse 5M multiplication (b2 = 0)
        p_sp = fp6_mul_sparse_5m(A, b0, b1, xi, p, ctr_sp)
        p_sp_ref = fp6_mul_schoolbook(A, (b0, b1, (0, 0)), xi, p)
        if p_sp == p_sp_ref:
            sparse5_ok += 1
        else:
            violations += 1

        # Full F_{p^12} Karatsuba (54 F_p-muls) for first NUM_FP12 indices
        if i < NUM_FP12:
            C = (det_fp2(f"T-8240:{name}:C0:{i}", p), det_fp2(f"T-8240:{name}:C1:{i}", p), det_fp2(f"T-8240:{name}:C2:{i}", p))
            D = (det_fp2(f"T-8240:{name}:D0:{i}", p), det_fp2(f"T-8240:{name}:D1:{i}", p), det_fp2(f"T-8240:{name}:D2:{i}", p))
            if fp12_mul_karatsuba((A, C), (B, D), xi, p, ctr_12) == fp12_mul_schoolbook((A, C), (B, D), xi, p):
                fp12_ok += 1
            else:
                violations += 1

    return {
        f"{name}_p_bits": p.bit_length(),
        f"{name}_p_probable_prime": p_prime,
        f"{name}_karatsuba_6m_ok": kar6_ok,
        f"{name}_h3_poly_ok": h3_poly_ok,
        f"{name}_sparse_5m_ok": sparse5_ok,
        f"{name}_fp12_54m_ok": fp12_ok,
        f"{name}_kar6_fp2_muls_per_op": ctr_kar[0] // NUM_PAIRS,
        f"{name}_kar6_fp_muls_per_op": ctr_kar[1] // NUM_PAIRS,
        f"{name}_sb_fp2_muls_per_op": ctr_sb[0] // NUM_PAIRS,
        f"{name}_sparse5_fp2_muls_per_op": ctr_sp[0] // NUM_PAIRS,
        f"{name}_fp12_fp_muls_per_op": ctr_12[1] // NUM_FP12,
    }, violations


def main():
    d1, v1 = verify_tower("bls12_381", P_BLS, XI_BLS)
    d2, v2 = verify_tower("bn254", P_BN, XI_BN)
    violations = v1 + v2
    result = {
        "fp12_pairs_per_curve": NUM_FP12,
        "pairs_per_curve": NUM_PAIRS,
        "task_id": "T-8240",
        "theorem": "ECDLP.R393J0.H3",
        "violations": violations,
    }
    result.update(d1)
    result.update(d2)
    assert violations == 0, f"Violations: {result}"
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
