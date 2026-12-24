#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8369 (ECDLP.R403J0.H3):
closed-form 4x4 Minkowski-short BLS12 G_2 GLS kernel basis and Babai rounding.

On BLS12-381 (z = -0xd201000000010000, r = z^4 - z^2 + 1, p = ((z-1)^2 r)/3 + z):
  1. certifies 20-base Miller-Rabin probable primality of p (381-bit) and
     r (255-bit);
  2. constructs the closed-form basis B with rows
       (-z, 1, 0, 0), (0, -z, 1, 0), (0, 0, -z, 1), (-1, 0, 1, -z)
     and verifies exact determinant det(B) = r(z) by the Leibniz formula;
  3. verifies every row lies in the kernel sum(v_i z^i) = 0 (mod r(z));
  4. performs exact rational Gram-Schmidt for B and Babai nearest-plane
     rounding on target (k,0,0,0) across 100 deterministic BLS12-381 scalars
     k in [1, r-1]: checks exact Gram-Schmidt independence, integer residual
     v = (k,0,0,0) - cB, congruence sum(v_i z^i) = k (mod r), and short
     limb bounds |v_i| <= |z| and |v_i| < 2^63.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import itertools
import json
from fractions import Fraction

Z = -0xD201000000010000
ABS_Z = abs(Z)
R = Z**4 - Z**2 + 1
P = ((Z - 1) ** 2 * R) // 3 + Z
B = [
    [-Z, 1, 0, 0],
    [0, -Z, 1, 0],
    [0, 0, -Z, 1],
    [-1, 0, 1, -Z],
]
NUM_SCALARS = 100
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


def det4_leibniz(M):
    total = 0
    for perm in itertools.permutations(range(4)):
        inv = 0
        for i in range(4):
            for j in range(i + 1, 4):
                if perm[i] > perm[j]:
                    inv += 1
        prod = 1
        for i in range(4):
            prod *= M[i][perm[i]]
        total += (-1 if inv % 2 else 1) * prod
    return total


def gram_schmidt(Bmat):
    n = 4
    bstar = []
    for i in range(n):
        bi = [Fraction(x) for x in Bmat[i]]
        for j in range(i):
            num = sum(bi[k] * bstar[j][k] for k in range(n))
            den = sum(bstar[j][k] * bstar[j][k] for k in range(n))
            mu = num / den
            bi = [bi[k] - mu * bstar[j][k] for k in range(n)]
        bstar.append(bi)
    return bstar


def nearest_int(q):
    if q >= 0:
        return int(q + Fraction(1, 2))
    return -int(-q + Fraction(1, 2))


def babai_round(bstar, Bmat, target):
    v = [Fraction(x) for x in target]
    coeffs = [0, 0, 0, 0]
    for i in range(3, -1, -1):
        num = sum(v[k] * bstar[i][k] for k in range(4))
        den = sum(bstar[i][k] * bstar[i][k] for k in range(4))
        ci = nearest_int(num / den)
        coeffs[i] = ci
        v = [v[k] - ci * Bmat[i][k] for k in range(4)]
    return coeffs, v


def kernel_form(z, row):
    return sum(row[i] * (z**i) for i in range(4))


def main():
    violations = 0
    p_prime = is_probable_prime(P)
    r_prime = is_probable_prime(R)
    det_val = det4_leibniz(B)
    det_ok = (det_val == R)
    rows_kernel_ok = all(kernel_form(Z, row) % R == 0 for row in B)
    row3_neg_r_ok = (kernel_form(Z, B[3]) == -R)
    if not (r_prime and p_prime and det_ok and rows_kernel_ok and row3_neg_r_ok):
        violations += 1

    bstar = gram_schmidt(B)
    norms = [sum(x * x for x in bs) for bs in bstar]
    gs_independent_ok = all(norm != 0 for norm in norms)
    if not gs_independent_ok:
        violations += 1

    tested = 0
    integral_residual_ok = 0
    reconstruction_ok = 0
    congruence_ok = 0
    within_abs_z_ok = 0
    within_63bit_ok = 0
    max_abs_limb = 0
    for idx in range(NUM_SCALARS):
        h = hashlib.sha256(f"T-8369:k:{idx}".encode("ascii")).digest()
        k = 1 + (int.from_bytes(h, "big") % (R - 1))
        coeffs, v = babai_round(bstar, B, [k, 0, 0, 0])
        tested += 1
        if all(x.denominator == 1 for x in v):
            integral_residual_ok += 1
        else:
            violations += 1
        vint = [int(x) for x in v]
        # Exact reconstruction c*B + v = target.
        recon = [
            sum(coeffs[i] * B[i][j] for i in range(4)) + vint[j]
            for j in range(4)
        ]
        if recon == [k, 0, 0, 0]:
            reconstruction_ok += 1
        else:
            violations += 1
        val = kernel_form(Z, vint) % R
        if val == k % R:
            congruence_ok += 1
        else:
            violations += 1
        m = max(abs(x) for x in vint)
        max_abs_limb = max(max_abs_limb, m)
        if m <= ABS_Z:
            within_abs_z_ok += 1
        else:
            violations += 1
        if m < (1 << 63):
            within_63bit_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8369",
        "theorem": "ECDLP.R403J0.H3",
        "curve": "BLS12-381",
        "z_hex": hex(Z),
        "p_bits": P.bit_length(),
        "r_bits": R.bit_length(),
        "p_probable_prime": p_prime,
        "r_probable_prime": r_prime,
        "det_leibniz_equals_r": det_ok,
        "all_rows_kernel_mod_r_ok": rows_kernel_ok,
        "row3_kernel_equals_minus_r": row3_neg_r_ok,
        "gram_schmidt_independent_ok": gs_independent_ok,
        "babai_scalars_tested": tested,
        "babai_integral_residual_ok": integral_residual_ok,
        "babai_reconstruction_ok": reconstruction_ok,
        "babai_congruence_mod_r_ok": congruence_ok,
        "babai_limbs_within_abs_z_ok": within_abs_z_ok,
        "babai_limbs_within_63bit_ok": within_63bit_ok,
        "babai_max_abs_limb_hex": hex(max_abs_limb),
        "babai_max_abs_limb_bits": max_abs_limb.bit_length(),
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and tested == NUM_SCALARS
            and integral_residual_ok == NUM_SCALARS
            and reconstruction_ok == NUM_SCALARS
            and congruence_ok == NUM_SCALARS
            and within_abs_z_ok == NUM_SCALARS
            and within_63bit_ok == NUM_SCALARS
        ),
    }
    print("T-8369 BLS12-381 4x4 GLS basis determinant and Babai rounding verifier: 100 scalars.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
