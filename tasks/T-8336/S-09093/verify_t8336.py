#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8336 (ECDLP.R401J0.H3):
p^2-Frobenius companion-matrix action on 4D GLS scalars modulo Phi_12(p).

Over BLS12-381 and BN254 (named curves required by the task), builds p and r:
  BLS12-381: z=-0xd201000000010000, r=z^4-z^2+1, p=((z-1)^2 r)/3+z
  BN254:     u=4965661367192848881, p=36u^4+36u^3+24u^2+6u+1,
             r=36u^4+36u^3+18u^2+6u+1
and verifies on each curve:
  1. 20-base Miller-Rabin probable primality of p and r;
  2. p^6 + 1 = (p^2 + 1)*(p^4 - p^2 + 1) exactly and
     r | Phi_12(p) = p^4 - p^2 + 1;
  3. across 50 deterministic random 4D GLS scalar vectors (k0..k3):
       (k0 + k1 p + k2 p^2 + k3 p^3) p^2
       == -k2 + (-k3) p + (k0 + k2) p^2 + (k1 + k3) p^3  (mod r),
     and the associated exact companion identity modulo r holds with
     (k2 + k3 p)*Phi_12(p) == 0 mod r.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

Z_BLS = -0xD201000000010000
R_BLS = Z_BLS**4 - Z_BLS**2 + 1
P_BLS = ((Z_BLS - 1) ** 2 * R_BLS) // 3 + Z_BLS
U_BN = 4965661367192848881
P_BN = 36 * U_BN**4 + 36 * U_BN**3 + 24 * U_BN**2 + 6 * U_BN + 1
R_BN = 36 * U_BN**4 + 36 * U_BN**3 + 18 * U_BN**2 + 6 * U_BN + 1
NUM_SHIFTS = 50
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


def det_mod(label, mod_val):
    chunks = []
    nbytes = (mod_val.bit_length() + 7) // 8
    ctr = 0
    while len(chunks) * 32 < nbytes:
        chunks.append(hashlib.sha256(f"{label}:{ctr}".encode("ascii")).digest())
        ctr += 1
    return int.from_bytes(b"".join(chunks), "big") % mod_val


def main():
    violations = 0
    out = {
        "task_id": "T-8336",
        "theorem": "ECDLP.R401J0.H3",
        "shifts_per_curve": NUM_SHIFTS,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    for name, p, r in (("bls12_381", P_BLS, R_BLS), ("bn254", P_BN, R_BN)):
        p_prime = is_probable_prime(p)
        r_prime = is_probable_prime(r)
        phi12 = p**4 - p**2 + 1
        p6_factor_ok = (p**6 + 1 == (p**2 + 1) * phi12)
        r_divides_phi12 = (phi12 % r == 0)
        shifts_ok = 0
        companion_mod_r_ok = 0
        for idx in range(NUM_SHIFTS):
            k0 = det_mod(f"T-8336:{name}:{idx}:k0", r)
            k1 = det_mod(f"T-8336:{name}:{idx}:k1", r)
            k2 = det_mod(f"T-8336:{name}:{idx}:k2", r)
            k3 = det_mod(f"T-8336:{name}:{idx}:k3", r)
            lhs_scalar = (
                k0 + k1 * p + k2 * p**2 + k3 * p**3
            ) % r
            lhs_shift = (lhs_scalar * p**2) % r
            rhs_shift = (
                -k2 - k3 * p + (k0 + k2) * p**2 + (k1 + k3) * p**3
            ) % r
            if lhs_shift == rhs_shift:
                shifts_ok += 1
            else:
                violations += 1
            comp_lhs = (
                ((k0 + k1 * p + k2 * p**2 + k3 * p**3) * p**2
                 - (-k2 - k3 * p + (k0 + k2) * p**2 + (k1 + k3) * p**3))
                - (k2 + k3 * p) * phi12
            ) % r
            if comp_lhs == 0:
                companion_mod_r_ok += 1
            else:
                violations += 1
        if not (p_prime and r_prime and p6_factor_ok and r_divides_phi12):
            violations += 1
        if shifts_ok != NUM_SHIFTS or companion_mod_r_ok != NUM_SHIFTS:
            violations += 1
        out[f"{name}_p_bits"] = p.bit_length()
        out[f"{name}_r_bits"] = r.bit_length()
        out[f"{name}_p_probable_prime"] = p_prime
        out[f"{name}_r_probable_prime"] = r_prime
        out[f"{name}_p6_plus1_factorization_ok"] = p6_factor_ok
        out[f"{name}_r_divides_phi12"] = r_divides_phi12
        out[f"{name}_scalar_shifts_by_p2_ok"] = shifts_ok
        out[f"{name}_companion_identity_mod_r_ok"] = companion_mod_r_ok

    out["violations"] = violations
    out["ok"] = violations == 0
    print("T-8336 p^2 companion-matrix GLS scalar shift verifier: BLS12-381 and BN254, 50 shifts each.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
