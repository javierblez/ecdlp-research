#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8334 (ECDLP.R401J0.H1):
F_{p^2} Frobenius conjugation law u^{4m+3} = -u for p = 3 mod 4.

Checks on BLS12-381's prime p and BN254's prime p:
  1. constructs p (381-bit BLS12-381, 254-bit BN254), certifies p = 3 mod 4
     and 20-base Miller-Rabin probable primality;
  2. verifies u^2 = -1, (a+bu)+(a-bu)=2a, (a+bu)(a-bu)=a^2+b^2 and
     (a + b u)^p == a - b u across 50 deterministic nonzero F_{p^2} elements
     on each prime.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

Z_BLS12_381 = -0xD201000000010000
R_BLS = Z_BLS12_381**4 - Z_BLS12_381**2 + 1
P_BLS = ((Z_BLS12_381 - 1) ** 2 * R_BLS) // 3 + Z_BLS12_381
U_BN254 = 4965661367192848881
P_BN = (
    36 * U_BN254**4
    + 36 * U_BN254**3
    + 24 * U_BN254**2
    + 6 * U_BN254
    + 1
)
NUM_ELEMS = 50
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


def f2_add(x, y, p):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)


def f2_sub(x, y, p):
    return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)


def f2_mul(x, y, p):
    a, b = x
    c, d = y
    return (((a * c - b * d) % p), (a * d + b * c) % p)


def f2_pow(x, e, p):
    acc = (1, 0)
    base = x
    while e > 0:
        if e & 1:
            acc = f2_mul(acc, base, p)
        base = f2_mul(base, base, p)
        e >>= 1
    return acc


def f2_conj(x, p):
    return (x[0] % p, (-x[1]) % p)


def det_fp(label, p):
    chunks = []
    nbytes = (p.bit_length() + 7) // 8
    ctr = 0
    while len(chunks) * 32 < nbytes:
        chunks.append(hashlib.sha256(f"{label}:{ctr}".encode("ascii")).digest())
        ctr += 1
    return int.from_bytes(b"".join(chunks), "big") % p


def main():
    violations = 0
    out = {
        "task_id": "T-8334",
        "theorem": "ECDLP.R401J0.H1",
        "elems_per_prime": NUM_ELEMS,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    for name, p in (("bls12_381", P_BLS), ("bn254", P_BN)):
        p_prime = is_probable_prime(p)
        p_mod4 = p % 4
        if not (p_prime and p_mod4 == 3):
            violations += 1
        u = (0, 1)
        u2 = f2_mul(u, u, p)
        u2_ok = (u2 == ((-1) % p, 0))
        frob_ok = 0
        sum_ok = 0
        prod_ok = 0
        for i in range(NUM_ELEMS):
            a = det_fp(f"T-8334:{name}:{i}:a", p)
            b = 1 + det_fp(f"T-8334:{name}:{i}:b", p - 1)
            x = (a, b)
            xc = f2_conj(x, p)
            if f2_pow(x, p, p) == xc:
                frob_ok += 1
            else:
                violations += 1
            if f2_add(x, xc, p) == ((2 * a) % p, 0):
                sum_ok += 1
            else:
                violations += 1
            prod = f2_mul(x, xc, p)
            if prod == ((a * a + b * b) % p, 0):
                prod_ok += 1
            else:
                violations += 1
        if not u2_ok:
            violations += 1
        out[f"{name}_p_bits"] = p.bit_length()
        out[f"{name}_p_mod4"] = p_mod4
        out[f"{name}_p_probable_prime"] = p_prime
        out[f"{name}_u2_eq_minus1"] = u2_ok
        out[f"{name}_frobenius_ok"] = frob_ok
        out[f"{name}_conj_sum_ok"] = sum_ok
        out[f"{name}_conj_product_ok"] = prod_ok
        if not (frob_ok == NUM_ELEMS and sum_ok == NUM_ELEMS and prod_ok == NUM_ELEMS):
            violations += 1
    out["violations"] = violations
    out["ok"] = violations == 0
    print("T-8334 Fp2 Frobenius conjugation verifier: BLS12-381 and BN254, 50 elements each.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
