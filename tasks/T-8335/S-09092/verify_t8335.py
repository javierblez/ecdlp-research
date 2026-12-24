#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8335 (ECDLP.R401J0.H2):
sextic-tower Frobenius power law and pi_p(f) = f^p verification.

Part 1: on BLS12-381's prime p and F_{p^2}=F_p[u]/(u^2+1), xi = 1+u,
computes the 5 precomputed Frobenius constants c_j = xi^{j(p-1)/6}
(j=1..5) and verifies c_j = c_1^j and distinctness.

Part 2: on the concrete p=1000003 (prime, p = 7 mod 12) tower
F_{p^2}=F_p[u]/(u^2+1), xi=1+u (certified non-square and non-cube),
F_{p^12}=F_{p^2}[w]/(w^6 - xi):
  - verifies coordinate Frobenius formula
    f^p = sum conj(f_i) * c_i * w^i with c_i = xi^{i(p-1)/6}
    matches direct tower exponentiation f^p across 50 deterministic elements;
  - verifies the sextic power law (w^j)^{6k+1} = (xi^k)^j * w^j on 25
    deterministic (j,k) pairs.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

Z_BLS12_381 = -0xD201000000010000
R_BLS = Z_BLS12_381**4 - Z_BLS12_381**2 + 1
P_BLS = ((Z_BLS12_381 - 1) ** 2 * R_BLS) // 3 + Z_BLS12_381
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


def f2_mul(x, y, p):
    a, b = x
    c, d = y
    return ((a * c - b * d) % p, (a * d + b * c) % p)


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


def f12_zero():
    return [(0, 0) for _ in range(6)]


def f12_one():
    r = [(0, 0) for _ in range(6)]
    r[0] = (1, 0)
    return r


def f12_add(a, b, p):
    return [f2_add(a[i], b[i], p) for i in range(6)]


def f12_mul(a, b, p, xi):
    out = [(0, 0) for _ in range(6)]
    for i in range(6):
        if a[i] == (0, 0):
            continue
        for j in range(6):
            if b[j] == (0, 0):
                continue
            prod = f2_mul(a[i], b[j], p)
            k = i + j
            if k >= 6:
                prod = f2_mul(prod, xi, p)
                k -= 6
            out[k] = f2_add(out[k], prod, p)
    return out


def f12_pow(a, e, p, xi):
    acc = f12_one()
    base = a
    while e > 0:
        if e & 1:
            acc = f12_mul(acc, base, p, xi)
        base = f12_mul(base, base, p, xi)
        e >>= 1
    return acc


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
        "task_id": "T-8335",
        "theorem": "ECDLP.R401J0.H2",
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    # Part 1: BLS12-381 Frobenius constants c_j = xi^{j(p-1)/6}, j=1..5.
    p = P_BLS
    p_prime = is_probable_prime(p)
    xi = (1, 1)
    # p = 6*q + 1 for BLS12-381.
    p_mod6 = p % 6
    if p_mod6 != 1:
        violations += 1
    q = (p - 1) // 6
    cs = [None] + [f2_pow(xi, j * q, p) for j in range(1, 6)]
    c1 = cs[1]
    constants_chain_ok = all(cs[j] == f2_pow(c1, j, p) for j in range(1, 6))
    constants_distinct = len(set(cs[1:])) == 5
    xi_frob_conj_ok = (f2_pow(xi, p, p) == f2_conj(xi, p))
    if not (
        p_prime and p_mod6 == 1 and constants_chain_ok
        and constants_distinct and xi_frob_conj_ok
    ):
        violations += 1
    out["bls_p_bits"] = p.bit_length()
    out["bls_p_probable_prime"] = p_prime
    out["bls_p_mod6"] = p_mod6
    out["bls_constants_chain_ok"] = constants_chain_ok
    out["bls_constants_distinct"] = constants_distinct
    out["bls_xi_frobenius_conj_ok"] = xi_frob_conj_ok
    for j in range(1, 6):
        out[f"bls_c{j}_re_hex"] = hex(cs[j][0])
        out[f"bls_c{j}_im_hex"] = hex(cs[j][1])

    # Part 2: p=1000003 tower F_{p^12}=F_{p^2}[w]/(w^6 - xi).
    sp = 1000003
    sp_prime = is_probable_prime(sp)
    sp_mod12 = sp % 12
    sp_xi = (1, 1)
    pm = sp * sp
    xi_non_square = (f2_pow(sp_xi, (pm - 1) // 2, sp) != (1, 0))
    xi_non_cube = (f2_pow(sp_xi, (pm - 1) // 3, sp) != (1, 0))
    if not (sp_prime and sp_mod12 == 7 and xi_non_square and xi_non_cube):
        violations += 1
    sq = (sp - 1) // 6
    c = [(1, 0)] + [f2_pow(sp_xi, j * sq, sp) for j in range(1, 6)]
    frob_ok = 0
    frob_total = 50
    for idx in range(frob_total):
        f = [(det_fp(f"T-8335:f:{idx}:{i}:re", sp), det_fp(f"T-8335:f:{idx}:{i}:im", sp))
             for i in range(6)]
        actual = f12_pow(f, sp, sp, sp_xi)
        predicted = [f2_mul(f2_conj(f[i], sp), c[i], sp) for i in range(6)]
        if actual == predicted:
            frob_ok += 1
        else:
            violations += 1
    # Sextic power law (w^j)^(6k+1) = (xi^k)^j * w^j.
    w = [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
    power_ok = 0
    power_total = 25
    for idx in range(power_total):
        j = 1 + (idx % 5)
        k = 1 + (idx * 7) % 19
        lhs = f12_pow(f12_pow(w, j, sp, sp_xi), 6 * k + 1, sp, sp_xi)
        scalar = f2_pow(f2_pow(sp_xi, k, sp), j, sp)
        wj = f12_pow(w, j, sp, sp_xi)
        rhs = [f2_mul(scalar, wj[i], sp) for i in range(6)]
        if lhs == rhs:
            power_ok += 1
        else:
            violations += 1

    out["small_p"] = sp
    out["small_p_mod12"] = sp_mod12
    out["small_p_probable_prime"] = sp_prime
    out["xi_non_square"] = xi_non_square
    out["xi_non_cube"] = xi_non_cube
    out["frobenius_tests"] = frob_total
    out["frobenius_comparisons_ok"] = frob_ok
    out["sextic_power_law_tests"] = power_total
    out["sextic_power_law_ok"] = power_ok
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and frob_ok == frob_total
        and power_ok == power_total
    )
    print("T-8335 sextic-tower Frobenius verifier: BLS12-381 constants + p=1000003 tower.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
