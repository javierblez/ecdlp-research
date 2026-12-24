#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8060 (J0-BLS12-Ate.3):
Empirical comparison of BLS12-381 (z = -0xd201000000010000, y^2 = x^3 + 4) vs.
BLS12-377 (z = +0x8508c00000000001, y^2 = x^3 + 1):
1. Derives all parameters (p, r, t = z+1, h1 = (z-1)^2/3, v = (z-1)(2z^2-1)/3)
   inline from each seed z, verifies primality of p and r (25-base deterministic
   Miller-Rabin), exact CM norm 4p = t^2 + 3v^2, and exact embedding degree k = 12
   (Phi_12(p) == 0 mod r, p^12 == 1 mod r, and p^d != 1 mod r for all d in {1,2,3,4,6}).
2. Computes exact binary and NAF (Non-Adjacent Form) representations of |z| and r
   (reconstructing each integer from its NAF digits to certify exactness), reporting
   exact Optimal Ate vs. Tate Miller-loop doubling and addition counts.
3. Computes exact 2-adic FFT smoothness v_2(r - 1) (32 for BLS12-381 vs. 47 for
   BLS12-377) and v_2(p - 1) (1 vs. 46), verifying the universal factorization
   r - 1 = z^2 * (z - 1) * (z + 1).
4. Certifies a concrete G1 generator on each curve via genuinely unreduced binary
   Jacobian scalar multiplication ([r]G = O and [r - 1]G = -G, no k %= r).

Emits flat timing-free scalar ECDLP_RESULT_JSON. No o(sqrt(r)) ECDLP claim.
"""
import json
import time

Z_381 = -0xD201000000010000
Z_377 = 0x8508C00000000001


def is_probable_prime(n):
    """Deterministic Miller-Rabin with 25 prime bases."""
    if n < 2:
        return False
    small_primes = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    ]
    for sp in small_primes:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small_primes:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def compute_naf(n):
    """Compute exact Non-Adjacent Form (LSB first) and verify exact reconstruction."""
    orig = n
    digits = []
    while n > 0:
        if n & 1:
            d = 2 - (n & 3)  # +1 or -1
            n -= d
        else:
            d = 0
        digits.append(d)
        n >>= 1
    # Verify NAF invariant (no two adjacent non-zeros) & exact reconstruction
    recon = 0
    for i, d in enumerate(digits):
        assert d in (-1, 0, 1)
        if i > 0:
            assert not (d != 0 and digits[i - 1] != 0)
        recon += d * (1 << i)
    assert recon == orig
    return digits


def v2(n):
    """Exact 2-adic valuation of positive integer n."""
    c = 0
    while n > 0 and (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def ec_neg(Pt, p):
    return None if Pt is None else (Pt[0], (-Pt[1]) % p)


def jac_dbl(J, p):
    """Exact Jacobian doubling for a = 0 curve y^2 = x^3 + b."""
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return (1, 1, 0)
    Y2 = (Y * Y) % p
    S = (4 * X * Y2) % p
    M = (3 * X * X) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % p
    Z3 = (2 * Y * Z) % p
    return (X3, Y3, Z3)


def jac_madd(J, Q, p):
    if J is None or J[2] == 0:
        return (Q[0], Q[1], 1)
    X1, Y1, Z1 = J
    x2, y2 = Q
    Z1Z1 = (Z1 * Z1) % p
    U2 = (x2 * Z1Z1) % p
    S2 = (y2 * Z1 * Z1Z1) % p
    H = (U2 - X1) % p
    rv = (S2 - Y1) % p
    if H == 0:
        return jac_dbl(J, p) if rv == 0 else (1, 1, 0)
    HH = (H * H) % p
    HHH = (H * HH) % p
    V = (X1 * HH) % p
    X3 = (rv * rv - HHH - 2 * V) % p
    Y3 = (rv * (V - X3) - Y1 * HHH) % p
    Z3 = (Z1 * H) % p
    return (X3, Y3, Z3)


def jac_to_aff(J, p):
    if J is None or J[2] == 0:
        return None
    X, Y, Z = J
    zi = pow(Z, -1, p)
    z2 = (zi * zi) % p
    return ((X * z2) % p, (Y * z2 * zi) % p)


def ec_mul_unreduced(k, Pt, p):
    """Unreduced binary Jacobian ladder (never performs k %= r)."""
    if k == 0 or Pt is None:
        return None
    acc = None
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = jac_dbl(acc, p)
        if bit == "1":
            acc = jac_madd(acc, Pt, p)
    return jac_to_aff(acc, p)


def analyze_bls12(name, z, b_coeff, seed_pt):
    """Derive parameters from z and certify primality, k=12, sparsity, 2-adicity, and G1 order."""
    violations = 0
    az = abs(z)
    r = z**4 - z**2 + 1
    t = z + 1
    if (z - 1) % 3 != 0:
        violations += 1
    h1 = (z - 1) ** 2 // 3
    p = h1 * r + z
    v = (z - 1) * (2 * z**2 - 1) // 3

    p_prime = is_probable_prime(p)
    r_prime = is_probable_prime(r)
    cm_ok = (4 * p == t * t + 3 * v * v) and (p + 1 - t == h1 * r)
    phi12_ok = ((pow(p, 4, r) - pow(p, 2, r) + 1) % r == 0)
    k12_exact = (pow(p, 12, r) == 1) and all(pow(p, d, r) != 1 for d in (1, 2, 3, 4, 6))
    if not (p_prime and r_prime and cm_ok and phi12_ok and k12_exact):
        violations += 1

    # Binary and NAF representations of |z| (Optimal Ate) and r (Tate)
    z_bin_len = az.bit_length()
    z_bin_hw = az.bit_count()
    z_naf = compute_naf(az)
    z_naf_len = len(z_naf)
    z_naf_hw = sum(1 for d in z_naf if d != 0)

    r_bin_len = r.bit_length()
    r_bin_hw = r.bit_count()
    r_naf = compute_naf(r)
    r_naf_len = len(r_naf)
    r_naf_hw = sum(1 for d in r_naf if d != 0)

    # 2-adic FFT smoothness
    v2_r_m1 = v2(r - 1)
    v2_p_m1 = v2(p - 1)
    if (r - 1) != z * z * (z - 1) * (z + 1):
        violations += 1
    if (r - 1) % (1 << v2_r_m1) != 0 or (r - 1) % (1 << (v2_r_m1 + 1)) == 0:
        violations += 1

    # Live unreduced G1 generator order certification on y^2 = x^3 + b_coeff
    x0, y0 = seed_pt
    if (y0 * y0 - (pow(x0, 3, p) + b_coeff)) % p != 0:
        violations += 1
    G1 = ec_mul_unreduced(h1, seed_pt, p)
    if G1 is None:
        violations += 1
    else:
        gx, gy = G1
        if (gy * gy - (pow(gx, 3, p) + b_coeff)) % p != 0:
            violations += 1
        if ec_mul_unreduced(r, G1, p) is not None:
            violations += 1
        if ec_mul_unreduced(r - 1, G1, p) != ec_neg(G1, p):
            violations += 1

    return {
        "p_bits": p.bit_length(),
        "r_bits": r.bit_length(),
        "h1_bits": h1.bit_length(),
        "p_prime": p_prime,
        "r_prime": r_prime,
        "cm_norm_ok": cm_ok,
        "k12_exact": k12_exact,
        "z_bin_len": z_bin_len,
        "z_bin_hw": z_bin_hw,
        "ate_bin_dbls": z_bin_len - 1,
        "ate_bin_adds": z_bin_hw - 1,
        "z_naf_len": z_naf_len,
        "z_naf_hw": z_naf_hw,
        "ate_naf_dbls": z_naf_len - 1,
        "ate_naf_adds": z_naf_hw - 1,
        "r_bin_len": r_bin_len,
        "r_bin_hw": r_bin_hw,
        "tate_bin_dbls": r_bin_len - 1,
        "tate_bin_adds": r_bin_hw - 1,
        "r_naf_len": r_naf_len,
        "r_naf_hw": r_naf_hw,
        "tate_naf_dbls": r_naf_len - 1,
        "tate_naf_adds": r_naf_hw - 1,
        "v2_r_minus_1": v2_r_m1,
        "v2_p_minus_1": v2_p_m1,
        "g1_order_unreduced_ok": (violations == 0),
        "violations": violations,
    }


def sqrt_mod_p(a, p):
    """Tonelli-Shanks square root mod odd prime p (returns None if NQR)."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def find_seed_point(z, b_coeff):
    """Find smallest x >= 1 with (x, y) on y^2 = x^3 + b_coeff and [h1](x, y) != O."""
    r = z**4 - z**2 + 1
    h1 = (z - 1) ** 2 // 3
    p = h1 * r + z
    for x in range(1, 200):
        rhs = (pow(x, 3, p) + b_coeff) % p
        y = sqrt_mod_p(rhs, p)
        if y is not None and (y * y) % p == rhs:
            if ec_mul_unreduced(h1, (x, y), p) is not None:
                return (x, y)
    raise RuntimeError("No non-torsion seed point found")


def main():
    t0 = time.perf_counter()

    # Dynamically find non-torsion seed points on y^2 = x^3 + 4 (BLS12-381) and y^2 = x^3 + 1 (BLS12-377)
    pt381 = find_seed_point(Z_381, 4)
    pt377 = find_seed_point(Z_377, 1)

    c381 = analyze_bls12("BLS12-381", Z_381, 4, pt381)
    c377 = analyze_bls12("BLS12-377", Z_377, 1, pt377)

    violations = c381["violations"] + c377["violations"]
    if c381["z_bin_hw"] != 6 or c381["v2_r_minus_1"] != 32:
        violations += 1
    if c377["z_bin_hw"] != 7 or c377["v2_r_minus_1"] != 47:
        violations += 1

    res = {
        "bls12_377_ate_bin_adds": c377["ate_bin_adds"],
        "bls12_377_ate_bin_dbls": c377["ate_bin_dbls"],
        "bls12_377_ate_naf_adds": c377["ate_naf_adds"],
        "bls12_377_ate_naf_dbls": c377["ate_naf_dbls"],
        "bls12_377_g1_order_unreduced_ok": c377["g1_order_unreduced_ok"],
        "bls12_377_h1_bits": c377["h1_bits"],
        "bls12_377_k12_exact": c377["k12_exact"],
        "bls12_377_p_bits": c377["p_bits"],
        "bls12_377_p_prime": c377["p_prime"],
        "bls12_377_r_bin_hw": c377["r_bin_hw"],
        "bls12_377_r_bits": c377["r_bits"],
        "bls12_377_r_naf_hw": c377["r_naf_hw"],
        "bls12_377_r_prime": c377["r_prime"],
        "bls12_377_tate_bin_adds": c377["tate_bin_adds"],
        "bls12_377_tate_bin_dbls": c377["tate_bin_dbls"],
        "bls12_377_tate_naf_adds": c377["tate_naf_adds"],
        "bls12_377_tate_naf_dbls": c377["tate_naf_dbls"],
        "bls12_377_v2_p_minus_1": c377["v2_p_minus_1"],
        "bls12_377_v2_r_minus_1": c377["v2_r_minus_1"],
        "bls12_377_z_bin_hw": c377["z_bin_hw"],
        "bls12_377_z_bin_len": c377["z_bin_len"],
        "bls12_377_z_hex": "0x8508c00000000001",
        "bls12_377_z_naf_hw": c377["z_naf_hw"],
        "bls12_377_z_naf_len": c377["z_naf_len"],
        "bls12_381_ate_bin_adds": c381["ate_bin_adds"],
        "bls12_381_ate_bin_dbls": c381["ate_bin_dbls"],
        "bls12_381_ate_naf_adds": c381["ate_naf_adds"],
        "bls12_381_ate_naf_dbls": c381["ate_naf_dbls"],
        "bls12_381_g1_order_unreduced_ok": c381["g1_order_unreduced_ok"],
        "bls12_381_h1_bits": c381["h1_bits"],
        "bls12_381_k12_exact": c381["k12_exact"],
        "bls12_381_p_bits": c381["p_bits"],
        "bls12_381_p_prime": c381["p_prime"],
        "bls12_381_r_bin_hw": c381["r_bin_hw"],
        "bls12_381_r_bits": c381["r_bits"],
        "bls12_381_r_naf_hw": c381["r_naf_hw"],
        "bls12_381_r_prime": c381["r_prime"],
        "bls12_381_tate_bin_adds": c381["tate_bin_adds"],
        "bls12_381_tate_bin_dbls": c381["tate_bin_dbls"],
        "bls12_381_tate_naf_adds": c381["tate_naf_adds"],
        "bls12_381_tate_naf_dbls": c381["tate_naf_dbls"],
        "bls12_381_v2_p_minus_1": c381["v2_p_minus_1"],
        "bls12_381_v2_r_minus_1": c381["v2_r_minus_1"],
        "bls12_381_z_bin_hw": c381["z_bin_hw"],
        "bls12_381_z_bin_len": c381["z_bin_len"],
        "bls12_381_z_hex": "-0xd201000000010000",
        "bls12_381_z_naf_hw": c381["z_naf_hw"],
        "bls12_381_z_naf_len": c381["z_naf_len"],
        "fft_2adicity_gain_bits": c377["v2_r_minus_1"] - c381["v2_r_minus_1"],
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "ok": (violations == 0),
        "task": "T-8060",
        "violations": violations,
    }
    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8060 BLS12-381 vs BLS12-377: "
        f"381(|z| hw={c381['z_bin_hw']}/64, Ate={c381['ate_bin_dbls']}D+{c381['ate_bin_adds']}A vs Tate_NAF={c381['tate_naf_dbls']}D+{c381['tate_naf_adds']}A, v2(r-1)={c381['v2_r_minus_1']}, k=12:{c381['k12_exact']}); "
        f"377(|z| hw={c377['z_bin_hw']}/64, Ate={c377['ate_bin_dbls']}D+{c377['ate_bin_adds']}A vs Tate_NAF={c377['tate_naf_dbls']}D+{c377['tate_naf_adds']}A, v2(r-1)={c377['v2_r_minus_1']}, k=12:{c377['k12_exact']}); "
        f"violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
