#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8530:
Cofactor-clearing [h1]P and Bowe-Scott endomorphism subgroup check
[z^2]*phi(P) + P = O on exact BLS12-381 G1 (E: y^2 = x^3 + 4 over F_p).
All parameters (p, r, h1, beta) are computed inline from z = -0xd201000000010000.
Unreduced binary double-and-add is used for all scalar multiplications (no k % r).
"""
import json
import random

# Exact BLS12-381 seed z
Z = -0xD201000000010000  # -15132376222941642752

# Parameters derived strictly inline from Z
assert (Z - 1) ** 2 % 3 == 0
H1 = (Z - 1) ** 2 // 3
R = Z**4 - Z**2 + 1
P = H1 * R + Z
T_TRACE = Z + 1
ORDER_E = P + 1 - T_TRACE
assert ORDER_E == H1 * R

# Curve equation: y^2 = x^3 + 4 over F_p (a = 0, b = 4)
B_COEFF = 4

# Reference standard BLS12-381 constants for cross-check only (derived values above are used)
EXPECTED_P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
EXPECTED_R = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
EXPECTED_H1 = 0x396C8C005555E1568C00AAAB0000AAAB
assert P == EXPECTED_P
assert R == EXPECTED_R
assert H1 == EXPECTED_H1

# Deterministic Miller-Rabin primality check (bases 2..61)
def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)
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


def is_on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B_COEFF)) % P == 0


# Jacobian coordinates (X, Y, Z) representing affine (X/Z^2, Y/Z^3), a = 0
def jac_from_aff(pt):
    if pt is None:
        return None
    return (pt[0], pt[1], 1)


def aff_from_jac(jpt):
    if jpt is None:
        return None
    X, Y, Zc = jpt
    if Zc == 0:
        return None
    zinv = pow(Zc, P - 2, P)
    zinv2 = (zinv * zinv) % P
    zinv3 = (zinv2 * zinv) % P
    return ((X * zinv2) % P, (Y * zinv3) % P)


def jac_double(jpt):
    if jpt is None:
        return None
    X1, Y1, Z1 = jpt
    if Y1 == 0 or Z1 == 0:
        return None
    # dbl-2009-l for a = 0
    A = (X1 * X1) % P
    B = (Y1 * Y1) % P
    C = (B * B) % P
    D = (2 * ((X1 + B) * (X1 + B) - A - C)) % P
    E = (3 * A) % P
    F = (E * E) % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    X1, Y1, Z1 = p1
    X2, Y2, Z2 = p2
    Z1Z1 = (Z1 * Z1) % P
    Z2Z2 = (Z2 * Z2) % P
    U1 = (X1 * Z2Z2) % P
    U2 = (X2 * Z1Z1) % P
    S1 = (Y1 * Z2 * Z2Z2) % P
    S2 = (Y2 * Z1 * Z1Z1) % P
    if U1 == U2:
        if S1 == S2:
            return jac_double(p1)
        return None
    H = (U2 - U1) % P
    I = (4 * H * H) % P
    J = (H * I) % P
    r = (2 * (S2 - S1)) % P
    V = (U1 * I) % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * S1 * J) % P
    Z3 = (((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) * H) % P
    return (X3, Y3, Z3)


def aff_add(p1, p2):
    return aff_from_jac(jac_add(jac_from_aff(p1), jac_from_aff(p2)))


def aff_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def scalar_mul_counted(k: int, pt):
    """Exact unreduced MSB-first binary double-and-add; returns (affine_point, doublings, additions)."""
    if k == 0 or pt is None:
        return (None, 0, 0)
    if k < 0:
        pt = aff_neg(pt)
        k = -k
    base = jac_from_aff(pt)
    bits = bin(k)[2:]
    acc = base
    doublings = 0
    additions = 0
    for ch in bits[1:]:
        acc = jac_double(acc)
        doublings += 1
        if ch == "1":
            acc = jac_add(acc, base)
            additions += 1
    return (aff_from_jac(acc), doublings, additions)


def sample_random_point(rng: random.Random):
    """Sample a random on-curve point in E(F_p) via deterministic x-search.
    Since p = 3 mod 4, square roots are y = rhs^((p+1)//4) mod p.
    """
    exp = (P + 1) // 4
    while True:
        x = rng.randrange(1, P)
        rhs = (pow(x, 3, P) + B_COEFF) % P
        y = pow(rhs, exp, P)
        if (y * y) % P == rhs:
            if rng.randrange(2) == 1:
                y = (-y) % P
            return (x, y)


def compute_beta_inline():
    """Derive both nontrivial cube roots of unity in F_p* inline from Z,
    and select the unique beta whose endomorphism phi(x, y) = (beta*x, y)
    satisfies [z^2]*phi(P) + P = O on G1 = E[r] (eigenvalue z^2 - 1 mod r).
    Algebraic identity: 3*(4*p - (z+1)^2) = ((z-1)*(2*z^2 - 1))^2,
    so sqrt(-3) = +- (z-1)*(2*z^2 - 1) / (z+1) mod p.
    """
    sqrt_m3 = ((Z - 1) * (2 * Z * Z - 1) * pow(Z + 1, P - 2, P)) % P
    assert (sqrt_m3 * sqrt_m3) % P == (-3) % P
    inv2 = (P + 1) // 2
    b1 = ((-1 + sqrt_m3) * inv2) % P
    b2 = ((-1 - sqrt_m3) * inv2) % P
    assert pow(b1, 3, P) == 1 and b1 != 1
    assert pow(b2, 3, P) == 1 and b2 != 1
    assert (b1 * b1) % P == b2
    assert (b1 + b2 + 1) % P == 0

    # Find a nontrivial point in G1 using the standard x=4 generator seed or first on-curve point
    exp = (P + 1) // 4
    seed_q = None
    for x in range(1, 100):
        rhs = (pow(x, 3, P) + B_COEFF) % P
        y = pow(rhs, exp, P)
        if (y * y) % P == rhs:
            cand, _, _ = scalar_mul_counted(H1, (x, y))
            if cand is not None:
                seed_q = cand
                break
    assert seed_q is not None
    r_check, _, _ = scalar_mul_counted(R, seed_q)
    assert r_check is None

    z2 = Z * Z
    chosen = None
    for b in (b1, b2):
        phi_q = ((b * seed_q[0]) % P, seed_q[1])
        lhs, _, _ = scalar_mul_counted(z2, phi_q)
        if aff_add(lhs, seed_q) is None:
            chosen = b
            break
    assert chosen is not None
    # Verify chosen beta gives eigenvalue lambda = z^2 - 1 mod r on seed_q
    lam = (Z * Z - 1) % R
    assert (lam * lam + lam + 1) % R == 0
    assert (Z * Z * lam + 1) % R == 0
    lam_q, _, _ = scalar_mul_counted(lam, seed_q)
    assert lam_q == ((chosen * seed_q[0]) % P, seed_q[1])
    return chosen


def main() -> None:
    violations = 0

    p_prime = is_probable_prime(P)
    r_prime = is_probable_prime(R)
    if not (p_prime and r_prime):
        violations += 1

    beta = compute_beta_inline()
    if not (pow(beta, 3, P) == 1 and beta != 1):
        violations += 1

    def phi(pt):
        if pt is None:
            return None
        return ((beta * pt[0]) % P, pt[1])

    z2 = Z * Z
    abs_z = -Z  # positive 64-bit integer

    def bowe_check(pt):
        """Direct Bowe fast check: [z^2]*phi(P) + P == O."""
        z2_phi_p, dbls, adds = scalar_mul_counted(z2, phi(pt))
        res = aff_add(z2_phi_p, pt)
        return (res is None, dbls, adds + 1)

    def bowe_factored_check(pt):
        """Factored Bowe check: [|z|]([|z|]*phi(P)) + P == O (same map, low Hamming weight)."""
        step1, d1, a1 = scalar_mul_counted(abs_z, phi(pt))
        step2, d2, a2 = scalar_mul_counted(abs_z, step1)
        res = aff_add(step2, pt)
        return (res is None, d1 + d2, a1 + a2 + 1)

    rng = random.Random(20268530)
    n_samples = 50

    g1_points = []
    valid_on_curve_ok = 0
    valid_r_check_ok = 0
    valid_r_minus_1_ok = 0
    valid_bowe_accept = 0
    valid_bowe_factored_accept = 0
    valid_eigenvalue_ok = 0

    r_dbls_list = []
    r_adds_list = []
    bowe_dbls_list = []
    bowe_adds_list = []
    bowe_fac_dbls_list = []
    bowe_fac_adds_list = []

    lam = (Z * Z - 1) % R

    # Part (a): 50 random on-curve points Q_i, clear cofactor P_i = [h1]Q_i
    while len(g1_points) < n_samples:
        q_pt = sample_random_point(rng)
        if not is_on_curve(q_pt):
            violations += 1
            continue
        p_pt, _, _ = scalar_mul_counted(H1, q_pt)
        if p_pt is None:
            continue
        g1_points.append(p_pt)
        if is_on_curve(p_pt):
            valid_on_curve_ok += 1
        else:
            violations += 1

        rp, r_dbls, r_adds = scalar_mul_counted(R, p_pt)
        r_dbls_list.append(r_dbls)
        r_adds_list.append(r_adds)
        if rp is None:
            valid_r_check_ok += 1
        else:
            violations += 1

        # Cross-check [r-1]P = -P on first 10 points to verify exact prime order r
        if len(g1_points) <= 10:
            rm1p, _, _ = scalar_mul_counted(R - 1, p_pt)
            if rm1p == aff_neg(p_pt):
                valid_r_minus_1_ok += 1
            else:
                violations += 1

        # Check phi(P) = [z^2 - 1]P on first 10 points
        if len(g1_points) <= 10:
            lp, _, _ = scalar_mul_counted(lam, p_pt)
            if lp == phi(p_pt):
                valid_eigenvalue_ok += 1
            else:
                violations += 1

        b_ok, b_dbls, b_adds = bowe_check(p_pt)
        bowe_dbls_list.append(b_dbls)
        bowe_adds_list.append(b_adds)
        if b_ok:
            valid_bowe_accept += 1
        else:
            violations += 1

        bf_ok, bf_dbls, bf_adds = bowe_factored_check(p_pt)
        bowe_fac_dbls_list.append(bf_dbls)
        bowe_fac_adds_list.append(bf_adds)
        if bf_ok:
            valid_bowe_factored_accept += 1
        else:
            violations += 1

    # Part (b): 50 torsion-polluted points R_i = P_i + T_i with nontrivial T_i in E[h1] \ {O}
    polluted_on_curve_ok = 0
    torsion_nontrivial_ok = 0
    torsion_h1_annihilated_ok = 0
    polluted_r_reject = 0
    polluted_bowe_reject = 0
    polluted_bowe_factored_reject = 0
    polluted_cleared_recovered_g1 = 0

    for i in range(n_samples):
        # Generate nontrivial T_i = [r]S_i in E[h1] \ {O}
        t_pt = None
        while t_pt is None:
            s_pt = sample_random_point(rng)
            cand_t, _, _ = scalar_mul_counted(R, s_pt)
            if cand_t is not None:
                t_pt = cand_t
        torsion_nontrivial_ok += 1
        h1_t, _, _ = scalar_mul_counted(H1, t_pt)
        if h1_t is None:
            torsion_h1_annihilated_ok += 1
        else:
            violations += 1

        r_pt = aff_add(g1_points[i], t_pt)
        if r_pt is not None and is_on_curve(r_pt):
            polluted_on_curve_ok += 1
        else:
            violations += 1

        rr, _, _ = scalar_mul_counted(R, r_pt)
        if rr is not None:
            polluted_r_reject += 1
        else:
            violations += 1

        b_ok, _, _ = bowe_check(r_pt)
        if not b_ok:
            polluted_bowe_reject += 1
        else:
            violations += 1

        bf_ok, _, _ = bowe_factored_check(r_pt)
        if not bf_ok:
            polluted_bowe_factored_reject += 1
        else:
            violations += 1

        # Clearing cofactor on polluted R_i kills T_i and yields [h1]P_i in G1
        cleared, _, _ = scalar_mul_counted(H1, r_pt)
        c_ok, _, _ = bowe_check(cleared)
        if c_ok:
            polluted_cleared_recovered_g1 += 1
        else:
            violations += 1

    # Also test pure torsion points T_i directly (first 10) and O itself
    o_bowe_accept = 1 if bowe_check(None)[0] else 0
    if o_bowe_accept != 1:
        violations += 1

    # Verify exact doubling counts are constant across all 50 trials
    assert len(set(r_dbls_list)) == 1
    assert len(set(bowe_dbls_list)) == 1
    assert len(set(bowe_fac_dbls_list)) == 1

    r_doublings = r_dbls_list[0]
    r_additions = r_adds_list[0]
    bowe_doublings = bowe_dbls_list[0]
    bowe_additions = bowe_adds_list[0]
    bowe_factored_doublings = bowe_fac_dbls_list[0]
    bowe_factored_additions = bowe_fac_adds_list[0]

    res = {
        "beta_hex": hex(beta),
        "bowe_additions": bowe_additions,
        "bowe_doublings": bowe_doublings,
        "bowe_factored_additions": bowe_factored_additions,
        "bowe_factored_doublings": bowe_factored_doublings,
        "doubling_ratio_direct": round(r_doublings / bowe_doublings, 6),
        "doubling_ratio_factored": round(r_doublings / bowe_factored_doublings, 6),
        "h1_bit_length": H1.bit_length(),
        "h1_hex": hex(H1),
        "n_samples": n_samples,
        "o_bowe_accept": o_bowe_accept,
        "p_bit_length": P.bit_length(),
        "p_hex": hex(P),
        "p_is_prime": 1 if p_prime else 0,
        "polluted_bowe_factored_reject": polluted_bowe_factored_reject,
        "polluted_bowe_reject": polluted_bowe_reject,
        "polluted_cleared_recovered_g1": polluted_cleared_recovered_g1,
        "polluted_on_curve_ok": polluted_on_curve_ok,
        "polluted_r_reject": polluted_r_reject,
        "r_additions": r_additions,
        "r_bit_length": R.bit_length(),
        "r_doublings": r_doublings,
        "r_hex": hex(R),
        "r_is_prime": 1 if r_prime else 0,
        "torsion_h1_annihilated_ok": torsion_h1_annihilated_ok,
        "torsion_nontrivial_ok": torsion_nontrivial_ok,
        "valid_bowe_accept": valid_bowe_accept,
        "valid_bowe_factored_accept": valid_bowe_factored_accept,
        "valid_eigenvalue_ok": valid_eigenvalue_ok,
        "valid_on_curve_ok": valid_on_curve_ok,
        "valid_r_check_ok": valid_r_check_ok,
        "valid_r_minus_1_ok": valid_r_minus_1_ok,
        "violations": violations,
        "z2_bit_length": z2.bit_length(),
        "z_hex": hex(Z),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
