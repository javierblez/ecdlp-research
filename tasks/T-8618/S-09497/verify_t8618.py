#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8618 (R408J0.3).

Verifies the cubic-twist symmetric invariants and quadratic-twist order product
identities formalized in ECDLP.R408J0.H3 (T8618CubicQuadraticTwist.lean):
  - Eisenstein norm N(a, b) = a^2 - a*b + b^2 = p, traces:
      t0 = 2a - b,  t2 = -a - b,  t4 = -a + 2b
  - Cubic-twist symmetric invariants:
      t0 + t2 + t4 = 0
      t0^2 + t2^2 + t4^2 = 6*p
      t0*t2 + t2*t4 + t4*t0 = -3*p
      t0^4 + t2^4 + t4^4 = 18*p^2
      N(pi - 1) + N(omega*pi - 1) + N(omega^2*pi - 1) = 3*(p + 1)
  - Quadratic-twist order product:
      N(a - 1, b) * N(-a - 1, -b) = (p + 1)^2 - t0^2 = (p - 1)^2 + 3*b^2
    and analogous identities for all 3 quadratic-twist pairs, summing to 3*(p^2 + 1).

Tests:
  1. First 20 primes p == 1 (mod 6) above 1000: exact Legendre-symbol point counts
     on all 6 sextic twists y^2 = x^3 + g^i matched against Cornacchia's (a, b).
  2. Exact secp256k1 (y^2 = x^3 + 7): exact Eisenstein Frobenius (a, b) extracted
     from (p, n), all algebraic invariants verified, and all 6 sextic twists
     E_{7*g^i}(F_p) certified via unreduced Jacobian scalar multiplication
     [M_i]P_i = O and [M_i - 1]P_i = -P_i.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON.
"""
import json
import math
import sys
import time

# Exact secp256k1 parameters
SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_G = (SECP_GX, SECP_GY)


def eisenstein_norm(a, b):
    return a * a - a * b + b * b


def eisenstein_trace(a, b):
    return 2 * a - b


def cubic_traces(a, b):
    return (2 * a - b, -a - b, -a + 2 * b)


def is_prime_small(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_factors(n):
    facs = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs.add(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs.add(n)
    return facs


def smallest_primitive_root(p):
    phi = p - 1
    facs = prime_factors(phi)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g
    raise RuntimeError(f"No primitive root for {p}")


def legendre(a, p):
    v = pow(a % p, (p - 1) // 2, p)
    if v == p - 1:
        return -1
    return v


def count_points_j0(p, c):
    total = p + 1
    for x in range(p):
        total += legendre(x * x * x + c, p)
    return total


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        if (r * r) % p == n:
            return r
        raise ValueError("Non-residue")
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_eisenstein(p):
    """Find (a, b) with a^2 - a*b + b^2 = p for prime p == 1 (mod 6)."""
    r0 = tonelli_shanks(p - 3, p)
    # Lift r0^2 == -3 (mod p) to r0^2 == -3 (mod 4*p)
    if r0 % 2 == 0:
        r0 = p - r0
    r0 = r0 % (2 * p)
    if r0 > 2 * p:
        r0 = 4 * p - r0
    # Cornacchia descent for 4*p = u^2 + 3*v^2
    a_prev, a_curr = 2 * p, r0
    limit = math.isqrt(4 * p)
    while a_curr > limit:
        a_prev, a_curr = a_curr, a_prev % a_curr
    u = a_curr
    rem = 4 * p - u * u
    if rem % 3 != 0:
        raise RuntimeError(f"Cornacchia failed divisibility for p={p}")
    v2 = rem // 3
    v = math.isqrt(v2)
    if v * v != v2:
        raise RuntimeError(f"Cornacchia failed square check for p={p}")
    # Ensure u + v is even (always true since u^2 + 3v^2 = 4p => u == v mod 2)
    a = (u + v) // 2
    b = v
    if eisenstein_norm(a, b) != p:
        raise RuntimeError(f"Norm mismatch for p={p}")
    return (a, b)


def unit_associates(a, b):
    """Return the 6 unit associates zeta_6^k * (a + b*omega) for k = 0..5.
    Here omega^2 + omega + 1 = 0 and zeta_6 = 1 + omega:
      k=0:  1        * (a, b) = (a, b)
      k=1:  (1+w)    * (a, b) = (a - b, a)
      k=2:  w        * (a, b) = (-b, a - b)
      k=3: -1        * (a, b) = (-a, -b)
      k=4: -(1+w)    * (a, b) = (b - a, -a)
      k=5: -w        * (a, b) = (b, b - a)
    """
    return [
        (a, b),
        (a - b, a),
        (-b, a - b),
        (-a, -b),
        (b - a, -a),
        (b, b - a),
    ]


# Unreduced Jacobian elliptic curve arithmetic for y^2 = x^3 + c (mod P)
def on_curve_p(pt, c, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + c)) % p == 0


def aff_neg_p(pt, p):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def jac_dbl_p(X, Y, Z, p):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    A = (X * X) % p
    B = (Y * Y) % p
    C = (B * B) % p
    D = (2 * ((X + B) * (X + B) - A - C)) % p
    E = (3 * A) % p
    F = (E * E) % p
    X3 = (F - 2 * D) % p
    Y3 = (E * (D - X3) - 8 * C) % p
    Z3 = (2 * Y * Z) % p
    return (X3, Y3, Z3)


def jac_madd_p(X, Y, Z, x2, y2, p):
    if Z == 0:
        return (x2, y2, 1)
    Z2 = (Z * Z) % p
    U2 = (x2 * Z2) % p
    S2 = (y2 * Z % p * Z2) % p
    H = (U2 - X) % p
    r = (2 * (S2 - Y)) % p
    if H == 0:
        if r == 0:
            return jac_dbl_p(X, Y, Z, p)
        return (0, 1, 0)
    HH = (H * H) % p
    I = (4 * HH) % p
    J = (H * I) % p
    V = (X * I) % p
    X3 = (r * r - J - 2 * V) % p
    Y3 = (r * (V - X3) - 2 * Y * J) % p
    Z3 = ((Z + H) * (Z + H) - Z2 - HH) % p
    return (X3, Y3, Z3)


def jac_to_aff_p(Q, p):
    X, Y, Z = Q
    if Z == 0:
        return None
    inv = pow(Z, -1, p)
    inv2 = (inv * inv) % p
    inv3 = (inv2 * inv) % p
    return ((X * inv2) % p, (Y * inv3) % p)


def unreduced_scalar_mul(k, pt, p):
    """Exact unreduced MSB-first binary double-and-add; never reduces k."""
    if k < 0:
        return unreduced_scalar_mul(-k, aff_neg_p(pt, p), p)
    if k == 0 or pt is None:
        return None
    X, Y, Z = pt[0], pt[1], 1
    for bit in bin(k)[3:]:
        X, Y, Z = jac_dbl_p(X, Y, Z, p)
        if bit == "1":
            X, Y, Z = jac_madd_p(X, Y, Z, pt[0], pt[1], p)
    return jac_to_aff_p((X, Y, Z), p)


def find_point_secp_twist(c, p):
    for x in range(1, 200):
        rhs = (pow(x, 3, p) + c) % p
        if rhs == 0:
            continue
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs:
            return (x, y)
    raise RuntimeError(f"Failed to find point on y^2 = x^3 + {c}")


def check_algebraic_identities(a, b, p):
    """Check all H3 identities and return True iff all hold."""
    if eisenstein_norm(a, b) != p:
        return False
    t0, t2, t4 = cubic_traces(a, b)
    if t0 + t2 + t4 != 0:
        return False
    if t0 * t0 + t2 * t2 + t4 * t4 != 6 * p:
        return False
    if t0 * t2 + t2 * t4 + t4 * t0 != -3 * p:
        return False
    if t0 ** 4 + t2 ** 4 + t4 ** 4 != 18 * p * p:
        return False
    # Characteristic polynomial check
    prod_t = t0 * t2 * t4
    for tj in (t0, t2, t4):
        if tj ** 3 - 3 * p * tj - prod_t != 0:
            return False
    # Cubic order sum
    n0 = eisenstein_norm(a - 1, b)
    n2 = eisenstein_norm(-b - 1, a - b)
    n4 = eisenstein_norm(b - a - 1, -a)
    if n0 + n2 + n4 != 3 * (p + 1):
        return False
    # Quadratic twist products (all 3 pairs)
    n3 = eisenstein_norm(-a - 1, -b)
    n5 = eisenstein_norm(b - 1, b - a)
    n1 = eisenstein_norm(a - b - 1, a)
    if not (n0 * n3 == (p + 1) ** 2 - t0 * t0 == (p - 1) ** 2 + 3 * b * b):
        return False
    if not (n2 * n5 == (p + 1) ** 2 - t2 * t2 == (p - 1) ** 2 + 3 * (a - b) ** 2):
        return False
    if not (n4 * n1 == (p + 1) ** 2 - t4 * t4 == (p - 1) ** 2 + 3 * a * a):
        return False
    if n0 * n3 + n2 * n5 + n4 * n1 != 3 * (p * p + 1):
        return False
    # Hasse and lower bounds
    if not (t0 * t0 <= 4 * p and t2 * t2 <= 4 * p and t4 * t4 <= 4 * p):
        return False
    if not (n0 * n3 >= (p - 1) ** 2):
        return False
    return True


def main():
    t_start = time.perf_counter()
    violations = 0

    # Part 1: First 20 primes p == 1 (mod 6) above 1000
    primes = []
    cand = 1003
    while len(primes) < 20:
        if cand % 6 == 1 and is_prime_small(cand):
            primes.append(cand)
        cand += 2

    primes_tested = 0
    cubic_invariants_ok = 0
    quad_product_ok = 0
    all_three_quad_pairs_ok = 0
    point_count_bijection_ok = 0

    for p in primes:
        primes_tested += 1
        g = smallest_primitive_root(p)
        orders = [count_points_j0(p, pow(g, i, p)) for i in range(6)]
        traces = [p + 1 - ord_i for ord_i in orders]

        a0, b0 = cornacchia_eisenstein(p)
        assocs = unit_associates(a0, b0)
        # Orient pi = (a, b) to match E_{g^0}: y^2 = x^3 + 1
        matches = [ab for ab in assocs if eisenstein_norm(ab[0] - 1, ab[1]) == orders[0]]
        if not matches:
            violations += 1
            continue
        a, b = matches[0]

        # Verify algebraic identities for (a, b, p)
        if not check_algebraic_identities(a, b, p):
            violations += 1
            continue

        # Verify cubic-twist point counts {E_{g^0}, E_{g^2}, E_{g^4}} match (t0, t2, t4)
        ct_alg = cubic_traces(a, b)
        ct_obs = (traces[0], traces[2], traces[4])
        if sorted(ct_alg) != sorted(ct_obs):
            violations += 1
            continue

        # Verify all 6 sextic-twist orders match {N(u*pi - 1)} bijectively
        alg_orders = [eisenstein_norm(u[0] - 1, u[1]) for u in unit_associates(a, b)]
        if sorted(alg_orders) == sorted(orders):
            point_count_bijection_ok += 1
        else:
            violations += 1

        # Verify cubic symmetric invariants directly on observed point-count traces
        T0, T2, T4 = ct_obs
        if (
            T0 + T2 + T4 == 0
            and T0 * T0 + T2 * T2 + T4 * T4 == 6 * p
            and T0 * T2 + T2 * T4 + T4 * T0 == -3 * p
            and T0 ** 4 + T2 ** 4 + T4 ** 4 == 18 * p * p
            and orders[0] + orders[2] + orders[4] == 3 * (p + 1)
        ):
            cubic_invariants_ok += 1
        else:
            violations += 1

        # Verify primary quadratic-twist pair (E_{g^0}, E_{g^3}) directly from point counts
        n_pi = eisenstein_norm(a - 1, b)
        n_neg_pi = eisenstein_norm(-a - 1, -b)
        if (
            orders[0] == n_pi
            and orders[3] == n_neg_pi
            and orders[0] * orders[3] == (p + 1) ** 2 - T0 * T0 == (p - 1) ** 2 + 3 * b * b
        ):
            quad_product_ok += 1
        else:
            violations += 1

        # Verify all 3 quadratic-twist pairs (0,3), (2,5), (4,1) match
        obs_pair_prods = sorted([
            orders[0] * orders[3],
            orders[2] * orders[5],
            orders[4] * orders[1],
        ])
        alg_pair_prods = sorted([
            (p - 1) ** 2 + 3 * b * b,
            (p - 1) ** 2 + 3 * (a - b) ** 2,
            (p - 1) ** 2 + 3 * a * a,
        ])
        if obs_pair_prods == alg_pair_prods and sum(obs_pair_prods) == 3 * (p * p + 1):
            all_three_quad_pairs_ok += 1
        else:
            violations += 1

    # Part 2: Exact secp256k1 verification
    secp_g_on_curve = on_curve_p(SECP_G, 7, SECP_P)
    secp_g_order_unreduced = (
        unreduced_scalar_mul(SECP_N, SECP_G, SECP_P) is None
        and unreduced_scalar_mul(SECP_N - 1, SECP_G, SECP_P) == aff_neg_p(SECP_G, SECP_P)
    )
    if not (secp_g_on_curve and secp_g_order_unreduced):
        violations += 1

    secp_t0 = SECP_P + 1 - SECP_N
    rem_secp = 4 * SECP_P - secp_t0 * secp_t0
    secp_b_ok = (rem_secp % 3 == 0)
    secp_b = math.isqrt(rem_secp // 3) if secp_b_ok else 0
    secp_b_ok = secp_b_ok and (3 * secp_b * secp_b == rem_secp) and ((secp_t0 + secp_b) % 2 == 0)
    secp_a = (secp_t0 + secp_b) // 2
    secp_norm_ok = (eisenstein_norm(secp_a, secp_b) == SECP_P)
    secp_trace_ok = (eisenstein_trace(secp_a, secp_b) == secp_t0)
    secp_order_formula_ok = (eisenstein_norm(secp_a - 1, secp_b) == SECP_N)
    secp_identities_ok = check_algebraic_identities(secp_a, secp_b, SECP_P)

    if not (secp_b_ok and secp_norm_ok and secp_trace_ok and secp_order_formula_ok and secp_identities_ok):
        violations += 1

    secp_quad_order = eisenstein_norm(-secp_a - 1, -secp_b)
    secp_quad_product_ok = (
        SECP_N * secp_quad_order
        == (SECP_P + 1) ** 2 - secp_t0 * secp_t0
        == (SECP_P - 1) ** 2 + 3 * secp_b * secp_b
    )
    if not secp_quad_product_ok:
        violations += 1

    # Direct unreduced group-order certification on all 6 sextic twists of secp256k1
    # Find smallest g >= 2 that is a non-square AND non-cube mod SECP_P
    g_secp = 2
    while not (
        pow(g_secp, (SECP_P - 1) // 2, SECP_P) == SECP_P - 1
        and pow(g_secp, (SECP_P - 1) // 3, SECP_P) != 1
    ):
        g_secp += 1

    secp_assocs = unit_associates(secp_a, secp_b)
    secp_six_orders = [eisenstein_norm(u[0] - 1, u[1]) for u in secp_assocs]
    secp_cubic_set = {secp_six_orders[0], secp_six_orders[2], secp_six_orders[4]}

    matched_indices = set()
    secp_twists_certified = 0
    secp_quad_twist_certified = False
    secp_cubic_twists_matched = True

    for i in range(6):
        c_i = (7 * pow(g_secp, i, SECP_P)) % SECP_P
        pt_i = SECP_G if i == 0 else find_point_secp_twist(c_i, SECP_P)
        if not on_curve_p(pt_i, c_i, SECP_P):
            violations += 1
            continue
        found = []
        for idx, ord_cand in enumerate(secp_six_orders):
            if (
                unreduced_scalar_mul(ord_cand, pt_i, SECP_P) is None
                and unreduced_scalar_mul(ord_cand - 1, pt_i, SECP_P) == aff_neg_p(pt_i, SECP_P)
            ):
                found.append(idx)
        if len(found) == 1:
            idx = found[0]
            matched_indices.add(idx)
            secp_twists_certified += 1
            if i == 3 and secp_six_orders[idx] == secp_quad_order:
                secp_quad_twist_certified = True
            if i in (0, 2, 4) and secp_six_orders[idx] not in secp_cubic_set:
                secp_cubic_twists_matched = False
        else:
            violations += 1

    secp_all_6_bijection = (len(matched_indices) == 6 and secp_twists_certified == 6)
    if not (secp_all_6_bijection and secp_quad_twist_certified and secp_cubic_twists_matched):
        violations += 1

    ok = (
        violations == 0
        and primes_tested == 20
        and cubic_invariants_ok == 20
        and quad_product_ok == 20
        and all_three_quad_pairs_ok == 20
        and point_count_bijection_ok == 20
        and secp_g_on_curve
        and secp_g_order_unreduced
        and secp_identities_ok
        and secp_quad_product_ok
        and secp_all_6_bijection
        and secp_quad_twist_certified
        and secp_cubic_twists_matched
    )

    out = {
        "task": "T-8618",
        "primes_tested": primes_tested,
        "first_prime": primes[0],
        "last_prime": primes[-1],
        "cubic_invariants_ok": cubic_invariants_ok,
        "quad_product_ok": quad_product_ok,
        "all_three_quad_pairs_ok": all_three_quad_pairs_ok,
        "point_count_bijection_ok": point_count_bijection_ok,
        "secp_g_on_curve": secp_g_on_curve,
        "secp_g_order_unreduced": secp_g_order_unreduced,
        "secp_a_hex": hex(secp_a),
        "secp_b_hex": hex(secp_b),
        "secp_t0_hex": hex(secp_t0),
        "secp_quad_order_hex": hex(secp_quad_order),
        "secp_identities_ok": secp_identities_ok,
        "secp_quad_product_ok": secp_quad_product_ok,
        "secp_twist_generator_g": g_secp,
        "secp_twists_certified": secp_twists_certified,
        "secp_all_6_bijection": secp_all_6_bijection,
        "secp_quad_twist_certified": secp_quad_twist_certified,
        "secp_cubic_twists_matched": secp_cubic_twists_matched,
        "violations": violations,
        "ok": ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t_start
    print(f"Completed T-8618 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
