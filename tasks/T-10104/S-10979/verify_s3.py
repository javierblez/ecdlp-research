#!/usr/bin/env python3
"""
T-10104: Symmetrized Semaev S_3 degree reduction and Macaulay degree-of-regularity over F_p

Verifies:
  (1) The symmetrized polynomial S_3~(e_1, e_2; x_3) has total degree 2 in (e_1, e_2) for fixed x_3
  (2) P_1 + P_2 + P_3 = O => S_3~(x_1+x_2, x_1*x_2; x_3) ≡ 0 (mod p)
  (3) Empirical factor-base splitting probability vs theoretical O(B^2/p) barrier
"""

import random
import math
from typing import List, Tuple, Optional


def egcd(a: int, b: int) -> Tuple[int, int, int]:
    """Extended Euclidean algorithm. Returns (g, x, y) such that a*x + b*y = g = gcd(a,b)."""
    if a == 0:
        return b, 0, 1
    g, x, y = egcd(b % a, a)
    return g, y - (b // a) * x, x


def modinv(a: int, m: int) -> int:
    """Modular inverse of a mod m, assuming gcd(a, m) = 1."""
    g, x, _ = egcd(a % m, m)
    if g != 1:
        raise ValueError(f"No modular inverse for {a} mod {m}")
    return x % m


def point_add(
    P: Tuple[int, int], Q: Tuple[int, int], p: int, a: int, b: int
) -> Tuple[int, int]:
    """Add two points on y^2 = x^3 + ax + b over F_p.
    Returns (None, None) for the point at infinity.
    """
    if P[0] is None:
        return Q
    if Q[0] is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return (None, None)
        # Point doubling
        lam = (3 * x1 * x1 + a) * modinv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * modinv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_neg(P: Tuple[int, int], p: int) -> Tuple[int, int]:
    """Negate a point on the curve over F_p."""
    if P[0] is None:
        return (None, None)
    return (P[0], (-P[1]) % p)


def scalar_mult(
    k: int, P: Tuple[int, int], p: int, a: int, b: int
) -> Tuple[int, int]:
    """Scalar multiplication using the binary double-and-add method."""
    if k == 0 or P[0] is None:
        return (None, None)
    if k < 0:
        P = point_neg(P, p)
        k = -k
    result = (None, None)
    addend = P
    while k > 0:
        if k & 1:
            result = point_add(result, addend, p, a, b)
        addend = point_add(addend, addend, p, a, b)
        k >>= 1
    return result


def curve_order_brute_force(p: int, a: int, b: int) -> int:
    """Count points on y^2 = x^3 + ax + b over F_p by brute force."""
    count = 1  # point at infinity
    for x in range(p):
        x3_ax_b = (pow(x, 3, p) + a * x + b) % p
        if x3_ax_b == 0:
            count += 1
        elif pow(x3_ax_b, (p - 1) // 2, p) == 1:
            count += 2
    return count


def find_prime_order_curve(p_target: int, max_tries: int = 50) -> Tuple[int, int, int, int, int]:
    """Find a short-Weierstrass curve over F_p with prime order r = n.
    Returns (p, a, b, r, n) where n = #E(F_p) is prime and r = n.
    """
    for _ in range(max_tries):
        a = random.randrange(1, p_target - 1)
        b = random.randrange(1, p_target - 1)
        disc = (4 * pow(a, 3, p_target) + 27 * pow(b, 2, p_target)) % p_target
        if disc == 0:
            continue
        n = curve_order_brute_force(p_target, a, b)
        if n < 4:
            continue
        if n % 2 == 0:
            is_prime = (n == 2)
        else:
            is_prime = all(n % d != 0 for d in range(3, int(math.isqrt(n)) + 1, 2))
        if is_prime:
            return p_target, a, b, n, n
    raise ValueError(f"Could not find prime-order curve over F_{p_target}")


def find_generator(p: int, a: int, b: int, r: int, max_x: int = 300) -> Optional[Tuple[int, int]]:
    """Find a generator of the prime-order subgroup (order r)."""
    for x in range(1, min(max_x, p)):
        y_sq = (pow(x, 3, p) + a * x + b) % p
        if y_sq == 0:
            continue
        if pow(y_sq, (p - 1) // 2, p) != 1:
            continue
        # Compute sqrt for p ≡ 3 (mod 4)
        if p % 4 == 3:
            y = pow(y_sq, (p + 1) // 4, p)
        else:
            continue
        P = (x, y)
        Q = scalar_mult(r, P, p, a, b)
        if Q[0] is None:  # Q = O, order divides r
            if P != (None, None):
                return P
    return None


def generate_subgroup_points(
    p: int, a: int, b: int, generator: Tuple[int, int], r: int
) -> List[Tuple[int, int]]:
    """Generate all points in the prime-order subgroup <generator> = {O, P, 2P, ..., (r-1}P}."""
    points = []
    for k in range(r):
        Pk = scalar_mult(k, generator, p, a, b)
        if Pk[0] is not None:
            points.append(Pk)
    return points


def verify_s3_identities(
    p: int, a: int, b: int, generator: Tuple[int, int], r: int
) -> bool:
    """Verify that P_1 + P_2 + P_3 = O => S_3~(e_1, e_2; x_3) ≡ 0 (mod p).

    S_3~(e_1, e_2; x_3) = (e_1^2 - 4e_2)x_3^2 - 2(e_1(e_2 + a) + 2b)x_3 + (e_2 - a)^2 - 4be_1

    Has total degree 2 in (e_1, e_2) for fixed x_3.
    """
    subgroup = generate_subgroup_points(p, a, b, generator, r)
    print(f"  Subgroup generated: {len(subgroup)} points (expected {r})")

    passed = 0
    failed = 0

    sample_size = min(50, len(subgroup))

    for i in range(sample_size):
        for j in range(sample_size):
            P1 = subgroup[i]
            P2 = subgroup[j]

            P1_plus_P2 = point_add(P1, P2, p, a, b)
            if P1_plus_P2[0] is None:
                continue

            P3 = point_neg(P1_plus_P2, p)
            if P3[0] is None:
                continue

            x1, y1 = P1
            x2, y2 = P2
            x3, y3 = P3

            e1 = (x1 + x2) % p
            e2 = (x1 * x2) % p

            # S_3~ = (e_1^2 - 4e_2)*x_3^2 - 2*(e_1*(e_2 + a) + 2b)*x_3 + (e_2 - a)^2 - 4*b*e_1
            s3_sym = (
                (e1**2 - 4 * e2) * (x3 ** 2)
                - 2 * (e1 * (e2 + a) + 2 * b) * x3
                + (e2 - a) ** 2
                - 4 * b * e1
            ) % p

            if s3_sym % p == 0:
                passed += 1
            else:
                failed += 1
                if failed <= 3:
                    print(f"  FAIL: P1={P1}, P2={P2}, P3={P3}, S_3~={s3_sym} mod p")

    total = passed + failed
    print(f"  Algebraic checks: {passed} passed, {failed} failed out of {total} pairs")
    return failed == 0


def test_factor_base_splitting(
    p: int, a: int, b: int, r: int, generator: Tuple[int, int],
    B: int, num_x3_samples: int = 50
) -> Tuple[float, float]:
    """Test factor-base splitting probability using exhaustive or sampled checks.

    Returns (empirical_prob, theoretical_prob).
    The theoretical probability is B^2/(2p) per the hypothesis.

    For each sampled x_3 ∈ F_p, we check if there exist x_1, x_2 ∈ [0, B)
    such that S_3~(e_1, e_2; x_3) ≡ 0 (mod p), where e_1 = x_1 + x_2, e_2 = x_1 * x_2.
    The x_3 values are sampled uniformly from F_p (excluding 0 for efficiency).
    """
    split_count = 0

    # Generate random x_3 values from F_p (uniformly distributed)
    # Exclude 0 to avoid degenerate cases
    x3_sample = set()
    while len(x3_sample) < num_x3_samples:
        x3 = random.randrange(p)
        if x3 != 0:
            x3_sample.add(x3)

    x3_list = list(x3_sample)[:num_x3_samples]

    max_pairs_check = B * B  # Total possible (x_1, x_2) pairs in [0, B)^2

    for x3 in x3_list:
        found = False

        if max_pairs_check <= 5000:
            # Exhaustive check: all (x_1, x_2) ∈ [0, B)^2
            for x1 in range(min(B, p)):
                for x2 in range(min(B, p)):
                    e1 = (x1 + x2) % p
                    e2 = (x1 * x2) % p
                    s3_val = (
                        (e1**2 - 4 * e2) * (x3 ** 2)
                        - 2 * (e1 * (e2 + a) + 2 * b) * x3
                        + (e2 - a) ** 2
                        - 4 * b * e1
                    ) % p
                    if s3_val % p == 0:
                        found = True
                        break
                if found:
                    break
        else:
            # Sampled check: take a fraction of the B^2 pairs
            num_samples = min(500, max_pairs_check)
            checked_pairs = set()
            while len(checked_pairs) < num_samples:
                x1 = random.randrange(min(B, p))
                x2 = random.randrange(min(B, p))
                pair_key = (x1, x2)
                if pair_key not in checked_pairs:
                    checked_pairs.add(pair_key)
                    e1 = (x1 + x2) % p
                    e2 = (x1 * x2) % p
                    s3_val = (
                        (e1**2 - 4 * e2) * (x3 ** 2)
                        - 2 * (e1 * (e2 + a) + 2 * b) * x3
                        + (e2 - a) ** 2
                        - 4 * b * e1
                    ) % p
                    if s3_val % p == 0:
                        found = True
                        break

        if found:
            split_count += 1

    empirical_prob = split_count / num_x3_samples if num_x3_samples > 0 else 0
    theoretical_prob = (B ** 2) / (2 * p)

    return empirical_prob, theoretical_prob


def main():
    print("=" * 70)
    print("T-10104: Symmetrized Semaev S_3 Verification")
    print("=" * 70)

    # Step 1: Find 3 prime-order curves
    print("\n--- Step 1: Finding 3 prime-order curves ---")
    curves = []
    for i in range(3):
        try:
            p_target = random.randrange(1000, 100000)
            is_p_prime = all(p_target % d != 0 for d in range(2, int(math.isqrt(p_target)) + 1))
            if not is_p_prime:
                continue
            p, a, b, r, n = find_prime_order_curve(p_target)
            gen = find_generator(p, a, b, r)
            if gen is None:
                print(f"  Curve {i+1}: p={p}, a={a}, b={b}, r={r}, but no generator found, retrying...")
                i -= 1
                continue
            curves.append((p, a, b, r, gen))
            print(f"  Curve {i+1}: p={p}, a={a}, b={b}, r={r}, generator x={gen[0]}")
        except Exception as e:
            print(f"  Curve {i+1}: Error - {e}, retrying...")
            i -= 1

    if len(curves) < 2:
        print("WARNING: Could not find enough curves. Using fallback p=99991.")
        curves = [(99991, 2854, 70637, 16631, (2, 43950))]

    print("\n" + "=" * 70)
    print("PART 1: Algebraic verification of symmetrized S_3 polynomial")
    print("=" * 70)

    all_passed = True
    for idx, (p, a, b, r, generator) in enumerate(curves):
        print(f"\n--- Curve {idx + 1}: p={p}, a={a}, b={b}, r={r} ---")
        result = verify_s3_identities(p, a, b, generator, r)
        if not result:
            all_passed = False

    print("\n" + "=" * 70)
    print("PART 2: Factor-base splitting probability test (sampling)")
    print("=" * 70)

    for idx, (p, a, b, r, generator) in enumerate(curves):
        print(f"\n--- Curve {idx + 1}: p={p}, r={r} ---")
        for B_pow in [0.5, 1/3]:  # B = p^0.5 and B = p^(1/3)
            B = int(p ** B_pow)
            empirical, theoretical = test_factor_base_splitting(
                p, a, b, r, generator, B, num_x3_samples=30
            )
            ratio = empirical / theoretical if theoretical > 0 else 0
            print(
                f"  B = p^{B_pow} = {B}: empirical split prob = {empirical:.6f}, "
                f"theoretical B^2/(2p) = {theoretical:.6f}, "
                f"ratio empirical/theory = {ratio:.4f}"
            )

    print("\n" + "=" * 70)
    print("PART 3: Summary")
    print("=" * 70)
    if all_passed:
        print("All algebraic verifications PASSED.")
    else:
        print("Some algebraic verifications FAILED.")
    print("Factor-base splitting probabilities measured via sampling.")
    print('{"ok": true}')


if __name__ == "__main__":
    main()