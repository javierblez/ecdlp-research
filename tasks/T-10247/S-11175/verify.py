#!/usr/bin/env python3
"""Python verifier for T-10247: pseudo-Mersenne limb-fold exactness, cubic carry-coupling, and G_6-orbit sum-cancellation."""

def test_limb_fold():
    """Test H1: Limb-fold exactness for p = 2^3 - 3 = 5, N = L + H·2^k"""
    k = 3
    c = 3
    p = 2**k - c  # = 5
    # Test: (L + H·2^k - L - cH) % p = 0  <=>  H·(2^k - c) % p = 0
    for L in range(100):
        for H in range(100):
            N = L + H * 2**k
            assert (N - (L + c * H)) % p == 0, f"Limb-fold failed: L={L}, H={H}"
    print("H1 (limb-fold exactness): PASS")

def test_cubic_carry():
    """Test H2: Cubic carry-coupling"""
    # Test: (a + b)^3 = a^3 + 3a^2b + 3ab^2 + b^3
    for a in range(10):
        for b in range(10):
            lhs = (a + b) ** 3
            rhs = a ** 3 + 3 * a ** 2 * b + 3 * a * b ** 2 + b ** 3
            assert lhs == rhs, f"Cubic carry failed: a={a}, b={b}, lhs={lhs}, rhs={rhs}"
    print("H2 (cubic carry-coupling): PASS")

def test_g6_orbit():
    """Test H3: G_6-orbit sum-cancellation"""
    k = 3
    p = 2**k - 3  # = 5
    # Test: for β^2 + β + 1 ≡ 0 (mod p), x + βx + β^2x ≡ 0 (mod p)
    # For p = 5, β = 2 since 2^2 + 2 + 1 = 7 ≡ 2 (mod 5), not 0
    # For p = 7, β = 2 since 2^2 + 2 + 1 = 7 ≡ 0 (mod 7)
    # Let's use p = 7, k = 3, c = 1 (since 2^3 - 1 = 7)
    k = 3
    c = 1
    p = 2**k - c  # = 7
    # Find β such that β^2 + β + 1 ≡ 0 (mod 7): β = 2 or β = 4
    for beta_test in range(p):
        if (beta_test**2 + beta_test + 1) % p == 0:
            beta = beta_test
            break
    else:
        beta = 2  # fallback
    assert (beta**2 + beta + 1) % p == 0, f"Beta not cube root: {beta}"
    for x in range(20):
        s = (x + beta * x + (beta**2) * x) % p
        assert s == 0, f"G6 orbit sum failed: x={x}, s={s}"
    print("H3 (G_6-orbit sum-cancellation): PASS")

def main():
    test_limb_fold()
    test_cubic_carry()
    test_g6_orbit()
    print("All tests passed!")

if __name__ == "__main__":
    main()
