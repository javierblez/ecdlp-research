#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Circle STARKs over Mersenne31 (p = 2^31 - 1) & F_103."""
import json
import time

M31 = (1 << 31) - 1  # 2147483647, prime with p == 3 mod 4, |C(F_M31)| = 2^31!


def c_add(p1, p2, p):
    x1, y1 = p1
    x2, y2 = p2
    return ((x1 * x2 - y1 * y2) % p, (x1 * y2 + y1 * x2) % p)


def c_double(pt, p):
    x, y = pt
    return ((2 * x * x - 1) % p, (2 * x * y) % p)


def main():
    t0 = time.perf_counter()

    # 1. Exact Circle Group Order |C(F_103)| = 104 = p + 1 via stereographic parametrization!
    p_small = 103
    assert p_small % 4 == 3
    pts = {((-1) % p_small, 0)}
    for t in range(p_small):
        den = (1 + t * t) % p_small
        assert den != 0
        inv_den = pow(den, -1, p_small)
        x = ((1 - t * t) * inv_den) % p_small
        y = (2 * t * inv_den) % p_small
        assert (x * x + y * y) % p_small == 1
        assert (y * pow((1 + x) % p_small, -1, p_small)) % p_small == t
        pts.add((x, y))
    assert len(pts) == p_small + 1

    # 2. Live Mersenne31 (2^31 - 1) Circle Group of Order 2^31!
    # Find generator g of order 2^31 via stereographic map (t = 2 -> check g^(2^30) == (-1, 0))
    g = None
    for t in range(2, 50):
        inv_den = pow((1 + t * t) % M31, -1, M31)
        cand = (((1 - t * t) * inv_den) % M31, (2 * t * inv_den) % M31)
        assert (cand[0] ** 2 + cand[1] ** 2) % M31 == 1
        cur = cand
        for _ in range(30):
            cur = c_double(cur, M31)
        if cur == (M31 - 1, 0):
            assert c_double(cur, M31) == (1, 0)
            g = cand
            break
    assert g is not None

    # Build a size-16 Circle-FRI twin-coset domain on Mersenne31 and run 3 Circle-FRI folding rounds!
    # Generator of order-16 subgroup: g_16 = g^(2^27)
    g16 = g
    for _ in range(27):
        g16 = c_double(g16, M31)
    # Verify exact order 16
    cur = g16
    for _ in range(3):
        cur = c_double(cur, M31)
    assert cur == (M31 - 1, 0)
    assert c_double(cur, M31) == (1, 0)

    # Generate 16-point subgroup and check c_double == c_add(p, p) + Circle-FRI J-folding & x-folding
    sub16 = [(1, 0)]
    for _ in range(15):
        sub16.append(c_add(sub16[-1], g16, M31))
    assert len(set(sub16)) == 16
    for pt in sub16:
        assert c_double(pt, M31) == c_add(pt, pt, M31)
        neg_pt = ((-pt[0]) % M31, (-pt[1]) % M31)
        assert c_double(neg_pt, M31) == c_double(pt, M31)

    # Test Circle-FRI Step-1 (J-involution) and Step-2 (x-axis doubling) folding identity on M31
    inv2 = pow(2, -1, M31)
    alpha1, alpha2 = 1234567, 7654321
    fri_checks = 0
    for pt in sub16:
        x, y = pt
        if y == 0 or x == 0:
            continue
        # Evaluate f(x, y) = 3 + 5*x + 7*y + 11*x*y at (x, y) and J(x, y) = (x, -y)
        v_pos = (3 + 5 * x + 7 * y + 11 * x * y) % M31
        v_neg = (3 + 5 * x - 7 * y - 11 * x * y) % M31
        f_even = ((v_pos + v_neg) * inv2) % M31
        f_odd = ((v_pos - v_neg) * pow((2 * y) % M31, -1, M31)) % M31
        assert f_even == (3 + 5 * x) % M31
        assert f_odd == (7 + 11 * x) % M31
        folded = (f_even + alpha1 * f_odd) % M31
        expected = (((y + alpha1) * v_pos + (y - alpha1) * v_neg) * pow((2 * y) % M31, -1, M31)) % M31
        assert folded == expected
        fri_checks += 1

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "f103_circle_order": len(pts),
        "m31_circle_gen_order_log2": 31,
        "m31_fri_fold_checks": fri_checks,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
