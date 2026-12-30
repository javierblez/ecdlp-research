#!/usr/bin/env python3
"""Self-contained verification for T-10311.

For three prime-order short-Weierstrass curves E/F_p with r != p, enumerate
all p^2 lifts of P to E(Z/p^3Z) and check:
  * psi_2 = (t/p) mod p^2 attains all p^2 residues mod p^2 exactly once on
    [r] applied to the p^2 lifts;
  * the shift law psi_2([r](P~+T)) = psi_2([r]P~) + r*psi_2(T) mod p^2
    holds for every lift, where T = (lift - fixed_lift) in E_1(Z/p^3Z).
Pure Python 3 standard library; prints one JSON object on the final line.
"""
import json
import time

CURVES = [
    # (p, a, b, r, x0, y0)
    (53, 1, 8, 61, 1, 13),
    (67, 0, 2, 73, 2, 55),
    (101, 6, 9, 83, 0, 3),
]


def inv_mod(a, m):
    return pow(a % m, -1, m)


def lift_y(x, y0, a, b, p3):
    """Unique y mod p^3 with y = y0 mod p and y^2 = x^3 + a*x + b mod p^3."""
    f = (x * x % p3 * x + a * x + b) % p3
    y = y0 % p3
    for _ in range(2):  # Newton/Hensel: doubles p-adic precision each step
        d = (y * y - f) % p3
        y = (y - d * inv_mod(2 * y, p3)) % p3
    return y


def affine_add(P, Q, a, p3):
    """Add two points whose reductions mod p are distinct and non-opposite.
    Points are (x, y) affine; returns (x, y)."""
    x1, y1 = P
    x2, y2 = Q
    lam = ((y2 - y1) * inv_mod(x2 - x1, p3)) % p3
    x3 = (lam * lam - x1 - x2) % p3
    y3 = (lam * (x1 - x3) - y1) % p3
    return (x3, y3)


def affine_double(P, a, p3):
    """Double an affine point with y not divisible by p (2y is a unit)."""
    x1, y1 = P
    lam = ((3 * x1 * x1 + a) * inv_mod(2 * y1, p3)) % p3
    x3 = (lam * lam - 2 * x1) % p3
    y3 = (lam * (x1 - x3) - y1) % p3
    return (x3, y3)


def formal_t_sum(P, Q, p3):
    """For affine P,Q with P+Q in E_1(Z/p^3Z) (P = -Q mod p), compute
    the formal parameter t(P+Q) = -x/y modulo p^3.

    The chord formula gives t = dx*N / (dy*N - D*dx^2), where
    dx = x2-x1, dy = y2-y1, N = dy^2 - (x1+x2)*dx^2, D = x1*y2 - x2*y1.
    Mod p the denominator is dy^3 != 0, hence invertible modulo p^3.
    """
    x1, y1 = P
    x2, y2 = Q
    dx = (x2 - x1) % p3
    dy = (y2 - y1) % p3
    N = (dy * dy - (x1 + x2) * dx * dx) % p3
    D = (x1 * y2 - x2 * y1) % p3
    num = (dx * N) % p3
    den = (dy * N - D * dx * dx) % p3
    return (num * inv_mod(den, p3)) % p3


def mul_r_formal_t(P, r, a, p3, x0, y0, pp):
    """Compute t([r]P) mod p^3 via left-to-right double-and-add.

    The reduction of P has prime order r. Every intermediate double/add is
    between points with distinct non-opposite reductions mod p, so affine
    formulas apply. The very last addition produces a point in E_1, handled
    by formal_t_sum. Returns (t, final_add_check_count).
    """
    bits = bin(r)[3:]  # bits after leading 1
    R = P
    doubles = 0
    adds = 0
    for bit in bits:
        R = affine_double(R, a, p3)
        doubles += 1
        if bit == '1':
            if R != P:  # always true except final structure handled below
                pass
            # On the last bit, R = -P mod p and R+P is in E_1.
            if R[0] % pp == P[0] % pp:
                # R = -P mod p, so R + P lies in E_1; use t(R+P).
                t = formal_t_sum(R, P, p3)
                return t, doubles, adds + 1
            R = affine_add(R, P, a, p3)
            adds += 1
    raise RuntimeError("r must be odd and > 1")


def is_prime_small(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def count_points(p, a, b):
    total = 1  # point at infinity
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v == 0:
            total += 1
        elif pow(v, (p - 1) // 2, p) == 1:
            total += 2
    return total


def curve_check(p, a, b, r, x0, y0):
    t0 = time.time()
    p2 = p * p
    p3 = p2 * p
    assert is_prime_small(p) and is_prime_small(r) and r != p
    assert (4 * a**3 + 27 * b * b) % p != 0
    assert count_points(p, a, b) == r
    assert (y0 * y0 - (x0**3 + a * x0 + b)) % p == 0
    # Fixed base lift (u=v=0)
    P_base = (x0 % p3, lift_y(x0 % p3, y0, a, b, p3))
    # Check curve equation for base lift
    assert (P_base[1] ** 2 - (P_base[0] ** 3 + a * P_base[0] + b)) % p3 == 0
    t_base, _, _ = mul_r_formal_t(P_base, r, a, p3, x0, y0, p)
    assert t_base % p == 0
    psi_base = (t_base // p) % p2

    seen = [0] * p2
    shift_ok = 0
    shift_bad = 0
    for u in range(p):
        for v in range(p):
            x = (x0 + p * u + p2 * v) % p3
            y = lift_y(x, y0, a, b, p3)
            assert (y * y - (x**3 + a * x + b)) % p3 == 0
            t_r, _, _ = mul_r_formal_t((x, y), r, a, p3, x0, y0, p)
            if t_r % p != 0:
                raise AssertionError("lift does not map into E_1")
            psi = (t_r // p) % p2
            seen[psi] += 1

            # T = lift - P_base = lift + (-P_base), both reductions sum to O.
            neg_base = (P_base[0], (-P_base[1]) % p3)
            t_T = formal_t_sum((x, y), neg_base, p3)
            if t_T % p != 0:
                raise AssertionError("difference not in E_1")
            psi_T = (t_T // p) % p2
            pred = (psi_base + r * psi_T) % p2
            if psi == pred:
                shift_ok += 1
            else:
                shift_bad += 1

    distinct = sum(1 for c in seen if c == 1)
    max_mult = max(seen)
    return {
        "p": p, "a": a, "b": b, "r": r, "P_mod_p": [x0, y0],
        "lifts": p2,
        "distinct_psi2_values": distinct,
        "max_multiplicity": max_mult,
        "bijective": distinct == p2 and max_mult == 1,
        "psi2_base": psi_base,
        "shift_ok": shift_ok,
        "shift_bad": shift_bad,
        "seconds": round(time.time() - t0, 3),
    }


def main():
    results = []
    for c in CURVES:
        results.append(curve_check(*c))
    ok = all(x["bijective"] and x["shift_bad"] == 0 for x in results)
    out = {"ok": ok, "curves": results}
    print(json.dumps(out))


if __name__ == "__main__":
    main()
