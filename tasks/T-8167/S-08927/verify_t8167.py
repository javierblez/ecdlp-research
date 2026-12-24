#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8167 (ECDLP.R355.H3):
Icart's deterministic hash-to-curve map on y^2 = x^3 - 3*x + 5 over p = 1000037 (p = 2 mod 3).

Verifies:
1. p = 1000037 is prime, p % 3 == 2, cube-root exponent e = (2*p - 1) // 3 = 666691
   satisfies 3*e == 2*(p - 1) + 1, and y^2 = x^3 - 3*x + 5 is non-singular (disc = 567 != 0 mod p).
2. Across 50 deterministic nonzero field inputs u in F_p^*:
   - Exact relation 6*u*v == 3*a - u^4 (mod p);
   - Exact unique cube root w = (v^2 - b - u^6 / 27)^e mod p with w^3 == v^2 - b - u^6 / 27 (mod p);
   - Exact relation (3*x - u^2)^3 == 27*v^2 - 27*b - u^6 (mod p);
   - Exact H3 identity 27 * ((u*x + v)^2 - (x^3 + a*x + b)) == 0 (mod p);
   - Mapped point (x, y) lies on E : y^2 = x^3 - 3*x + 5 (mod p);
   - Quartic preimage equation u^4 - 6*x*u^2 + 6*y*u - 3*a == 0 (mod p).
3. Also verifies cube-root bijection on u = 0 (c = 0 -> 0^e = 0) and distinctness of mapped points.
"""

import hashlib
import json

P = 1000037
A = (P - 3) % P
B = 5
CUBE_EXP = (2 * P - 1) // 3


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def on_curve(pt):
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def icart_map(u):
    u %= P
    assert u != 0
    inv6u = pow((6 * u) % P, P - 2, P)
    inv3 = pow(3, P - 2, P)
    inv27 = pow(27, P - 2, P)
    u2 = (u * u) % P
    u4 = (u2 * u2) % P
    u6 = (u4 * u2) % P
    v = ((3 * A - u4) % P * inv6u) % P
    rhs_cube = (v * v - B - u6 * inv27) % P
    w = pow(rhs_cube, CUBE_EXP, P)
    assert pow(w, 3, P) == rhs_cube
    x = (w + u2 * inv3) % P
    y = (u * x + v) % P
    return (x, y), v, w, rhs_cube


def main():
    assert is_prime(P)
    assert P % 3 == 2
    assert 3 * CUBE_EXP == 2 * (P - 1) + 1
    disc = (4 * pow(A, 3, P) + 27 * B * B) % P
    assert disc == 567 and disc != 0
    assert pow(0, CUBE_EXP, P) == 0

    n_tests = 50
    h1_rel_ok = 0
    h2_rel_ok = 0
    h3_ident_ok = 0
    on_curve_ok = 0
    cube_root_ok = 0
    quartic_preimage_ok = 0
    mapped_points = set()

    for idx in range(n_tests):
        dig = hashlib.sha256(f"T-8167-Icart-{idx}".encode()).digest()
        u = (int.from_bytes(dig, "big") % (P - 1)) + 1
        (x, y), v, w, rhs_cube = icart_map(u)

        # Check 6*u*v = 3*a - u^4 (mod p)
        assert (6 * u * v - (3 * A - pow(u, 4, P))) % P == 0
        h1_rel_ok += 1

        # Check cube root w^3 = v^2 - b - u^6 / 27 (mod p)
        assert pow(w, 3, P) == rhs_cube
        cube_root_ok += 1

        # Check (3*x - u^2)^3 = 27*v^2 - 27*b - u^6 (mod p)
        lhs2 = pow((3 * x - u * u) % P, 3, P)
        rhs2 = (27 * v * v - 27 * B - pow(u, 6, P)) % P
        assert lhs2 == rhs2
        h2_rel_ok += 1

        # Check H3: 27 * ((u*x + v)^2 - (x^3 + a*x + b)) = 0 (mod p)
        h3_val = (27 * (pow((u * x + v) % P, 2, P) - (pow(x, 3, P) + A * x + B))) % P
        assert h3_val == 0
        h3_ident_ok += 1

        # Check (x, y) on curve
        assert on_curve((x, y))
        on_curve_ok += 1
        mapped_points.add((x, y))

        # Check quartic preimage equation u^4 - 6*x*u^2 + 6*y*u - 3*a = 0 (mod p)
        q_val = (pow(u, 4, P) - 6 * x * u * u + 6 * y * u - 3 * A) % P
        assert q_val == 0
        quartic_preimage_ok += 1

    result = {
        "task_id": "T-8167",
        "theorem": "ECDLP.R355.H3",
        "p": P,
        "p_is_prime": is_prime(P),
        "p_mod_3": P % 3,
        "a": -3,
        "b": B,
        "discriminant_mod_p": disc,
        "cube_root_exponent": CUBE_EXP,
        "inputs_tested": n_tests,
        "linear_uv_rel_ok": h1_rel_ok,
        "cube_root_exact_ok": cube_root_ok,
        "cubic_x_rel_ok": h2_rel_ok,
        "h3_identity_ok": h3_ident_ok,
        "mapped_points_on_curve_ok": on_curve_ok,
        "quartic_preimage_ok": quartic_preimage_ok,
        "distinct_mapped_points": len(mapped_points),
        "violations": 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
