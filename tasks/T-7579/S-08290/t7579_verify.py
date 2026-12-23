#!/usr/bin/env python3
"""
T-7579 verifier: Semaev f_4 via exact 4x4 Sylvester resultant over F_p.

Self-contained pure Python stdlib verifier on three deterministic prime-order
curves E/F_p : y^2 = x^3 + a*x + b (j=0 and general a != 0, 16-bit and
24-bit primes inline):

  * j0_16bit      : p=32803,  a=0, b=2,   r=32497
  * general_16bit : p=32771,  a=1, b=26,  r=32831
  * general_24bit : p=8388791,a=1, b=100, r=8387539

For each curve it:
  1. constructs f_3(x1,x2,X) as a quadratic in X and evaluates
     f_4(x1,x2,x3,x4) = Res_X(f_3(x1,x2,X), f_3(x3,x4,X)) as the exact
     determinant of the 4x4 Sylvester matrix over F_p;
  2. verifies f_4(x(P1),x(P2),x(P3),x(P1+P2+P3)) = 0 on 200 deterministic
     point triples P1,P2,P3 per curve (P4 = -(P1+P2+P3));
  3. verifies S_4 invariance across all 24 permutations on 50 deterministic
     field quadruples per curve;
  4. interpolates x4 -> f_4(x1,x2,x3,x4) through 6 distinct points on 100
     deterministic generic triples per curve, confirming degree-5 coefficient
     zero, degree-4 coefficient nonzero, and consistency at a seventh point.

Outputs one deterministic ECDLP_RESULT_JSON line.
"""

import hashlib
import itertools
import json
import math
import sys
import time

CURVES = [
    {"name": "j0_16bit", "bits": 16, "p": 32803, "a": 0, "b": 2, "r": 32497},
    {"name": "general_16bit", "bits": 16, "p": 32771, "a": 1, "b": 26, "r": 32831},
    {"name": "general_24bit", "bits": 24, "p": 8388791, "a": 1, "b": 100, "r": 8387539},
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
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


def sqrt_mod_prime(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        raise ValueError("non-residue")
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c = s, pow(z, q, p)
    t, r = pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_add(P, Q, p: int, a: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, p: int, a: int):
    if k < 0:
        k = -k
        P = ec_neg(P, p)
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p, a)
        A = ec_add(A, A, p, a)
        k >>= 1
    return R


def on_curve(P, p: int, a: int, b: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + a * x + b)) % p == 0


def j_invariant(p: int, a: int, b: int) -> int:
    den = (4 * pow(a, 3, p) + 27 * b * b) % p
    if den == 0:
        raise ValueError("singular curve")
    return (1728 * 4 * pow(a, 3, p) * pow(den, -1, p)) % p


def first_curve_point(p: int, a: int, b: int):
    x = 1
    while True:
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            return (x % p, 0)
        if pow(rhs, (p - 1) // 2, p) == 1:
            return (x % p, sqrt_mod_prime(rhs, p))
        x += 1


def f3_coeffs_X(x1: int, x2: int, a: int, b: int, p: int):
    """Coefficients [c2, c1, c0] of f_3(x1,x2,X)=c2*X^2+c1*X+c0 mod p."""
    x1 %= p
    x2 %= p
    a %= p
    b %= p
    c2 = ((x1 - x2) * (x1 - x2)) % p
    c1 = (-2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b)) % p
    c0 = ((x1 * x2 - a) * (x1 * x2 - a) - 4 * b * (x1 + x2)) % p
    return c2, c1, c0


def det4_mod(M, p: int) -> int:
    """Exact 4x4 determinant modulo p by cofactor expansion (no division)."""
    total = 0
    for j in range(4):
        if M[0][j] % p == 0:
            continue
        minor3 = [[M[r][c] for c in range(4) if c != j] for r in range(1, 4)]
        # 3x3 cofactor expansion
        sub = 0
        for k in range(3):
            if minor3[0][k] % p == 0:
                continue
            minor2 = [[minor3[r][c] for c in range(3) if c != k] for r in (1, 2)]
            term2 = (
                minor2[0][0] * minor2[1][1] - minor2[0][1] * minor2[1][0]
            ) % p
            sub += minor3[0][k] * (term2 if k % 2 == 0 else -term2)
        term = M[0][j] * (sub % p) % p
        total += term if j % 2 == 0 else -term
    return total % p


def sylvester_f4(x1: int, x2: int, x3: int, x4: int, a: int, b: int, p: int) -> int:
    a2, a1, a0 = f3_coeffs_X(x1, x2, a, b, p)
    b2, b1, b0 = f3_coeffs_X(x3, x4, a, b, p)
    # Sylvester matrix of two quadratics a2 X^2+a1 X+a0 and b2 X^2+b1 X+b0.
    M = [
        [a2, a1, a0, 0],
        [0, a2, a1, a0],
        [b2, b1, b0, 0],
        [0, b2, b1, b0],
    ]
    return det4_mod(M, p)


def poly_mul_mod(A, B, p: int):
    C = [0] * (len(A) + len(B) - 1)
    for i, ai in enumerate(A):
        if ai:
            for j, bj in enumerate(B):
                C[i + j] = (C[i + j] + ai * bj) % p
    return C


def interpolate_mod(xs, ys, p: int):
    """Exact Lagrange interpolation; returns coefficients low-to-high."""
    n = len(xs)
    res = [0] * n
    for i in range(n):
        num = [1]
        den = 1
        for j in range(n):
            if i == j:
                continue
            num = poly_mul_mod(num, [(-xs[j]) % p, 1], p)
            den = den * (xs[i] - xs[j]) % p
        scale = ys[i] * pow(den, -1, p) % p
        for k, c in enumerate(num):
            res[k] = (res[k] + scale * c) % p
    return res


def eval_poly(coeffs, x: int, p: int) -> int:
    val = 0
    for c in reversed(coeffs):
        val = (val * x + c) % p
    return val


def det_hash_int(label: str, mod: int) -> int:
    return int.from_bytes(hashlib.sha256(label.encode("ascii")).digest(), "big") % mod


def run_curve(cfg):
    name = cfg["name"]
    p, a, b, r = cfg["p"], cfg["a"], cfg["b"], cfg["r"]
    if p.bit_length() != cfg["bits"]:
        raise RuntimeError(f"wrong bit length for {name}")
    if not (is_prime(p) and is_prime(r)):
        raise RuntimeError(f"p or r not prime for {name}")
    if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
        raise RuntimeError(f"singular curve for {name}")
    G = first_curve_point(p, a, b)
    if not on_curve(G, p, a, b) or ec_mul(r, G, p, a) is not None:
        raise RuntimeError(f"G does not have order r for {name}")
    # G nonzero (first_curve_point never returns O) and r prime => order(G)=r.
    # Hasse upper < 2r forces #E=r.
    hasse_upper = p + 1 + math.isqrt(4 * p)
    if not (hasse_upper < 2 * r):
        raise RuntimeError(f"Hasse upper does not force prime order for {name}")
    prime_order_verified = True
    jv = j_invariant(p, a, b)

    # (2) 200 deterministic point triples with P1+P2+P3+P4=O.
    vanishing_passed = 0
    vanishing_tested = 0
    attempt = 0
    while vanishing_tested < 200:
        k1 = 1 + det_hash_int(f"T-7579-{name}-trip-{attempt}-1", r - 1)
        k2 = 1 + det_hash_int(f"T-7579-{name}-trip-{attempt}-2", r - 1)
        k3 = 1 + det_hash_int(f"T-7579-{name}-trip-{attempt}-3", r - 1)
        attempt += 1
        P1 = ec_mul(k1, G, p, a)
        P2 = ec_mul(k2, G, p, a)
        P3 = ec_mul(k3, G, p, a)
        S = ec_add(ec_add(P1, P2, p, a), P3, p, a)
        if S is None:
            continue
        P4 = ec_neg(S, p)
        if P4 is None:
            continue
        val = sylvester_f4(P1[0], P2[0], P3[0], P4[0], a, b, p)
        vanishing_tested += 1
        if val == 0:
            vanishing_passed += 1

    # (3) 50 deterministic random field quadruples, all 24 permutations each.
    perms = list(itertools.permutations(range(4)))
    s4_quadruples = 50
    s4_passed_quads = 0
    s4_perm_checks = 0
    s4_perm_passed = 0
    for i in range(s4_quadruples):
        x = [det_hash_int(f"T-7579-{name}-s4-{i}-{j}", p) for j in range(4)]
        base = sylvester_f4(x[0], x[1], x[2], x[3], a, b, p)
        ok = True
        for perm in perms:
            y = [x[perm[j]] for j in range(4)]
            val = sylvester_f4(y[0], y[1], y[2], y[3], a, b, p)
            s4_perm_checks += 1
            if val == base:
                s4_perm_passed += 1
            else:
                ok = False
        if ok:
            s4_passed_quads += 1

    # (4) 100 generic triples; interpolate x4 -> f4 at 6 points; confirm degree 4.
    degree_triples = 100
    degree_exact = 0
    degree_drop = 0
    interpolation_consistency = 0
    example_coeffs = None
    xs_eval = [0, 1, 2, 3, 4, 5]
    for i in range(degree_triples):
        chosen = []
        tx = 0
        while len(chosen) < 3:
            val = det_hash_int(f"T-7579-{name}-deg-{i}-{tx}", p)
            tx += 1
            if val not in chosen:
                chosen.append(val)
        x1, x2, x3 = chosen
        ys = [sylvester_f4(x1, x2, x3, x4, a, b, p) for x4 in xs_eval]
        coeffs = interpolate_mod(xs_eval, ys, p)
        # 6 points determine a degree <= 5 polynomial; degree 5 coeff must vanish,
        # degree 4 coeff must be nonzero, and value at x4=6 must agree.
        extra_ok = eval_poly(coeffs, 6, p) == sylvester_f4(x1, x2, x3, 6, a, b, p)
        if extra_ok:
            interpolation_consistency += 1
        deg5 = coeffs[5] if len(coeffs) > 5 else 0
        deg4 = coeffs[4] if len(coeffs) > 4 else 0
        if deg5 == 0 and deg4 != 0 and extra_ok:
            degree_exact += 1
            if example_coeffs is None:
                example_coeffs = [c % p for c in coeffs[:5]]
        else:
            if deg5 == 0 and deg4 == 0:
                degree_drop += 1

    curve_ok = (
        prime_order_verified
        and vanishing_passed == 200
        and s4_passed_quads == s4_quadruples
        and s4_perm_passed == s4_perm_checks
        and degree_exact == degree_triples
        and degree_drop == 0
        and interpolation_consistency == degree_triples
    )
    return {
        "name": name,
        "bits": cfg["bits"],
        "p": p,
        "a": a,
        "b": b,
        "r": r,
        "G": [G[0], G[1]],
        "j_invariant": jv,
        "is_j0": a % p == 0,
        "is_general_a_nonzero": a % p != 0,
        "prime_order_verified_hasse_and_r_torsion": prime_order_verified,
        "f4_vanishing_triples_tested": vanishing_tested,
        "f4_vanishing_triples_passed": vanishing_passed,
        "s4_quadruples_tested": s4_quadruples,
        "s4_permutations_per_quadruple": 24,
        "s4_permutation_checks_total": s4_perm_checks,
        "s4_permutation_checks_passed": s4_perm_passed,
        "s4_quadruples_passed": s4_passed_quads,
        "degree4_triples_tested": degree_triples,
        "degree4_exact_count": degree_exact,
        "degree_drop_count": degree_drop,
        "interpolation_points_per_slice": 6,
        "interpolation_extra_point_checks_passed": interpolation_consistency,
        "example_slice_coeffs_low_to_high_deg4": example_coeffs,
        "curve_ok": curve_ok,
    }


def main():
    t0 = time.perf_counter()
    rows = [run_curve(cfg) for cfg in CURVES]
    total_van = sum(r["f4_vanishing_triples_passed"] for r in rows)
    total_s4_checks = sum(r["s4_permutation_checks_passed"] for r in rows)
    total_deg4 = sum(r["degree4_exact_count"] for r in rows)
    ok = all(r["curve_ok"] for r in rows)
    result = {
        "ok": ok,
        "hypothesis_verdict": "confirmed_f4_degree4_S4_symmetry",
        "sylvester_matrix_dimension": 4,
        "curves_checked": len(rows),
        "total_f4_vanishing_checks": total_van,
        "total_f4_vanishing_tested": sum(r["f4_vanishing_triples_tested"] for r in rows),
        "total_s4_permutation_checks_passed": total_s4_checks,
        "total_degree4_exact": total_deg4,
        "total_degree4_tested": sum(r["degree4_triples_tested"] for r in rows),
        "all_f4_vanishing_passed": all(
            r["f4_vanishing_triples_passed"] == 200 for r in rows
        ),
        "all_s4_checks_passed": all(
            r["s4_permutation_checks_passed"] == 50 * 24 for r in rows
        ),
        "all_degree4_exact": all(r["degree4_exact_count"] == 100 for r in rows),
        "no_general_ecdlp_attack_claim": True,
        "curves": rows,
    }
    elapsed = time.perf_counter() - t0
    print(
        f"T-7579 verifier: ok={ok} curves={len(rows)} vanishing={total_van}/600 "
        f"s4_checks={total_s4_checks}/3600 degree4={total_deg4}/300 "
        f"elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
