#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8346 (ECDLP.R402J0.H1):
universal odd-embedding-degree BLS-3d integrality and Cornacchia D=3 CM norm.

For d in {1, 3, 5, 7} and concrete seeds u, with
  x = 3*u + 1
  y = x^d
  r = (x^(2d) + x^d + 1) / 3
  t = x + 1
  y_cm = u * (2*x^d + 1)
  p = 9*u^2*r + x
the script verifies for every seed:
  1. exact integrality 3*r = x^(2d) + x^d + 1;
  2. Cornacchia CM norm 4*p - t^2 = 3*y_cm^2;
  3. 20-base deterministic Miller-Rabin primality of p and (where applicable) r;
  4. concrete j=0 curves E_b: y^2 = x^3 + b over F_p with a point of order
     dividing h*r (h = 9*u^2) and unreduced scalar checks.

Structural negative result for d = 5 (BLS15) and d = 7 (BLS21): since 3 does not
divide d, the numerator factors exactly as
  x^10 + x^5 + 1 = (x^2 + x + 1) * Phi_15(x)
  x^14 + x^7 + 1 = (x^2 + x + 1) * Phi_21(x)
and for x = 3*u + 1, x^2 + x + 1 = 3*(3*u^2 + 3*u + 1). Hence
  r = (3*u^2 + 3*u + 1) * Phi_{3d}(x).
For every integer u other than 0 and -1, both factors exceed 1, so r is composite.
At u = 0, r = 1 is not prime; at u = -1, r is prime for d=5 (331) and d=7 (5419)
but p is composite (2977 = 13*229 and 48769 = 7*6967). Therefore no prime pair
(p, r) with both p and r prime exists for d = 5 or d = 7 in this parameterization.
The verifier certifies this obstruction with explicit exact integer factorizations,
and certifies prime pairs (p, r) for d = 1 and d = 3.

Emits flat timing-free scalar ECDLP_RESULT_JSON. No o(sqrt(r)) ECDLP claim.
"""
import json
import math

SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
SEEDS = {1: (1, 2), 3: (54, 295), 5: (1,), 7: (2,)}
PRIME_PAIR_DS = (1, 3)
OBSTRUCTED_DS = (5, 7)


def is_probable_prime(n: int) -> bool:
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


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, root = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, root = i, (b * b) % p, (t * b * b) % p, (root * b) % p
    return root


def on_curve(pt, b: int, p: int) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + b)) % p == 0


def ec_add(P1, P2, p: int):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, p: int):
    """Unreduced binary double-and-add (never reduces k modulo r)."""
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return acc


def find_curve_data(p: int, r: int, h: int):
    """Deterministically find b >= 1, a point P with [h*r]P = O, and Q = [h]P != O
    with unreduced [r]Q = O on E_b: y^2 = x^3 + b over F_p."""
    order = h * r
    x_limit = min(200, p)
    for b in range(1, 200):
        for px in range(1, x_limit):
            rhs = (px * px * px + b) % p
            if rhs == 0:
                continue
            py = sqrt_mod(rhs, p)
            if py is None or py == 0:
                continue
            P = (px, py)
            if not on_curve(P, b, p):
                continue
            if ec_mul_unreduced(order, P, p) is not None:
                continue
            Q = ec_mul_unreduced(h, P, p)
            if Q is None or not on_curve(Q, b, p):
                continue
            if ec_mul_unreduced(r, Q, p) is not None:
                continue
            return b, P, Q
    return None


def main():
    violations = 0
    prime_pairs_certified = 0
    obstruction_certified = 0
    curve_checks_ok = 0
    curve_checks_total = 0
    out = {
        "task_id": "T-8346",
        "theorem": "ECDLP.R402J0.H1",
        "ds_tested_str": "1,3,5,7",
        "ds_prime_pair_certified_str": "1,3",
        "ds_no_prime_pair_obstructed_str": "5,7",
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    for d in (1, 3, 5, 7):
        pfx = f"d{d}_"
        out[pfx + "seed_count"] = len(SEEDS[d])
        seed_ok_all = True
        for idx, u in enumerate(SEEDS[d]):
            x = 3 * u + 1
            xd = x ** d
            num = x ** (2 * d) + xd + 1
            integral_ok = (num % 3 == 0)
            r = num // 3
            t = x + 1
            ycm = u * (2 * xd + 1)
            p = 9 * u * u * r + x
            corn_ok = (4 * p - t * t == 3 * ycm * ycm)
            cofactor_ok = (p + 1 - t == 9 * u * u * r)
            p_prime = is_probable_prime(p)
            r_prime = is_probable_prime(r)

            if not (integral_ok and corn_ok and cofactor_ok and p_prime):
                violations += 1
                seed_ok_all = False

            if d in PRIME_PAIR_DS:
                if r_prime:
                    prime_pairs_certified += 1
                else:
                    violations += 1
                    seed_ok_all = False
            else:
                # Exact factorization r = (3u^2+3u+1) * Phi_{3d}(x), both factors > 1.
                f1 = 3 * u * u + 3 * u + 1
                if d == 5:
                    f2 = (x ** 8 - x ** 7 + x ** 5 - x ** 4 + x ** 3 - x + 1)
                    fac_ok = (r == f1 * f2 and f1 > 1 and f2 > 1 and not r_prime)
                else:
                    f2 = (x ** 12 - x ** 11 + x ** 9 - x ** 8 + x ** 6 - x ** 4 + x ** 3 - x + 1)
                    fac_ok = (r == f1 * f2 and f1 > 1 and f2 > 1 and not r_prime)
                if fac_ok:
                    obstruction_certified += 1
                else:
                    violations += 1
                    seed_ok_all = False
                out[pfx + f"seed{idx}_f1"] = f1
                out[pfx + f"seed{idx}_f2_prime"] = is_probable_prime(f2)

            out[pfx + f"seed{idx}_u"] = u
            out[pfx + f"seed{idx}_p_bits"] = p.bit_length()
            out[pfx + f"seed{idx}_r_bits"] = r.bit_length()
            out[pfx + f"seed{idx}_integrality_ok"] = integral_ok
            out[pfx + f"seed{idx}_cornacchia_ok"] = corn_ok
            out[pfx + f"seed{idx}_cofactor_ok"] = cofactor_ok
            out[pfx + f"seed{idx}_p_prime"] = p_prime
            out[pfx + f"seed{idx}_r_prime"] = r_prime

            curve_checks_total += 1
            cd = find_curve_data(p, r, 9 * u * u)
            curve_ok = False
            b_out = 0
            if cd is not None:
                b, P, Q = cd
                b_out = b
                order = 9 * u * u * r
                curve_ok = (
                    on_curve(P, b, p)
                    and on_curve(Q, b, p)
                    and ec_mul_unreduced(order, P, p) is None
                    and ec_mul_unreduced(9 * u * u, P, p) == Q
                    and ec_mul_unreduced(r, Q, p) is None
                    and ec_mul_unreduced(r - 1, Q, p) == (Q[0], (-Q[1]) % p)
                )
            if curve_ok:
                curve_checks_ok += 1
            else:
                violations += 1
                seed_ok_all = False
            out[pfx + f"seed{idx}_curve_b"] = b_out
            out[pfx + f"seed{idx}_curve_ok"] = curve_ok

        out[pfx + "seeds_all_ok"] = seed_ok_all

    # Boundary cases proving no prime pair exists at d=5 and d=7.
    # u = 0 gives r = 1; u = -1 gives prime r but composite p with exact factorizations.
    boundary = {
        5: {"u": -1, "r": 331, "p": 2977, "p_factors": (13, 229)},
        7: {"u": -1, "r": 5419, "p": 48769, "p_factors": (7, 6967)},
    }
    boundary_ok = 0
    for d in OBSTRUCTED_DS:
        x0 = 3 * 0 + 1
        r0 = (x0 ** (2 * d) + x0 ** d + 1) // 3
        p0 = 9 * 0 * r0 + x0
        u0_ok = (r0 == 1 and p0 == 1 and not is_probable_prime(r0) and not is_probable_prime(p0))
        b = boundary[d]
        u = b["u"]
        x = 3 * u + 1
        r = (x ** (2 * d) + x ** d + 1) // 3
        p = 9 * u * u * r + x
        fa, fb = b["p_factors"]
        um1_ok = (
            r == b["r"] and p == b["p"] and fa * fb == p
            and is_probable_prime(r) and is_probable_prime(fa) and is_probable_prime(fb)
            and not is_probable_prime(p)
        )
        if u0_ok and um1_ok:
            boundary_ok += 1
        else:
            violations += 1
        out[f"d{d}_boundary_u0_ok"] = u0_ok
        out[f"d{d}_boundary_um1_r_prime"] = is_probable_prime(r)
        out[f"d{d}_boundary_um1_p_composite_ok"] = (fa * fb == p and not is_probable_prime(p))
        out[f"d{d}_boundary_um1_p_factor_a"] = fa
        out[f"d{d}_boundary_um1_p_factor_b"] = fb

    out["prime_pairs_certified"] = prime_pairs_certified
    out["obstruction_certified"] = obstruction_certified
    out["boundary_cases_ok"] = boundary_ok
    out["curve_checks_ok"] = curve_checks_ok
    out["curve_checks_total"] = curve_checks_total
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and prime_pairs_certified == sum(len(SEEDS[d]) for d in PRIME_PAIR_DS)
        and obstruction_certified == sum(len(SEEDS[d]) for d in OBSTRUCTED_DS)
        and boundary_ok == 2
        and curve_checks_ok == curve_checks_total
    )
    print("T-8346 universal BLS-3d integrality and Cornacchia CM norm verifier.")
    print("Prime pairs certified for d=1,3; exact reducibility obstruction for d=5,7.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
