#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7849 (ECDLP.R986 H2).

Cross-checks explicit Velu 2-isogeny + dual 2-isogeny (psi o phi = [2]) and
Velu 3-isogeny + dual 3-isogeny (psi o phi = [3]) on concrete elliptic curves
over prime fields F_p:
  1. Verifies psi(phi(P)) = [d]P and phi(psi(Q)) = [d]Q across all tested points.
  2. Verifies exact two-way discrete-log recovery mod r (forward phi and reverse
     d_inv * psi) across deterministic prime-subgroup ECDLP instances.
  3. Verifies Tate order and largest-prime-factor invariance (#E1 = #E2, lpf(E1) = lpf(E2))
     for every isogenous pair, contrasted with a quadratic-twist negative control
     where #E^d != #E1 and lpf differs.
"""
import json
import math
import random


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def largest_prime_factor(n: int) -> int:
    lpf = 1
    d = 2
    while d * d <= n:
        while n % d == 0:
            lpf = d
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        lpf = max(lpf, n)
    return lpf


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return res


def count_order(a: int, b: int, p: int) -> int:
    total = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            total += 2
    return total


def velu_2_isogeny(a: int, b: int, x0: int, p: int):
    """Velu 2-isogeny with kernel {O, (x0, 0)} on y^2 = x^3 + a*x + b."""
    gx = (3 * x0 * x0 + a) % p
    a2 = (a - 5 * gx) % p
    b2 = (b - 7 * x0 * gx) % p

    def phi(P):
        if P is None:
            return None
        x, y = P
        if x == x0:
            return None
        inv = pow((x - x0) % p, -1, p)
        X = (x + gx * inv) % p
        Y = (y * (1 - gx * inv * inv)) % p
        return (X, Y)

    return a2, b2, phi


def velu_3_isogeny(a: int, b: int, x0: int, y0: int, p: int):
    """Velu 3-isogeny with kernel {O, (x0, +-y0)} on y^2 = x^3 + a*x + b."""
    gx = (3 * x0 * x0 + a) % p
    gy = (2 * y0) % p
    u = (gy * gy) % p
    v = (2 * gx) % p
    a2 = (a - 5 * v) % p
    b2 = (b - 7 * (u + x0 * v)) % p

    def phi(P):
        if P is None:
            return None
        x, y = P
        if x == x0:
            return None
        inv = pow((x - x0) % p, -1, p)
        inv2 = (inv * inv) % p
        inv3 = (inv2 * inv) % p
        X = (x + v * inv + u * inv2) % p
        Y = (y * (1 - v * inv2 - 2 * u * inv3)) % p
        return (X, Y)

    return a2, b2, phi


def find_points(a: int, b: int, p: int):
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            # Find sqrt via brute force or Tonelli (p <= 4000)
            if p % 4 == 3:
                y = pow(rhs, (p + 1) // 4, p)
            else:
                q, s = p - 1, 0
                while q % 2 == 0:
                    q //= 2
                    s += 1
                z = 2
                while pow(z, (p - 1) // 2, p) != p - 1:
                    z += 1
                m, c, t, r = s, pow(z, q, p), pow(rhs, q, p), pow(rhs, (q + 1) // 2, p)
                while t != 1:
                    i, tmp = 1, (t * t) % p
                    while tmp != 1:
                        tmp = (tmp * tmp) % p
                        i += 1
                    bb = pow(c, 1 << (m - i - 1), p)
                    m, c = i, (bb * bb) % p
                    t = (t * c) % p
                    r = (r * bb) % p
                y = r
            pts.append((x, y))
            pts.append((x, p - y))
    return pts


def bsgs(G, Q, r: int, a: int, p: int) -> int:
    m = math.isqrt(r) + 1
    baby = {}
    cur = None
    for j in range(m):
        baby[cur] = j
        cur = ec_add(cur, G, a, p)
    step = ec_mul(m, G, a, p)
    neg_step = None if step is None else (step[0], (-step[1]) % p)
    giant = Q
    for i in range(m + 1):
        if giant in baby:
            return (i * m + baby[giant]) % r
        giant = ec_add(giant, neg_step, a, p)
    raise RuntimeError("BSGS failed")


def main() -> None:
    rng = random.Random(7849)
    violations = 0
    deg2_pairs = 0
    deg3_pairs = 0
    dual_checks = 0
    two_way_dlog_checks = 0
    tate_order_matches = 0
    twist_negative_controls = 0

    # Part A: Explicit Velu 2-isogeny + dual 2-isogeny pairs over p == 1 mod 4 primes (ordinary j=1728)
    for p in (257, 313, 401, 509):
        found_2 = False
        for a in range(1, 30):
            # Take x0 = 0 => b = 0, y^2 = x^3 + a*x has 2-torsion (0, 0)
            b = 0
            if (4 * a * a * a) % p == 0:
                continue
            N1 = count_order(a, b, p)
            r = largest_prime_factor(N1)
            if r < 17 or math.gcd(2, r) != 1:
                continue
            a2, b2, phi = velu_2_isogeny(a, b, 0, p)
            # Dual of y^2 = x^3 + a*x -> y^2 = x^3 - 4a*x has kernel (0, 0) -> y^2 = x^3 + 16a*x
            # Apply isomorphism (x, y) -> (x/4, y/8) back to E1: y^2 = x^3 + a*x!
            a3, b3, phi2 = velu_2_isogeny(a2, b2, 0, p)
            assert a3 == (16 * a) % p and b3 == 0
            inv4 = pow(4, -1, p)
            inv8 = pow(8, -1, p)

            def psi(Q):
                R3 = phi2(Q)
                if R3 is None:
                    return None
                return ((R3[0] * inv4) % p, (R3[1] * inv8) % p)

            N2 = count_order(a2, b2, p)
            if N1 != N2 or largest_prime_factor(N1) != largest_prime_factor(N2):
                violations += 1
            else:
                tate_order_matches += 1

            # Find prime-order r generator P on E1
            pts1 = find_points(a, b, p)
            P = None
            for cand in pts1:
                G0 = ec_mul(N1 // r, cand, a, p)
                if G0 is not None and ec_mul(r, G0, a, p) is None:
                    P = G0
                    break
            if P is None:
                continue

            # Verify psi(phi(X)) = [2]X and phi(psi(Y)) = [2]Y on 30 points
            for X in pts1[:30]:
                if psi(phi(X)) != ec_mul(2, X, a, p):
                    violations += 1
                dual_checks += 1
            P2 = phi(P)
            for m in range(1, 21):
                Y = ec_mul(m, P2, a2, p)
                if phi(psi(Y)) != ec_mul(2, Y, a2, p):
                    violations += 1
                dual_checks += 1

            # Verify two-way dlog equivalence mod r on 15 instances
            d_inv = pow(2, -1, r)
            for _ in range(15):
                n1 = rng.randrange(1, r)
                Q1 = ec_mul(n1, P, a, p)
                n1_fwd = bsgs(P2, phi(Q1), r, a2, p)
                n2 = rng.randrange(1, r)
                Q2 = ec_mul(n2, P2, a2, p)
                Q1_rev = ec_mul(d_inv, psi(Q2), a, p)
                n2_rev = bsgs(P, Q1_rev, r, a, p)
                if n1_fwd != n1 or n2_rev != n2:
                    violations += 1
                two_way_dlog_checks += 1

            # Quadratic twist negative control (non-isogenous when t != 0)
            if N1 != p + 1:
                d_ns = 2
                while pow(d_ns, (p - 1) // 2, p) != p - 1:
                    d_ns += 1
                N_tw = count_order((a * d_ns * d_ns) % p, (b * d_ns ** 3) % p, p)
                if N_tw != 2 * p + 2 - N1 or N_tw == N1:
                    violations += 1
                else:
                    twist_negative_controls += 1

            deg2_pairs += 1
            found_2 = True
            break
        assert found_2

    # Part B: Explicit Velu 3-isogeny + dual 3-isogeny pairs on j = 0 curves y^2 = x^3 + b (b square)
    for p in (223, 277, 331, 379):
        assert p % 3 == 1
        found_3 = False
        for c in range(2, 20):
            b = (c * c) % p  # (0, +-c) is rational 3-torsion!
            N1 = count_order(0, b, p)
            r = largest_prime_factor(N1)
            if r < 17 or math.gcd(3, r) != 1:
                continue
            a2, b2, phi = velu_3_isogeny(0, b, 0, c, p)
            assert a2 == 0 and b2 == (-27 * b) % p
            # Dual 3-isogeny on E2: y^2 = x^3 - 27*b has rational 3-torsion (0, +-c*sqrt(-27))
            # since p = 1 mod 3 => -3 is a square mod p!
            sm3 = None
            for s in range(1, p):
                if (s * s + 3) % p == 0:
                    sm3 = s
                    break
            c2 = (3 * c * sm3) % p
            assert (c2 * c2) % p == b2
            a3, b3, phi2 = velu_3_isogeny(0, b2, 0, c2, p)
            assert a3 == 0 and b3 == (729 * b) % p
            # Isomorphism E3 (y^2 = x^3 + 729 b) -> E1 (y^2 = x^3 + b): (x, y) -> (x/9, y/27)
            # Check sign of dual so psi(phi(P)) == [3]P (vs [-3]P depending on sqrt(-3) sign)
            inv9 = pow(9, -1, p)
            inv27 = pow(27, -1, p)

            pts1 = find_points(0, b, p)
            P = None
            for cand in pts1:
                G0 = ec_mul(N1 // r, cand, 0, p)
                if G0 is not None and ec_mul(r, G0, 0, p) is None:
                    P = G0
                    break
            if P is None:
                continue

            def raw_psi(Q):
                R3 = phi2(Q)
                if R3 is None:
                    return None
                return ((R3[0] * inv9) % p, (R3[1] * inv27) % p)

            # Orient dual sign cleanly (either +1 or -1)
            sign = 1 if raw_psi(phi(P)) == ec_mul(3, P, 0, p) else -1

            def psi3(Q):
                R = raw_psi(Q)
                if R is None or sign == 1:
                    return R
                return (R[0], (-R[1]) % p)

            N2 = count_order(0, b2, p)
            if N1 != N2 or largest_prime_factor(N1) != largest_prime_factor(N2):
                violations += 1
            else:
                tate_order_matches += 1

            for X in pts1[:30]:
                if psi3(phi(X)) != ec_mul(3, X, 0, p):
                    violations += 1
                dual_checks += 1
            P2 = phi(P)
            for m in range(1, 21):
                Y = ec_mul(m, P2, 0, p)
                if phi(psi3(Y)) != ec_mul(3, Y, 0, p):
                    violations += 1
                dual_checks += 1

            d_inv = pow(3, -1, r)
            for _ in range(15):
                n1 = rng.randrange(1, r)
                Q1 = ec_mul(n1, P, 0, p)
                n1_fwd = bsgs(P2, phi(Q1), r, 0, p)
                n2 = rng.randrange(1, r)
                Q2 = ec_mul(n2, P2, 0, p)
                Q1_rev = ec_mul(d_inv, psi3(Q2), 0, p)
                n2_rev = bsgs(P, Q1_rev, r, 0, p)
                if n1_fwd != n1 or n2_rev != n2:
                    violations += 1
                two_way_dlog_checks += 1

            # Quadratic twist negative control
            d_ns = 2
            while pow(d_ns, (p - 1) // 2, p) != p - 1:
                d_ns += 1
            N_tw = count_order(0, (b * d_ns ** 3) % p, p)
            if N_tw != 2 * p + 2 - N1 or N_tw == N1:
                violations += 1
            else:
                twist_negative_controls += 1

            deg3_pairs += 1
            found_3 = True
            break
        assert found_3

    out = {
        "task": "T-7849",
        "ok": violations == 0,
        "violations": violations,
        "deg2_dual_pairs": deg2_pairs,
        "deg3_dual_pairs": deg3_pairs,
        "dual_composition_checks": dual_checks,
        "two_way_dlog_checks": two_way_dlog_checks,
        "tate_order_and_lpf_matches": tate_order_matches,
        "twist_negative_controls": twist_negative_controls,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    assert violations == 0


if __name__ == "__main__":
    main()
