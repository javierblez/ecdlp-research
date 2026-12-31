#!/usr/bin/env python3
"""Deterministic pure-stdlib census for ECDLP.R1012.H3 (T-10555).

Checks, for three explicit certified prime-order j=0 pseudo-Mersenne curves
(k = 24, 32, 40):
  * p = 2^k - c is prime, p = 1 (mod 3), r = #E_b(F_p) is prime and r = 1 mod 6;
  * the CM trace representation 4p = t^2 + 3 v^2 reproduces r as one of the
    six j=0 twists, and an explicit point G has order r;
  * absence of rational 2-torsion (x^3 + b has no root) and 3-torsion
    (psi_3 = 3 x (x^3 + 4b) has no affine point);
  * exact phi-equivariance phi(P) = (beta x, y) for doubling and chord
    addition on deterministic pseudo-random points, plus free G6 orbits;
  * multi-target vs single-target work conservation and cost accounting
    against the calibrated sqrt(6) order-6 Pollard-rho baseline.

Pure Python standard library only. Fixed seed, no external input.
Final stdout line: ECDLP_RESULT_JSON: {...}
"""

import json
import math

SEED = 10555

# Explicit certified parameters: (k, c, p, b, r, beta, t, v, Gx, Gy)
# p = 2^k - c, 4p = t^2 + 3v^2, E: y^2 = x^3 + b over F_p,
# r = p + 1 - trace, beta^2 + beta + 1 = 0 mod p, and G has order r.
CURVES = [
    (24, 3,
     16777213, 7, 16770451, 5097910,
     622, 4716, 6, 8949508),
    (32, 315,
     4294966981, 13, 4294939651, 3097197480,
     27331, 74011, 2, 213086585),
    (40, 789,
     1099511626987, 11, 1099509643963, 960335059614,
     400544, 1188502, 3, 263841980912),
]


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    if s == 1:
        return pow(a, (p + 1) // 4, p)
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    c = pow(z, q, p)
    x = pow(a, (q + 1) // 2, p)
    t = pow(a, q, p)
    m = s
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        x = x * b % p
        b2 = b * b % p
        t = t * b2 % p
        c = b2
        m = i
    return x


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


class LCG:
    def __init__(self, seed):
        self.state = seed & ((1 << 64) - 1)

    def next(self):
        self.state = (6364136223846793005 * self.state +
                      1442695040888963407) & ((1 << 64) - 1)
        return self.state

    def randbelow(self, n):
        return self.next() % n


def main():
    violations = []
    checks = 0
    doubling_checks = 0
    addition_checks = 0
    orbit_checks = 0
    torsion_checks = 0
    order_checks = 0
    curve_records = []
    cost_rows = []
    rng = LCG(SEED)

    for idx, (k, c, p, b, r, beta, t, v, gx, gy) in enumerate(CURVES):
        # 1. Prime, pseudo-Mersenne, j=0 and prime-order certification.
        curve_bad = 0

        def chk(cond):
            nonlocal checks, curve_bad
            checks += 1
            if not cond:
                violations.append(f"curve {idx}: check failed")
                curve_bad += 1
            return bool(cond)

        chk(p == (1 << k) - c)
        chk(is_prime(p))
        chk(p % 3 == 1)
        chk(b % p != 0)
        chk(is_prime(r))
        chk(r > 3)
        chk(r % 6 == 1)
        chk((beta * beta + beta + 1) % p == 0)
        chk(beta != 1 and pow(beta, 3, p) == 1)

        # CM trace representation and uniqueness among six j=0 twists.
        chk(t * t + 3 * v * v == 4 * p)
        traces = [t, -t, (t + 3 * v) // 2, -((t + 3 * v) // 2),
                  (t - 3 * v) // 2, -((t - 3 * v) // 2)]
        orders6 = [p + 1 - tr for tr in traces]
        chk(r in orders6)
        chk(p + 1 - 2 * math.isqrt(p) < r <= p + 1 + 2 * math.isqrt(p))

        # Explicit generator on E_b of prime order r.
        G = (gx, gy)
        chk((gy * gy - (gx * gx % p * gx + b)) % p == 0)
        chk(ec_mul(r, G, p) is None)
        chk(G is not None)
        order_checks += 1

        # 2. Absence of rational 2- and 3-torsion.
        # 2-torsion: x^3 = -b has a root iff (-b)^((p-1)/3) = 1 (p = 1 mod 3).
        no_2tors = pow((-b) % p, (p - 1) // 3, p) != 1
        # 3-torsion: psi_3 = 3 x (x^3 + 4b).
        # x = 0 gives a point iff b is a square.
        # x^3 = -4b gives a point iff -4b is a cube and -3b is a square.
        t3_x0 = pow(b, (p - 1) // 2, p) == 1
        cube_4b = pow((-4 * b) % p, (p - 1) // 3, p) == 1
        sq_3b = pow((-3 * b) % p, (p - 1) // 2, p) == 1
        no_3tors = (not t3_x0) and not (cube_4b and sq_3b)
        chk(no_2tors)
        chk(no_3tors)
        chk(r % 2 != 0 and r % 3 != 0)
        torsion_checks += 2

        # 3. Exact phi-equivariance: phi(x,y) = (beta*x, y).
        def phi(P):
            if P is None:
                return None
            return (beta * P[0] % p, P[1])

        # Orbit is a free G6 orbit: {+-P, +-phi(P), +-phi^2(P)} had 6 elements.
        for _ in range(4):
            s = 1 + rng.randbelow(r - 1)
            P = ec_mul(s, G, p)
            chk(P is not None)
            chk(phi(phi(phi(P))) == P)
            Porb = [P, ec_neg(P, p), phi(P), ec_neg(phi(P), p),
                    phi(phi(P)), ec_neg(phi(phi(P)), p)]
            chk(len(set(Porb)) == 6)
            orbit_checks += 1

        # Doubling equivariance on 20 deterministic random points.
        for _ in range(20):
            s = 1 + rng.randbelow(r - 1)
            P = ec_mul(s, G, p)
            dP = ec_add(P, P, p)
            chk(dP is not None)
            chk(phi(dP) == ec_add(phi(P), phi(P), p))
            doubling_checks += 1

        # Addition equivariance on 20 deterministic random pairs with x1 != x2.
        for _ in range(20):
            s1 = 1 + rng.randbelow(r - 1)
            P = ec_mul(s1, G, p)
            while True:
                s2 = 1 + rng.randbelow(r - 1)
                Q = ec_mul(s2, G, p)
                if Q[0] != P[0]:
                    break
            S = ec_add(P, Q, p)
            chk(S is not None)
            chk(phi(S) == ec_add(phi(P), phi(Q), p))
            addition_checks += 1

        # 4. Multi-target and amortized cost accounting vs sqrt(6) rho baseline.
        for M in (1, 4, 16, 64):
            floor_total = math.sqrt(M * r / 6.0)
            rho6_total = math.sqrt(math.pi * M * r / 12.0)
            generic_total = math.sqrt(math.pi * M * r / 2.0)
            floor_amort = math.sqrt(r / (6.0 * M))
            eps1 = 1e-9 * M * r
            eps2 = 1e-9 * r
            chk(6.0 * floor_total ** 2 >= M * r - eps1)
            chk((6.0 * floor_total) ** 2 >= 6.0 * M * r - 6.0 * eps1)
            chk(6.0 * M * floor_amort ** 2 >= r - eps2)
            chk(rho6_total >= floor_total - 1e-9 * floor_total)
            chk(abs(generic_total / rho6_total - math.sqrt(6.0)) < 1e-12)
            cost_rows.append({
                "k": k, "M": M,
                "floor_total": round(floor_total, 6),
                "rho6_total": round(rho6_total, 6),
                "generic_total": round(generic_total, 6),
                "floor_amort": round(floor_amort, 9),
            })

        curve_records.append({
            "k": k, "c": c, "p": p, "b": b, "r": r, "beta": beta,
            "t": t, "v": v, "G": [gx, gy],
            "r_mod_6": r % 6,
            "no_2_torsion": no_2tors,
            "no_3_torsion": no_3tors,
            "curve_check_failures": curve_bad,
        })

    result = {
        "ok": len(violations) == 0,
        "task": "T-10555",
        "seed": SEED,
        "curves_verified": len(curve_records),
        "total_checks": checks,
        "doubling_equivariance_checks": doubling_checks,
        "addition_equivariance_checks": addition_checks,
        "g6_orbit_checks": orbit_checks,
        "torsion_checks": torsion_checks,
        "order_checks": order_checks,
        "violations": len(violations),
        "sqrt6_ratio": round(math.sqrt(6.0), 12),
        "cost_rows": cost_rows,
        "curves": curve_records,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
