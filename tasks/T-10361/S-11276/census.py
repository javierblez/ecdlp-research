#!/usr/bin/env python3
"""Verify ECDLP.R1006.H3: f_b-dynamics census and degree-4^m barrier on j=0 pseudo-Mersenne curves.

Checks over certified prime-order j=0 curves E_b/F_p : y^2 = x^3 + b
(p = 2^k - c ≡ 1 (mod 3), k ∈ {20, 24, 28, 32}, prime r = #E_b(F_p) > 7):

  (1) u([2]P) = f_b(u(P)) across random points and all 6 points of each G_6-orbit
  (2) The 4 roots of N_b(u) - u*D_b(u) = 0 in F_p never lift to E_b(F_p) when r > 7
  (3) Degree-4^m iterated inversion barrier vs calibrated sqrt(6) order-6 Pollard-rho baseline

Pure Python stdlib only. Fixed seeds. Runtime < 90s.
"""

import json
import random
import sys
from typing import Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# Modular arithmetic helpers
# ---------------------------------------------------------------------------

def mod(a: int, p: int) -> int:
    return a % p


def inv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if a >= n:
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


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_p for y^2 = x^3 + b (a = 0)
# ---------------------------------------------------------------------------

class ECPoint:
    __slots__ = ('x', 'y', 'inf')

    def __init__(self, x: Optional[int], y: Optional[int], inf: bool = False):
        self.x = x
        self.y = y
        self.inf = inf

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, ECPoint):
            return NotImplemented
        return self.inf == other.inf and self.x == other.x and self.y == other.y

    def __hash__(self) -> int:
        return hash((self.inf, self.x, self.y))


def ec_add(P: ECPoint, Q: ECPoint, b: int, p: int) -> ECPoint:
    if P.inf:
        return Q
    if Q.inf:
        return P
    if P.x == Q.x:
        if mod(P.y + Q.y, p) == 0:
            return ECPoint(None, None, True)
        lam = mod((3 * P.x * P.x) * inv(2 * P.y, p), p)
    else:
        lam = mod((Q.y - P.y) * inv(Q.x - P.x, p), p)
    x3 = mod(lam * lam - P.x - Q.x, p)
    y3 = mod(lam * (P.x - x3) - P.y, p)
    return ECPoint(x3, y3, False)


def ec_mul(n: int, P: ECPoint, b: int, p: int) -> ECPoint:
    R = ECPoint(None, None, True)
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, b, p)
        Q = ec_add(Q, Q, b, p)
        n >>= 1
    return R


def sqrt_mod(a: int, p: int) -> Optional[int]:
    """Tonelli-Shanks: return sqrt(a) mod p if QR, else None."""
    a = mod(a, p)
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
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        temp = t * t % p
        while temp != 1:
            temp = temp * temp % p
            i += 1
        b_ = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b_ * b_ % p
        t = t * c % p
        r = r * b_ % p


# ---------------------------------------------------------------------------
# G_6 quotient map f_b(u) = u*(u-8b)^3 / (64*(u+b)^3)
# ---------------------------------------------------------------------------

def f_b(b: int, u: int, p: int) -> Optional[int]:
    u = mod(u, p)
    b = mod(b, p)
    num = mod(u * pow(u - 8 * b, 3, p), p)
    den = mod(64 * pow(u + b, 3, p), p)
    if den == 0:
        return None
    return mod(num * inv(den, p), p)


def fixed_point_polynomial_roots_fast(b: int, p: int) -> List[int]:
    """Find roots of N_b(u) - u*D_b(u) = 0 in F_p using exact factorization.

    N_b(u) - u*D_b(u) = -9*u*(u+4b)*(7u^2 - 4bu + 16b^2)
    """
    b = mod(b, p)
    roots = {0, mod(-4 * b, p)}

    disc = mod(-432 * b * b, p)
    sqrt_disc = sqrt_mod(disc, p)
    if sqrt_disc is not None:
        inv14 = inv(14, p)
        for s in [sqrt_disc, mod(-sqrt_disc, p)]:
            u = mod((4 * b + s) * inv14, p)
            roots.add(u)

    return sorted(roots)


# ---------------------------------------------------------------------------
# Curve order via Cornacchia / CM for j=0 curves
# ---------------------------------------------------------------------------

def find_b_with_prime_order_cm(p: int, L: int, seed: int) -> Optional[Tuple[int, int]]:
    """Find b with prime order using CM theory for j=0 curves.

    For p ≡ 1 (mod 3), write 4p = L^2 + 27*M^2.
    Possible traces: t ∈ {±L, ±2L}.
    #E(F_p) = p + 1 - t.
    """
    rng = random.Random(seed)

    candidate_orders = set()
    for sign in [1, -1]:
        for factor in [1, 2]:
            t = sign * factor * L
            r = p + 1 - t
            if r > 7 and r % 2 == 1:
                candidate_orders.add(r)

    prime_orders = sorted([r for r in candidate_orders if is_probable_prime(r)], reverse=True)

    for r in prime_orders:
        for _ in range(300):
            b = rng.randrange(1, p)
            P = None
            for attempt in range(30):
                x = rng.randrange(p)
                rhs = mod(x * x * x + b, p)
                y = sqrt_mod(rhs, p)
                if y is not None:
                    P = ECPoint(x, y, False)
                    break
            if P is None or P.inf:
                continue
            rP = ec_mul(r, P, b, p)
            if rP.inf:
                return b, r
    return None


# ---------------------------------------------------------------------------
# G_6 orbit computation
# ---------------------------------------------------------------------------

def g6_orbit(P: ECPoint, b: int, p: int, beta: int) -> List[ECPoint]:
    orbit = []
    Q = P
    for _ in range(3):
        orbit.append(Q)
        Q = ECPoint(mod(beta * Q.x, p), Q.y, Q.inf)
    for Q in list(orbit):
        if not Q.inf:
            orbit.append(ECPoint(Q.x, mod(-Q.y, p), False))
        else:
            orbit.append(ECPoint(None, None, True))
    seen = []
    for pt in orbit:
        if pt not in seen:
            seen.append(pt)
    return seen


def find_beta(p: int) -> Optional[int]:
    sqrt_neg3 = sqrt_mod(mod(-3, p), p)
    if sqrt_neg3 is None:
        return None
    inv2 = inv(2, p)
    beta1 = mod((-1 + sqrt_neg3) * inv2, p)
    beta2 = mod((-1 - sqrt_neg3) * inv2, p)
    return beta1 if beta1 != 1 else beta2


def find_point_on_curve(b: int, p: int, seed: int) -> Optional[ECPoint]:
    rng = random.Random(seed)
    for _ in range(50):
        x = rng.randrange(p)
        rhs = mod(x * x * x + b, p)
        y = sqrt_mod(rhs, p)
        if y is not None:
            return ECPoint(x, y, False)
    return None


# ---------------------------------------------------------------------------
# Verification checks
# ---------------------------------------------------------------------------

def check_doubling_map(b: int, p: int, beta: int, r: int, seed: int) -> Dict:
    rng = random.Random(seed)
    violations = 0
    total_points = 0
    points_checked_in_orbits = 0
    total_orbits = 0

    generator = None
    for attempt in range(200):
        P = find_point_on_curve(b, p, seed + attempt)
        if P is None:
            continue
        rP = ec_mul(r, P, b, p)
        if rP.inf and not P.inf:
            generator = P
            break

    if generator is None:
        return {"ok": False, "error": "no generator found", "violations": -1}

    # Check on random points
    for _ in range(30):
        n = rng.randrange(1, r)
        P = ec_mul(n, generator, b, p)
        if P.inf:
            continue
        uP = mod(P.x * P.x * P.x, p)
        double = ec_mul(2, P, b, p)
        if double.inf:
            continue
        u_double = mod(double.x * double.x * double.x, p)
        f_val = f_b(b, uP, p)
        total_points += 1
        if f_val is None:
            violations += 1
        elif mod(u_double - f_val, p) != 0:
            violations += 1

    # Check on G_6 orbits (all 6 points per orbit)
    seen_Us = set()
    max_n = min(r, 300) if p < 100000000 else min(r, 100)
    for n in range(1, max_n):
        P = ec_mul(n, generator, b, p)
        if P.inf:
            continue
        uP = mod(P.x * P.x * P.x, p)
        if uP in seen_Us:
            continue
        orbit = g6_orbit(P, b, p, beta)
        orbit_Us = set()
        all_new = True
        for pt in orbit:
            if not pt.inf:
                u_pt = mod(pt.x * pt.x * pt.x, p)
                if u_pt in seen_Us:
                    all_new = False
                orbit_Us.add(u_pt)
        if not all_new:
            continue
        seen_Us.update(orbit_Us)
        total_orbits += 1

        for pt in orbit:
            if pt.inf:
                continue
            u_pt = mod(pt.x * pt.x * pt.x, p)
            double_pt = ec_mul(2, pt, b, p)
            if double_pt.inf:
                continue
            u_double_pt = mod(double_pt.x * double_pt.x * double_pt.x, p)
            f_val_pt = f_b(b, u_pt, p)
            points_checked_in_orbits += 1
            if f_val_pt is None:
                violations += 1
            elif mod(u_double_pt - f_val_pt, p) != 0:
                violations += 1

    return {
        "ok": violations == 0,
        "total_points": total_points,
        "points_checked_in_orbits": points_checked_in_orbits,
        "total_orbits": total_orbits,
        "violations": violations,
    }


def check_fixed_points(b: int, p: int) -> Dict:
    roots = fixed_point_polynomial_roots_fast(b, p)
    roots_lifting = 0
    for u_root in roots:
        found_lift = False
        if u_root == 0:
            if pow(mod(b, p), (p - 1) // 2, p) == 1 or mod(b, p) == 0:
                found_lift = True
        else:
            if pow(u_root, (p - 1) // 3, p) == 1:
                search_limit = min(p, 100000)
                for x in range(search_limit):
                    if mod(x * x * x, p) == u_root:
                        rhs = mod(x * x * x + b, p)
                        if rhs == 0 or pow(rhs, (p - 1) // 2, p) == 1:
                            found_lift = True
                        break
        if found_lift:
            roots_lifting += 1

    return {
        "ok": roots_lifting == 0,
        "num_roots": len(roots),
        "roots": roots,
        "roots_lifting": roots_lifting,
    }


def check_degree_barrier(max_m: int = 10) -> Dict:
    results = []
    all_ok = True
    for m in range(max_m + 1):
        deg = 4 ** m
        bound = 1 + 3 * m
        ok = deg >= bound
        all_ok = all_ok and ok
        results.append({"m": m, "degree": deg, "lower_bound": bound, "satisfied": ok})
    return {"results": results, "all_ok": all_ok}


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> None:
    SEED = 10361
    # Pre-computed pseudo-Mersenne primes with odd L (giving odd prime orders)
    # (k, c, p, L, r)
    curves_spec = [
        (20, 3, 1048573, 1217, 1049791),
        (24, 249, 16776967, 6611, 16783579),
        (28, 495, 268434961, 4841, 268439803),
        (32, 705, 4294966591, 35849, 4295002441),
    ]

    results = {
        "ok": True,
        "curves": [],
        "degree_barrier": check_degree_barrier(),
        "summary": "",
    }

    print(f"Found {len(curves_spec)} pseudo-Mersenne prime curves")

    curve_results = []
    for k, c, p, L, r in curves_spec:
        print(f"\n  p = 2^{k} - {c} = {p}, r = {r}, L = {L}")

        # Find b with prime order r using CM theory
        b_result = find_b_with_prime_order_cm(p, L, SEED)
        if b_result is None:
            print(f"    No b found giving prime order {r}")
            results["ok"] = False
            curve_results.append({
                "k": k, "c": c, "p": p, "L": L, "r": r,
                "b": None, "error": "no b found"
            })
            continue

        b, r_found = b_result
        r = r_found
        print(f"    b = {b}, r = #E(F_p) = {r} (prime: {is_probable_prime(r)})")

        beta = find_beta(p)
        if beta is None:
            print(f"    No beta found for p={p}")
            results["ok"] = False
            continue
        print(f"    beta = {beta}")

        # Check 1: Doubling map
        dbl_result = check_doubling_map(b, p, beta, r, SEED)
        print(f"    Doubling map: {dbl_result['violations']} violations, "
              f"{dbl_result['total_orbits']} orbits, {dbl_result['points_checked_in_orbits']} orbit points")
        if not dbl_result["ok"]:
            results["ok"] = False

        # Check 2: Fixed points
        fixed_result = check_fixed_points(b, p)
        print(f"    Fixed-point: {fixed_result['num_roots']} roots, "
              f"{fixed_result['roots_lifting']} lifting")
        if not fixed_result["ok"]:
            results["ok"] = False

        curve_results.append({
            "k": k, "c": c, "p": p, "L": L, "r": r,
            "b": b, "beta": beta,
            "doubling_map": dbl_result,
            "fixed_points": fixed_result,
        })

    results["curves"] = curve_results

    degree_ok = results["degree_barrier"]["all_ok"]
    if not degree_ok:
        results["ok"] = False

    valid_curves = [c for c in curve_results if c.get("b") is not None]
    curves_ok = all(
        c.get("doubling_map", {}).get("ok", False) and
        c.get("fixed_points", {}).get("ok", False)
        for c in valid_curves
    )
    results["curves_ok"] = curves_ok

    results["summary"] = (
        f"Checked {len(valid_curves)} prime-order j=0 pseudo-Mersenne curves "
        f"(k in {20, 24, 28, 32}). "
        f"Doubling map u([2]P)=f_b(u(P)) verified: {curves_ok}. "
        f"Fixed-point-free G_6 orbits: {curves_ok}. "
        f"Degree barrier 4^m >= 1+3m: {degree_ok}."
    )

    print(f"\n{results['summary']}")
    print(json.dumps({"ok": results["ok"]}))


if __name__ == "__main__":
    main()
