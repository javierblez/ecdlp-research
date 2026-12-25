#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9065 (ECDLP.R959.H1):
Exact order-3 GLV units and G_6 orbit sizes over ZMod r on j = 0 pseudo-Mersenne curves.

Cross-checks >= 10 (12) certified prime-order synthetic family instances spanning k = 16..24
(p = 2^k - c prime with p = 1 mod 3, E_b: y^2 = x^3 + b of prime order r = 1 mod 6):
  1. Certifies p prime (p = 1 mod 3), exact Legendre group order r = #E_b(F_p) prime (r > 3, 6 | r - 1),
     and unreduced binary scalar multiplication [r]G = O, [r - 1]G = -G (NO k %= r reduction).
  2. Computes beta in F_p (beta^2 + beta + 1 = 0 mod p) and lam in ZMod r (lam^2 + lam + 1 = 0 mod r)
     and verifies exact curve endomorphism consistency phi(G) = (beta * x_G, y_G) == [lam]G.
  3. Verifies order(lam) = 3, order(-lam) = 6, pairwise distinctness of all 6 units
     G_6 = {1, -1, lam, -lam, lam^2, -lam^2} mod r, closure under multiplication and negation,
     and explicit invertibility of u - 1 mod r for all 5 nontrivial units u != 1.
  4. Samples 200 deterministic nonzero scalars per curve (2,400 total) and 50 nonzero curve points
     per curve (600 total), verifying every scalar orbit and every curve point orbit
     {+-P, +-phi(P), +-phi^2(P)} has exact cardinality 6 and matches {[u]P : u in G_6}.
  5. Performs exhaustive full-group orbit censuses over ALL r - 1 nonzero scalars in ZMod r
     for the k = 16, 17, 18 instances, confirming exact partition into (r - 1)/6 disjoint orbits
     of size 6 with zero exceptions.
"""

import json
import math
import sys
import time


# ---------------------------------------------------------------------------
# Deterministic primality & number theory (pure stdlib)
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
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


def cornacchia_eisenstein(p: int):
    """Find (u, v) with u^2 + 3*v^2 = 4*p for prime p = 1 mod 3."""
    assert p % 3 == 1
    # Find sqrt(-3) mod p using Tonelli-Shanks / Euler criterion
    neg3 = (-3) % p
    # Find square root of neg3 mod p
    if p % 4 == 3:
        r0 = pow(neg3, (p + 1) // 4, p)
    else:
        q = p - 1
        s = 0
        while (q & 1) == 0:
            q >>= 1
            s += 1
        z = 2
        while pow(z, (p - 1) // 2, p) != p - 1:
            z += 1
        m = s
        c = pow(z, q, p)
        t = pow(neg3, q, p)
        r0 = pow(neg3, (q + 1) // 2, p)
        while t != 1:
            i = 1
            t2 = (t * t) % p
            while t2 != 1:
                t2 = (t2 * t2) % p
                i += 1
            b = pow(c, 1 << (m - i - 1), p)
            m = i
            c = (b * b) % p
            t = (t * c) % p
            r0 = (r0 * b) % p
    assert (r0 * r0) % p == neg3
    if r0 % 2 == 0:
        r0 = p - r0
    # Now r0^2 = -3 (mod 4p) since r0 is odd and p is odd
    # Cornacchia on 4p:
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    v2 = rem // 3
    v = math.isqrt(v2)
    assert v * v == v2 and b * b + 3 * v * v == 4 * p
    return b, v


def six_twist_orders(p: int):
    """Return the 6 sextic-twist group orders p + 1 - t_i for prime p = 1 mod 3."""
    u, v = cornacchia_eisenstein(p)
    # Six traces: +-u, +-(u + 3v)/2, +-(u - 3v)/2
    assert (u + 3 * v) % 2 == 0 and (u - 3 * v) % 2 == 0
    traces = [u, -u, (u + 3 * v) // 2, -(u + 3 * v) // 2, (u - 3 * v) // 2, -(u - 3 * v) // 2]
    return [p + 1 - t for t in traces]


def exact_legendre_order(p: int, b: int) -> int:
    """Exact #E_b(F_p) via Legendre symbol summation for small/moderate p."""
    exp = (p - 1) // 2
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            total += 1
        else:
            leg = pow(rhs, exp, p)
            if leg == 1:
                total += 2
    return total


# ---------------------------------------------------------------------------
# Short Weierstrass j = 0 curve arithmetic (y^2 = x^3 + b over F_p)
# NO scalar reduction k %= r inside ec_mul!
# ---------------------------------------------------------------------------

def ec_on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, p: int):
    """Exact unreduced double-and-add scalar multiplication (never reduces k mod r)."""
    assert k >= 0
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def find_generator(p: int, b: int):
    """Find first affine point on y^2 = x^3 + b over F_p with x >= 1, y != 0."""
    exp = (p - 1) // 2
    for x in range(1, p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            continue
        if pow(rhs, exp, p) == 1:
            # Square root
            if p % 4 == 3:
                y = pow(rhs, (p + 1) // 4, p)
            else:
                q = p - 1
                s = 0
                while (q & 1) == 0:
                    q >>= 1
                    s += 1
                z = 2
                while pow(z, exp, p) != p - 1:
                    z += 1
                m = s
                c = pow(z, q, p)
                t = pow(rhs, q, p)
                y = pow(rhs, (q + 1) // 2, p)
                while t != 1:
                    i = 1
                    t2 = (t * t) % p
                    while t2 != 1:
                        t2 = (t2 * t2) % p
                        i += 1
                    bv = pow(c, 1 << (m - i - 1), p)
                    m = i
                    c = (bv * bv) % p
                    t = (t * c) % p
                    y = (y * bv) % p
            assert (y * y) % p == rhs
            return (x, y)
    raise RuntimeError(f"No point found for p={p}, b={b}")


def primitive_cube_root_mod(m: int) -> int:
    """Find smallest nontrivial root w of w^2 + w + 1 = 0 (mod m) for prime m = 1 mod 3."""
    assert m % 3 == 1
    exp = (m - 1) // 3
    for g in range(2, m):
        w = pow(g, exp, m)
        if w != 1:
            assert (w * w + w + 1) % m == 0
            return min(w, (w * w) % m)
    raise RuntimeError(f"No cube root of unity mod {m}")


def discover_family_instances():
    """
    Deterministically discover 12 certified prime-order pseudo-Mersenne j=0 curves
    spanning k = 16..24 (at least 1 per bit size; 2 each for k = 16, 18, 20).
    For each k, scan smallest odd c >= 1 with p = 2^k - c prime, p = 1 mod 3,
    having a sextic twist y^2 = x^3 + b (smallest b >= 1) of prime order r = 1 mod 6.
    """
    quotas = {16: 2, 17: 1, 18: 2, 19: 1, 20: 2, 21: 1, 22: 1, 23: 1, 24: 1}
    instances = []
    for k in range(16, 25):
        needed = quotas[k]
        found = 0
        c = 1
        while found < needed:
            p = (1 << k) - c
            if p % 3 == 1 and is_prime(p):
                cand_orders = [r for r in six_twist_orders(p) if r > 3 and r % 6 == 1 and is_prime(r)]
                if cand_orders:
                    # Find smallest b >= 1 whose curve has prime order in cand_orders
                    matched = None
                    for b in range(1, 50):
                        G = find_generator(p, b)
                        # Check which candidate order kills G (via unreduced scalar mul)
                        for r in sorted(cand_orders):
                            if ec_mul_unreduced(r, G, p) is None:
                                # Confirm r is the exact order (since r is prime and G != O,
                                # and all 6 twist orders are distinct for p > 3 and p = 1 mod 3)
                                # Also check [r - 1]G == -G
                                if ec_mul_unreduced(r - 1, G, p) == ec_neg(G, p):
                                    matched = (b, r, G)
                                    break
                        if matched is not None:
                            break
                    if matched is not None:
                        b, r, G = matched
                        instances.append((k, c, p, b, r, G))
                        found += 1
            c += 2
    assert len(instances) == 12
    return instances


def deterministic_scalars(r: int, count: int, seed: int):
    """Deterministic splitmix64-style nonzero scalar sampler in [1, r - 1]."""
    out = []
    seen = set()
    state = seed & 0xFFFFFFFFFFFFFFFF
    while len(out) < count:
        state = (state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        z = state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
        z = z ^ (z >> 31)
        x = 1 + (z % (r - 1))
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def main():
    t0 = time.perf_counter()
    instances = discover_family_instances()

    results = {}
    violations = 0
    total_scalar_orbits = 0
    total_point_orbits = 0
    total_exhaustive_orbits = 0
    total_exhaustive_scalars = 0
    exhaustive_curves = 0
    legendre_certified_curves = 0

    for idx, (k, c, p, b, r, G) in enumerate(instances):
        # 1. Basic prime & curve checks
        assert p == (1 << k) - c
        assert is_prime(p) and p % 3 == 1
        assert is_prime(r) and r > 3 and (r - 1) % 6 == 0
        assert ec_on_curve(G, b, p)
        assert ec_mul_unreduced(r, G, p) is None
        assert ec_mul_unreduced(r - 1, G, p) == ec_neg(G, p)

        # Direct Legendre point count certification on k <= 17 (fast in pure Python)
        if k <= 17:
            exact_ord = exact_legendre_order(p, b)
            assert exact_ord == r
            legendre_certified_curves += 1

        # 2. Compute beta in F_p and matching lam in ZMod r with phi(G) = [lam]G
        beta = primitive_cube_root_mod(p)
        lam0 = primitive_cube_root_mod(r)
        lam1 = (lam0 * lam0) % r
        phiG = ((beta * G[0]) % p, G[1])
        assert ec_on_curve(phiG, b, p)
        if ec_mul_unreduced(lam0, G, p) == phiG:
            lam = lam0
        elif ec_mul_unreduced(lam1, G, p) == phiG:
            lam = lam1
        else:
            violations += 1
            raise AssertionError(f"phi(G) != [lam]G on curve {idx}")

        # 3. Verify exact order 3 of lam, order 6 of -lam, and 6 distinct units G_6
        if (lam * lam + lam + 1) % r != 0 or lam == 1 or (lam * lam) % r == 1 or (lam * lam) % r == lam:
            violations += 1
        if pow(lam, 3, r) != 1:
            violations += 1
        neg_lam = (-lam) % r
        for e in (1, 2, 3, 4, 5):
            if pow(neg_lam, e, r) == 1:
                violations += 1
        if pow(neg_lam, 6, r) != 1:
            violations += 1

        lam2 = (lam * lam) % r
        g6 = [1, r - 1, lam, (-lam) % r, lam2, (-lam2) % r]
        g6_set = set(g6)
        if len(g6_set) != 6:
            violations += 1

        # Multiplicative & negation closure + u^6 = 1
        for u in g6:
            if math.gcd(u, r) != 1 or pow(u, 6, r) != 1:
                violations += 1
            if (-u) % r not in g6_set:
                violations += 1
            for v in g6:
                if (u * v) % r not in g6_set:
                    violations += 1

        # Invertibility of u - 1 mod r for all 5 non-identity units + explicit algebraic witnesses
        for u in g6:
            if u != 1:
                diff = (u - 1) % r
                if diff == 0 or math.gcd(diff, r) != 1:
                    violations += 1
                inv = pow(diff, -1, r)
                if (diff * inv) % r != 1:
                    violations += 1
        # Check explicit Lean witnesses mod r
        assert ((-1 - 1) % r) == ((-2) % r)
        assert (((lam - 1) * (lam + 2)) % r) == ((-3) % r)
        assert (((-lam - 1) * lam) % r) == 1
        assert (((lam2 - 1) * (lam2 + 2)) % r) == ((-3) % r)
        assert (((-lam2 - 1) * lam2) % r) == 1

        # 4. Sampled nonzero scalar orbits (200 per curve)
        samples = deterministic_scalars(r, 200, seed=906500 + idx)
        for x in samples:
            orb = {(u * x) % r for u in g6}
            if len(orb) != 6:
                violations += 1
            # Fixed-point freeness check
            for u in g6:
                if u != 1 and (u * x) % r == x:
                    violations += 1
            total_scalar_orbits += 1

        # 5. Sampled nonzero elliptic-curve point orbits (50 per curve)
        pt_scalars = deterministic_scalars(r, 50, seed=906550 + idx)
        for s_val in pt_scalars:
            P = ec_mul_unreduced(s_val, G, p)
            assert P is not None and ec_on_curve(P, b, p)
            phiP = ((beta * P[0]) % p, P[1])
            phi2P = ((beta * phiP[0]) % p, P[1])
            pt_orb = {P, ec_neg(P, p), phiP, ec_neg(phiP, p), phi2P, ec_neg(phi2P, p)}
            # Cross-check against scalar multiples [u * s_val mod r]G
            scalar_pt_orb = {ec_mul_unreduced((u * s_val) % r, G, p) for u in g6}
            if len(pt_orb) != 6 or pt_orb != scalar_pt_orb:
                violations += 1
            total_point_orbits += 1

        # 6. Exhaustive full-group orbit partition census for k <= 18
        ex_orbits = 0
        if k <= 18:
            visited = bytearray(r)
            for x in range(1, r):
                if not visited[x]:
                    orb = [(u * x) % r for u in g6]
                    if len(set(orb)) != 6:
                        violations += 1
                    for y in orb:
                        if visited[y]:
                            violations += 1
                        visited[y] = 1
                    ex_orbits += 1
            assert ex_orbits == (r - 1) // 6
            assert sum(visited[1:]) == r - 1
            total_exhaustive_orbits += ex_orbits
            total_exhaustive_scalars += r - 1
            exhaustive_curves += 1

        tag = f"c{idx:02d}"
        results[f"{tag}_k"] = k
        results[f"{tag}_p"] = p
        results[f"{tag}_b"] = b
        results[f"{tag}_r"] = r
        results[f"{tag}_lam"] = lam
        results[f"{tag}_g6_size"] = len(g6_set)
        results[f"{tag}_ex_orbits"] = ex_orbits

    results["curves_tested"] = len(instances)
    results["k_min"] = min(x[0] for x in instances)
    results["k_max"] = max(x[0] for x in instances)
    results["legendre_certified_curves"] = legendre_certified_curves
    results["exhaustive_curves"] = exhaustive_curves
    results["total_scalar_orbits_checked"] = total_scalar_orbits
    results["total_point_orbits_checked"] = total_point_orbits
    results["total_exhaustive_orbits"] = total_exhaustive_orbits
    results["total_exhaustive_scalars"] = total_exhaustive_scalars
    results["all_g6_size_6"] = True
    results["all_orbits_size_6"] = True
    results["violations"] = violations
    assert violations == 0

    elapsed = time.perf_counter() - t0
    print(f"[verify_t9065.py] {len(instances)} curves (k={results['k_min']}..{results['k_max']}), "
          f"{total_scalar_orbits} scalar orbits, {total_point_orbits} point orbits, "
          f"{total_exhaustive_orbits} exhaustive orbits ({total_exhaustive_scalars} scalars), "
          f"violations={violations}, elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
