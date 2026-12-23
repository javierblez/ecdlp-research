#!/usr/bin/env python3
"""
T-7576 verifier: Rational-map factor bases on E/F_p vs Poisson m=3 smoothness.

Self-contained pure Python stdlib experiment on four deterministic prime-order
short Weierstrass curves E: y^2 = x^3 + a*x + b of bit-lengths 13, 14, 15, 16.

For each curve with prime order r:
  - choose F = the smallest even integer >= ceil(r^(1/3));
  - construct three +/-closed factor bases of exact size F:
      lin  : F/2 smallest x-coordinates (both +/- points),
      quad : F/2 smallest (x^2 + 1) mod p scores (both +/- points),
      rand : F/2 deterministic SHA-256-selected x-coordinates (both +/- points);
  - for 400 deterministic targets R = [k]G, count exact unordered triples
    {P1,P2,P3} from the factor base with P1 + P2 + P3 = R (equivalently
    R = +/-P1 +/-P2 +/-P3 because the factor base is +/-closed), using a
    meet-in-the-middle pair table of pair sums +/-P1 +/-P2;
  - compare the empirical target hit rate (fraction of targets with at least
    one decomposition) against the Poisson prediction lambda = F^3/(6r).

Outputs one deterministic ECDLP_RESULT_JSON line.
"""

import hashlib
import json
import sys
import time

# (bit_length, p, a, b, r, G), all curve parameters inline.
# Each curve has p prime, #E(F_p) = r prime, and G a generator of order r.
CURVES = [
    (13, 4099, 1, 34, 4049, (1, 6)),
    (14, 8209, 1, 38, 8111, (0, 6970)),
    (15, 16411, 1, 36, 16657, (0, 6)),
    (16, 32771, 1, 26, 32831, (0, 31102)),
]


def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin for 64-bit integers."""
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
    """Tonelli-Shanks modular square root for prime p and quadratic residue a."""
    a %= p
    if a == 0:
        return 0
    assert pow(a, (p - 1) // 2, p) == 1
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
    assert (r * r) % p == a
    return r


def ec_add(P, Q, p: int, a: int):
    """Affine addition on y^2 = x^3 + a*x + b over F_p."""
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
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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


def count_points(p: int, a: int, b: int) -> int:
    """Exact #E(F_p) by summing 1 + Legendre(x^3 + ax + b, p) over x, plus O."""
    total = 1
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            leg = 0
        elif pow(rhs, (p - 1) // 2, p) == 1:
            leg = 1
        else:
            leg = -1
        total += 1 + leg
    return total


def ceil_cuberoot(n: int) -> int:
    f = 1
    while f * f * f < n:
        f += 1
    return f


def curve_x_reps(p: int, a: int, b: int):
    """All affine x with a point (x,y), returning one representative (x,y)."""
    xs = []
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = sqrt_mod_prime(rhs, p)
            xs.append((x, y))
    return xs


def make_factor_base(xs, half: int, key_fn, p: int):
    """Select half x-reps and include both signs -> +/-closed set of size 2*half."""
    chosen = sorted(xs, key=key_fn)[:half]
    pts = []
    for x, y in chosen:
        pts.append((x, y))
        pts.append((x, (-y) % p))
    return pts


def count_unordered_triples(F_pts, R, p: int, a: int) -> int:
    """
    Count unordered triples 0 <= i <= j <= k < |F| with P_i + P_j + P_k = R.
    Uses prefix meet-in-the-middle pair tables of all pair sums P_i + P_j
    (equivalently +/-P_i +/-P_j since F_pts is +/-closed).
    """
    F = len(F_pts)
    pair_counts = {}
    prefix_tables = []
    for k in range(F):
        pk = F_pts[k]
        for i in range(k + 1):
            s = ec_add(F_pts[i], pk, p, a)
            pair_counts[s] = pair_counts.get(s, 0) + 1
        prefix_tables.append(pair_counts.copy())
    total = 0
    for k in range(F):
        need = ec_add(R, ec_neg(F_pts[k], p), p, a)
        total += prefix_tables[k].get(need, 0)
    return total


def main():
    t0 = time.perf_counter()
    per_curve = []
    all_hit_ratios_in_band = True
    all_quad_no_advantage = True
    total_targets = 0
    total_bases = 0

    for bits, p, a, b, r, G in CURVES:
        assert p.bit_length() == bits
        assert is_prime(p) and is_prime(r)
        assert r % 2 == 1
        assert (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p == 0
        # Exact prime order certification: exact point count and generator order.
        assert count_points(p, a, b) == r
        assert ec_mul(r, G, p, a) is None

        F = ceil_cuberoot(r)
        if F & 1:
            F += 1
        half = F // 2
        lam = F ** 3 / (6.0 * r)

        xs = curve_x_reps(p, a, b)
        assert len(xs) >= half
        bases = {
            "lin": make_factor_base(xs, half, lambda it: (it[0],), p),
            "quad": make_factor_base(
                xs, half, lambda it: ((it[0] * it[0] + 1) % p, it[0]), p
            ),
            "rand": make_factor_base(
                xs,
                half,
                lambda it: hashlib.sha256(
                    f"T-7576-rand-{bits}-{it[0]}".encode("ascii")
                ).digest(),
                p,
            ),
        }

        # 400 deterministic targets per curve.
        targets = []
        for i in range(400):
            h = hashlib.sha256(f"T-7576-{bits}-target-{i}".encode("ascii")).digest()
            k = 1 + (int.from_bytes(h, "big") % (r - 1))
            targets.append(ec_mul(k, G, p, a))
        assert all(R is not None for R in targets)

        base_rows = {}
        for name, fb in bases.items():
            assert len(fb) == F and len(set(fb)) == F
            ptset = set(fb)
            for P in fb:
                assert P in ptset and ec_neg(P, p) in ptset
            counts = [count_unordered_triples(fb, R, p, a) for R in targets]
            total_decomps = sum(counts)
            hit_targets = sum(1 for c in counts if c > 0)
            hit_rate = hit_targets / len(targets)
            decomp_rate = total_decomps / len(targets)
            ratio_hit = hit_rate / lam
            ratio_decomp = decomp_rate / lam
            in_band = 0.75 <= ratio_hit <= 1.25
            all_hit_ratios_in_band = all_hit_ratios_in_band and in_band
            base_rows[name] = {
                "F": F,
                "total_decompositions": total_decomps,
                "avg_decompositions_per_target": round(decomp_rate, 6),
                "max_decompositions_per_target": max(counts),
                "hit_targets": hit_targets,
                "hit_rate": round(hit_rate, 6),
                "poisson_lambda_F3_over_6r": round(lam, 6),
                "empirical_to_poisson_hit_ratio": round(ratio_hit, 4),
                "empirical_to_poisson_decomp_ratio": round(ratio_decomp, 4),
                "hit_ratio_within_1_plus_minus_0_25": in_band,
            }
            total_bases += 1

        quad_hit = base_rows["quad"]["hit_rate"]
        rand_hit = base_rows["rand"]["hit_rate"]
        quad_to_rand = quad_hit / rand_hit if rand_hit > 0 else 0.0
        no_quad_adv = quad_to_rand <= 1.10
        all_quad_no_advantage = all_quad_no_advantage and no_quad_adv
        per_curve.append(
            {
                "bits": bits,
                "p": p,
                "a": a,
                "b": b,
                "r": r,
                "G": [G[0], G[1]],
                "prime_order_verified_inline": True,
                "F": F,
                "F_note": "smallest even integer >= ceil(r^(1/3)); +/-closed factor base",
                "targets": 400,
                "bases": base_rows,
                "quad_to_rand_hit_rate_ratio": round(quad_to_rand, 4),
                "no_quadratic_advantage_over_random": no_quad_adv,
            }
        )
        total_targets += 400

    elapsed = time.perf_counter() - t0
    all_ok = (
        len(CURVES) == 4
        and total_targets == 1600
        and total_bases == 12
        and all_hit_ratios_in_band
        and all_quad_no_advantage
    )
    result = {
        "ok": all_ok,
        "curves_checked": len(CURVES),
        "targets_per_curve": 400,
        "targets_total": total_targets,
        "factor_bases_total": total_bases,
        "all_hit_ratios_within_1_plus_minus_0_25": all_hit_ratios_in_band,
        "all_quadratic_bases_no_advantage_over_random": all_quad_no_advantage,
        "outcome": "supports" if all_ok else "does_not_support",
        "no_general_ecdlp_attack_claim": True,
        "per_curve": per_curve,
    }
    print(
        f"T-7576 verifier: curves={len(CURVES)} targets={total_targets} "
        f"bases={total_bases} all_hit_ratios_in_band={all_hit_ratios_in_band} "
        f"quad_no_advantage={all_quad_no_advantage} elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
