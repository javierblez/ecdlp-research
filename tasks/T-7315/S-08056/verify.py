#!/usr/bin/env python3
"""T-7315 (J0-ASD-UnitRoot.3) verifier: p-adic Frobenius unit-root uniqueness
mod p^m and curve-only invariance across sextic twists of j = 0 curves.

Pure Python stdlib, deterministic, well under 60s. For 15 primes p = 1 (mod 3)
in [7, 151] and all 6 sextic-twist classes b = g^k (k = 0..5) of E_b : y^2 = x^3 + b
(90 curves total) it checks:

  (1) Hensel-Newton lifting of alpha_1 = c_p (mod p) through
      alpha_{k+1} = alpha_k - (alpha_k^2 - t*alpha_k + p)/(2*alpha_k - t)
      to precision mod p^4, where c_p = binom((p-1)/2, (p-1)/3) b^((p-1)/3) is the
      Level-1 ASD coefficient of omega = dx/(2y) = sum_k binom(3k,k) b^k z^(6k) dz:
        (1a) Level-1 congruence c_p == t (mod p) and gcd(p, c_p) = 1,
        (1b) the lifted root alpha_4 satisfies alpha_4^2 - t*alpha_4 + p == 0 (mod p^4),
        (1c) alpha_4 agrees identically mod p^2 with the Dwork-Honda ASD ratio
             c_{p^2} * c_p^{-1} (mod p^2) (Level-2 extraction),
        (1d) alpha_4 == t (mod p).
  (2) higher-index ASD congruences c_{np} - t*c_n + p*c_{n/p} == 0 (mod p^(v_p(n)+1))
      for n in {1, 7, 13, 19, 25, p}, where c_m = binom(3k, k) b^k when m = 6k+1
      and c_m = 0 otherwise (m = 0 maps to c_{n/p} = 0).
  (3) sextic-twist invariance across the six unit roots alpha_k (mod p^4):
        (3a) sum_{k=0..5} alpha_k == 0 (mod p^4),
        (3b) prod_{k=0..5} (alpha_k + p/alpha_k) == prod_{k=0..5} t_k (mod p^4),
             the exact sextic-twist trace product (each factor alpha_k + p/alpha_k
             equals the trace t_k of twist k at full p-adic precision),
        (3c) the six traces t_k satisfy 4p = t_k^2 + 3u_k^2 exactly (CM check).
  (4) H3 uniqueness demonstration: a second, independently constructed unit root
      beta_k for the same twist (direct p-adic root search lifting residues of the
      quadratic congruence, built without reference to c_p, c_{p^2} or any point)
      agrees with alpha_k modulo p^4 - the mod-p^m uniqueness statement of
      ECDLP.R349J0.H3. The roots depend only on (p, b): no discrete-log scalar
      enters any formula (zero scalar-log leakage; point-independent).

Prints a compact JSON verdict on the final stdout line.
"""

import json
import math
import time

PRIMES = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139]
N_SET = [1, 7, 13, 19, 25]  # higher-index ASD checks also include n = p


def is_prime(n):
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def legendre(r, p):
    """Returns 0, 1 (quadratic residue) or -1 (non-residue) for r mod prime p."""
    r %= p
    if r == 0:
        return 0
    s = pow(r, (p - 1) // 2, p)
    return 1 if s == 1 else -1


def point_count(p, b):
    """|E_b(F_p)| by exhaustive affine point scan plus the point at infinity."""
    n_affine = 0
    for x in range(p):
        r = (x * x * x + b) % p
        lr = legendre(r, p)
        if lr == 1:
            n_affine += 2
        elif lr == 0:
            n_affine += 1
    return n_affine + 1


def primitive_root(p):
    """Smallest primitive root of F_p^*."""
    n = p - 1
    factors = set()
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            factors.add(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        factors.add(m)
    for g in range(2, p):
        if all(pow(g, n // q, p) != 1 for q in factors):
            return g
    raise ValueError("no primitive root found")


def asd_coeff(n, b, mod):
    """c_n(b) mod `mod`: coefficient with omega = sum_n c_n z^(n-1) dz;
    c_{6k+1} = binom(3k, k) b^k, all other coefficients vanish (n >= 1)."""
    if n < 1 or (n - 1) % 6 != 0:
        return 0
    k = (n - 1) // 6
    return (math.comb(3 * k, k) % mod) * pow(b, k, mod) % mod


def newton_lift(p, t, alpha1, precision=8):
    """Hensel-Newton lift of the root of f(x) = x^2 - t*x + p starting from the
    residue alpha1 (mod p), doubling precision each step; returns (root mod p^precision,
    steps). Requires f(alpha1) == 0 (mod p) and f'(alpha1) = 2*alpha1 - t invertible."""
    alpha = alpha1 % p
    q = p
    for _ in range(precision.bit_length() if precision > 8 else 4):
        qq = q * q
        f = (alpha * alpha - t * alpha + p) % qq
        df = (2 * alpha - t) % qq
        alpha = (alpha - f * pow(df, -1, qq)) % qq
        q = qq
        if q >= p ** precision:
            break
    return alpha % (p ** precision)


def independent_root(p, t, precision=4):
    """Second, independent construction of the unit root mod p^precision: direct
    digit-by-digit Hensel search over residue classes, touching neither c_p,
    c_{p^2}, nor any elliptic-curve point. Used to demonstrate the H3 uniqueness
    statement numerically."""
    M = p ** precision
    # mod p the congruence x^2 - t*x + p == x*(x - t) has residues 0 and t; the
    # unit root is the one congruent to t (the residue-0 lift is the conjugate
    # root p/alpha with positive p-adic valuation, not a p-adic unit).
    cand = [t % p]
    roots = []
    for a in cand:
        x = a
        step = 1
        # lift precision digit by digit: x -> x + step (only p-1 alternatives per digit)
        for _ in range(precision - 1):
            step *= p
            for e in range(p):
                y = (x + e * step) % (step * p)
                if (y * y - t * y + p) % (step * p) == 0:
                    x = y
                    break
            else:
                raise ValueError("lift failed")
        roots.append(x % M)
    return roots


def main():
    t0 = time.time()
    stats = {
        "curves": 0,
        "level1_cp_eq_t": 0,
        "cp_coprime": 0,
        "hensel_mod_p4": 0,
        "ratio_mod_p2_agree": 0,
        "alpha_eq_t_mod_p": 0,
        "asd_higher_ok": 0,
        "twist_sum_zero": 0,
        "twist_product_match": 0,
        "cm_trace_ok": 0,
        "uniqueness_independent": 0,
    }
    for p in PRIMES:
        assert p % 6 == 1 and is_prime(p)
        p2 = p * p
        p4 = p2 * p2
        g = primitive_root(p)
        tlist = []
        alphas = []
        for k in range(6):
            b = pow(g, k, p)
            N = point_count(p, b)
            t = p + 1 - N
            tlist.append(t)
            stats["curves"] += 1

            # CM sanity: 4p = t^2 + 3u^2 exactly
            disc = 4 * p - t * t
            ok_cm = disc % 3 == 0 and disc >= 0
            if ok_cm:
                u2 = disc // 3
                u = math.isqrt(u2)
                ok_cm = u * u == u2
            if ok_cm:
                stats["cm_trace_ok"] += 1

            # Level-1 ASD coefficient c_p (p = 6m+1) and its congruences
            cp_mod_p2 = asd_coeff(p, b, p2)
            cp_mod_p = cp_mod_p2 % p
            if cp_mod_p == t % p:
                stats["level1_cp_eq_t"] += 1
            if math.gcd(cp_mod_p2, p) == 1:
                stats["cp_coprime"] += 1

            # (1) Hensel-Newton lift of alpha_1 = c_p (mod p) to mod p^4
            alpha4 = newton_lift(p, t, cp_mod_p, precision=4)
            if (alpha4 * alpha4 - t * alpha4 + p) % p4 == 0:
                stats["hensel_mod_p4"] += 1
            if alpha4 % p == t % p:
                stats["alpha_eq_t_mod_p"] += 1

            # (1c) Dwork-Honda ratio c_{p^2} * c_p^{-1} (mod p^2) must agree
            cp2_mod_p2 = asd_coeff(p * p, b, p2)
            ratio = cp2_mod_p2 * pow(cp_mod_p2, -1, p2) % p2
            if ratio == alpha4 % p2:
                stats["ratio_mod_p2_agree"] += 1

            # (2) higher-index ASD congruences for n in {1,7,13,19,25,p}
            ok_asd = True
            for n in N_SET + [p]:
                v = 1 if n == p else 0
                mod = p ** (v + 1)
                lhs = (asd_coeff(n * p, b, mod)
                       - t * asd_coeff(n, b, mod)
                       + p * (asd_coeff(n // p, b, mod) if n % p == 0 else 0)) % mod
                if lhs != 0:
                    ok_asd = False
            if ok_asd:
                stats["asd_higher_ok"] += 1

            alphas.append(alpha4)

        # (3) sextic-twist invariants over the six twists of this prime
        # (each family check is credited once per curve, hence x6 below)
        sum_zero = sum(alphas) % p4 == 0
        prod_unit = 1 % p4
        for a in alphas:
            prod_unit = prod_unit * (a + p * pow(a, -1, p4)) % p4
        prod_trace = 1 % p4
        for t in tlist:
            prod_trace = prod_trace * t % p4
        prod_match = prod_unit == prod_trace
        stats["twist_sum_zero"] += 6 * sum_zero
        stats["twist_product_match"] += 6 * prod_match

        # (4) H3 uniqueness: independently constructed roots agree mod p^4
        for k in range(6):
            b = pow(g, k, p)
            for r in independent_root(p, tlist[k], precision=4):
                if r == alphas[k]:
                    stats["uniqueness_independent"] += 1
                else:
                    print("UNIQUESS MISMATCH p=%d k=%d %d vs %d" % (p, k, r, alphas[k]))

    expected = {
        "curves": 90, "level1_cp_eq_t": 90, "cp_coprime": 90,
        "hensel_mod_p4": 90, "ratio_mod_p2_agree": 90, "alpha_eq_t_mod_p": 90,
        "asd_higher_ok": 90, "twist_sum_zero": 90, "twist_product_match": 90,
        "cm_trace_ok": 90, "uniqueness_independent": 90,
    }
    ok = all(stats[key] == val for key, val in expected.items())
    result = {
        "ok": ok,
        "curves": stats["curves"],
        "primes": len(PRIMES),
        "level1_cp_eq_t_mod_p": stats["level1_cp_eq_t"],
        "cp_coprime_p": stats["cp_coprime"],
        "hensel_f_zero_mod_p4": stats["hensel_mod_p4"],
        "dwork_honda_ratio_agree_mod_p2": stats["ratio_mod_p2_agree"],
        "alpha_eq_t_mod_p": stats["alpha_eq_t_mod_p"],
        "asd_higher_congruences": stats["asd_higher_ok"],
        "sextic_sum_zero_mod_p4": stats["twist_sum_zero"],
        "sextic_trace_product_match_mod_p4": stats["twist_product_match"],
        "cm_4p_eq_t2_3u2": stats["cm_trace_ok"],
        "h3_uniqueness_independent_roots_mod_p4": stats["uniqueness_independent"],
        "seconds": round(time.time() - t0, 3),
    }
    print("T-7315 verifier: %d primes x 6 sextic twists" % len(PRIMES))
    print(json.dumps(result))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
