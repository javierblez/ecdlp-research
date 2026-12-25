#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9093:
Rational 3-torsion density on E_a : y^2 = x^3 + a*x + 1 over F_65537
for a = 1..500 (p = 65537 = 2 mod 3).

For each of the 500 nonsingular curves:
  - computes exact #E_a(F_p) via Shanks-Mestre BSGS in the Hasse interval
    (collision search on a point P, exact point order d > interval width
    certifies the unique multiple in the Hasse interval), and independently
    cross-checks all 500 counts by direct Legendre summation;
  - computes g_a(x) = gcd(x^p - x mod psi_3, psi_3) with
    psi_3(x) = 3x^4 + 6a x^2 + 12x - a^2, extracts its F_p roots, and
    checks the exact equivalence between 3 | #E_a(F_p) and existence of
    a root x0 with Legendre(x0^3 + a*x0 + 1) = +1;
  - tallies the empirical fraction of curves with rational 3-torsion
    and tests the hypothesized [0.26, 0.42] band.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP complexity/security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9093
P = 65537
A_MIN = 1
A_MAX = 500
BAND_LOW = 0.26
BAND_HIGH = 0.42


def legendre_table(p):
    exp = (p - 1) // 2
    leg = [0] * p
    for x in range(1, p):
        leg[x] = 1 if pow(x, exp, p) == 1 else -1
    return leg


def sqrt_table(p):
    sq = [None] * p
    for y in range(p):
        v = y * y % p
        if sq[v] is None:
            sq[v] = y
    return sq


def ec_add(Pt, Qt, a, p):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, Pt, a, p):
    if k == 0 or Pt is None:
        return None
    if k < 0:
        Pt = (Pt[0], (-Pt[1]) % p)
        k = -k
    R = None
    Q = Pt
    m = k
    while m > 0:
        if m & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        m >>= 1
    return R


def factor_int(n):
    fac = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        fac.append(m)
    return fac


def shanks_mestre_order(a, p, leg, sq, rng):
    """Exact #E_a(F_p) via Shanks-Mestre BSGS in Hasse interval."""
    B = math.isqrt(4 * p)          # floor(2*sqrt(p)); width = 2B
    width = 2 * B
    m = math.isqrt(2 * B) + 1      # baby/giant step size
    I = (B + m - 1) // m
    tries = 0
    while tries < 200:
        tries += 1
        # deterministic-seeded random affine point on the curve
        while True:
            x = rng.randrange(p)
            rhs = (pow(x, 3, p) + a * x + 1) % p
            if rhs != 0 and leg[rhs] == 1:
                y = sq[rhs]
                if rng.randrange(2):
                    y = (p - y) % p
                Pt = (x, y)
                break
        baby = {}
        cur = None
        for j in range(m):
            if cur not in baby:
                baby[cur] = j
            cur = ec_add(cur, Pt, a, p)
        mP = ec_mul(m, Pt, a, p)
        base = ec_mul(p + 1, Pt, a, p)
        neg_mP = None if mP is None else (mP[0], (-mP[1]) % p)
        R = base
        for _ in range(I):
            R = ec_add(R, mP, a, p)
        candidates = []
        for i in range(-I, I + 1):
            if R in baby:
                j = baby[R]
                t = i * m + j
                if -B <= t <= B:
                    N = p + 1 - t
                    if ec_mul(N, Pt, a, p) is None:
                        candidates.append(N)
            R = ec_add(R, neg_mP, a, p)
        # Certify exact order by a point whose exact order exceeds width.
        for N in candidates:
            d = N
            for q in factor_int(N):
                while d % q == 0 and ec_mul(d // q, Pt, a, p) is None:
                    d //= q
            if d > width and N > 0:
                # Unique multiple of d in Hasse interval is #E = N.
                if abs(p + 1 - N) <= 2 * math.isqrt(4 * p) + 2:
                    return N, tries
    raise RuntimeError(f"Shanks-Mestre failed for a={a}")


# ---------- polynomial arithmetic mod p ----------
def poly_trim(f, p):
    f = [c % p for c in f]
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def poly_mod(f, g, p):
    f = poly_trim(f, p)
    g = poly_trim(g, p)
    inv = pow(g[-1], -1, p)
    while len(f) >= len(g) and not (len(f) == 1 and f[0] == 0):
        d = len(f) - len(g)
        coef = f[-1] * inv % p
        if coef:
            for i in range(len(g)):
                f[d + i] = (f[d + i] - coef * g[i]) % p
        f = poly_trim(f, p)
    return f


def poly_mul_mod(f, g, modp, p):
    h = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i + j] = (h[i + j] + a * b) % p
    return poly_mod(h, modp, p)


def poly_pow_mod(base, e, modp, p):
    res = [1]
    base = poly_mod(base, modp, p)
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, base, modp, p)
        base = poly_mul_mod(base, base, modp, p)
        e >>= 1
    return res


def poly_gcd(f, g, p):
    f = poly_trim(f, p)
    g = poly_trim(g, p)
    while not (len(g) == 1 and g[0] == 0):
        f, g = g, poly_mod(f, g, p)
    return f


def psi3_poly(a, p):
    # psi_3(x) = 3 x^4 + 6 a x^2 + 12 x - a^2
    return poly_trim([(-a * a) % p, 12, (6 * a) % p, 0, 3], p)


def roots_of_squarefree(g, p, sq):
    """Extract all F_p roots of a split squarefree polynomial g (deg <= 4)."""
    d = len(g) - 1
    if d <= 0:
        return []
    if d == 1:
        return [(-g[0] * pow(g[1], -1, p)) % p]
    if d == 2:
        c0, c1, c2 = g
        disc = (c1 * c1 - 4 * c2 * c0) % p
        if disc == 0:
            return [(-c1 * pow(2 * c2, -1, p)) % p]
        if pow(disc, (p - 1) // 2, p) != 1:
            return []
        sd = sq[disc] if sq[disc] is not None else pow(disc, (p + 1) // 4, p)
        inv2c = pow(2 * c2, -1, p)
        r1 = ((-c1 + sd) * inv2c) % p
        r2 = ((-c1 - sd) * inv2c) % p
        return sorted({r1, r2})
    # fallback for degree > 2: direct scan (not expected for p=65537 case)
    roots = []
    for x in range(p):
        v = 0
        for c in reversed(g):
            v = (v * x + c) % p
        if v == 0:
            roots.append(x)
    return roots


def main():
    t0 = time.perf_counter()
    violations = 0
    p = P
    p_prime = True
    for d in range(2, math.isqrt(p) + 1):
        if p % d == 0:
            p_prime = False
            break
    p_mod3 = p % 3
    leg = legendre_table(p)
    sq = sqrt_table(p)
    x2 = [x * x % p for x in range(p)]
    x3 = [x2[x] * x % p for x in range(p)]
    rng = random.Random(SEED)

    bad_singular = []
    equiv_ok = 0
    div3_count = 0
    tors_count = 0
    sm_direct_match = 0
    gcd_hist = {0: 0, 1: 0, 2: 0, 3: 0, 4: 0}
    sm_tries_total = 0
    rows = []
    per_curve = []

    for a in range(A_MIN, A_MAX + 1):
        disc = (4 * pow(a, 3, p) + 27) % p
        if disc == 0:
            bad_singular.append(a)
            violations += 1
            continue
        N_sm, tries = shanks_mestre_order(a, p, leg, sq, rng)
        sm_tries_total += tries
        # Independent direct Legendre count cross-check.
        ssum = 0
        for x in range(p):
            ssum += leg[(x3[x] + a * x + 1) % p]
        N_direct = p + 1 + ssum
        if N_direct == N_sm:
            sm_direct_match += 1
        else:
            violations += 1
        div3 = (N_direct % 3 == 0)
        if div3:
            div3_count += 1

        psi = psi3_poly(a, p)
        xp = poly_pow_mod([0, 1], p, psi, p)
        diff = list(xp)
        if len(diff) < 2:
            diff += [0] * (2 - len(diff))
        diff[1] = (diff[1] - 1) % p
        g = poly_gcd(psi, poly_trim(diff, p), p)
        deg_g = len(g) - 1
        if deg_g not in gcd_hist:
            gcd_hist[deg_g] = 0
        gcd_hist[deg_g] += 1
        roots = roots_of_squarefree(g, p, sq) if deg_g > 0 else []
        if len(roots) != deg_g:
            violations += 1
        # Verify roots satisfy psi and compute liftable roots.
        liftable = 0
        for xr in roots:
            val = 0
            for c in reversed(psi):
                val = (val * xr + c) % p
            if val != 0:
                violations += 1
            rhs = (pow(xr, 3, p) + a * xr + 1) % p
            if rhs != 0 and leg[rhs] == 1:
                liftable += 1
        has_tors = (liftable > 0)
        if has_tors:
            tors_count += 1
        equivalent = (div3 == has_tors)
        if equivalent:
            equiv_ok += 1
        else:
            violations += 1
        per_curve.append((a, N_direct, div3, deg_g, len(roots), liftable))
        if len(rows) < 12 or not equivalent:
            rows.append((a, N_direct, div3, deg_g, len(roots), liftable))

    tested = len(per_curve)
    equiv_rate = equiv_ok / tested if tested else 0.0
    tors_frac = tors_count / tested if tested else 0.0
    div3_frac = div3_count / tested if tested else 0.0
    in_band = (BAND_LOW <= tors_frac <= BAND_HIGH)
    hypothesis_ok = (
        violations == 0
        and tested == A_MAX - A_MIN + 1
        and equiv_ok == tested
        and in_band
    )
    computation_ok = (
        violations == 0 and tested == A_MAX - A_MIN + 1
        and sm_direct_match == tested
    )
    out = {
        "task": "T-9093",
        "seed": SEED,
        "p": p,
        "p_prime_ok": p_prime,
        "p_mod3": p_mod3,
        "a_min": A_MIN,
        "a_max": A_MAX,
        "curves_tested": tested,
        "singular_a_count": len(bad_singular),
        "sm_exact_orders_count": sm_direct_match,
        "sm_direct_crosscheck_ok": sm_direct_match == tested,
        "gcd_degree_0_count": gcd_hist.get(0, 0),
        "gcd_degree_1_count": gcd_hist.get(1, 0),
        "gcd_degree_2_count": gcd_hist.get(2, 0),
        "gcd_degree_3_count": gcd_hist.get(3, 0),
        "gcd_degree_4_count": gcd_hist.get(4, 0),
        "equivalence_pass": equiv_ok,
        "equivalence_rate": round(equiv_rate, 6),
        "equivalence_500_of_500_ok": equiv_ok == tested,
        "div3_count": div3_count,
        "div3_fraction": round(div3_frac, 6),
        "rational_3torsion_count": tors_count,
        "rational_3torsion_fraction": round(tors_frac, 6),
        "band_low": BAND_LOW,
        "band_high": BAND_HIGH,
        "fraction_in_band_ok": in_band,
        "sm_total_tries": sm_tries_total,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "computation_ok": computation_ok,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "ok": hypothesis_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        "| a | #E_a | 3|#E | deg gcd | roots | liftable roots |",
        file=sys.stderr)
    print("|---:|---:|---|---:|---:|---:|", file=sys.stderr)
    for row in rows[:15]:
        print(f"| {row[0]} | {row[1]} | {row[2]} | {row[3]} | "
              f"{row[4]} | {row[5]} |", file=sys.stderr)
    print(
        f"| gcd degree history | 0:{gcd_hist.get(0,0)} "
        f"1:{gcd_hist.get(1,0)} 2:{gcd_hist.get(2,0)} "
        f"3:{gcd_hist.get(3,0)} 4:{gcd_hist.get(4,0)} |",
        file=sys.stderr)
    print(
        f"Completed T-9093 in {elapsed:.3f}s; tested={tested}, "
        f"equiv={equiv_ok}/{tested}, div3={div3_count}/{tested}="
        f"{div3_frac:.6f}, rational3={tors_count}/{tested}="
        f"{tors_frac:.6f} (band=[{BAND_LOW},{BAND_HIGH}] ok={in_band}), "
        f"SM/direct={sm_direct_match}/{tested}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
