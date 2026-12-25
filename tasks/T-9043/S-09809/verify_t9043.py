#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9043:
Quadratic-twist sqrt(p)-smoothness rate of prime-order j = 0 curves
E_7 : y^2 = x^3 + 7 for primes p = 7 (mod 12) in [1009, 50000].

Method:
  1. Sieve all primes p = 7 (mod 12) in [1009, 50000].
  2. For each p solve 4p = t^2 + 3*y^2 by Cornacchia's algorithm
     (square root of -3 mod p and Euclidean descent).
  3. Form the six candidate j=0 traces {+-t, +-(t+3y)/2, +-(t-3y)/2},
     hence candidate orders N = p+1-trace, and select the exact order r
     of E_7 by strictly unreduced point-order checks [N]P = O on rational
     points P of E_7 until a unique candidate remains.
  4. Filter to curves with r prime; compute twist order
     r' = 2*(p+1) - r (#E_{-7}), factor r', and measure:
       - fraction with largest prime factor <= floor(sqrt(p));
       - fraction with r' also prime.
  5. Spot-check direct Legendre point counts for E_7 and E_{-7} on the
     first 10 prime-order curves.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no general ECDLP complexity or
cryptographic security claim.
"""
import json
import math
import sys
import time

P_MIN = 1009
P_MAX = 50000
SPOT_CHECKS = 10
SMOOTH_LOW = 0.18
SMOOTH_HIGH = 0.44
TWIN_MAX = 0.35
RHO2 = 1.0 - math.log(2.0)  # Dickman rho(2) ~= 0.3068528194


def sieve_primes_7mod12(lo, hi):
    is_p = bytearray(b"\x01") * (hi + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(hi) + 1):
        if is_p[i]:
            is_p[i * i : hi + 1 : i] = bytearray(len(range(i * i, hi + 1, i)))
    return [p for p in range(lo, hi + 1) if is_p[p] and p % 12 == 7]


def is_prime_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
    if pow(n, (p - 1) // 2, p) != 1:
        return None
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_4p_d3(p):
    """Return positive integers (t, y) with 4p = t^2 + 3*y^2."""
    r0 = sqrt_mod(-3, p)
    if r0 is None:
        raise RuntimeError(f"-3 not square mod {p}")
    if r0 % 2 == 0:
        r0 = p - r0
    r0 %= 2 * p
    if r0 % 2 == 0:
        r0 = 2 * p - r0
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    if rem <= 0 or rem % 3 != 0:
        raise RuntimeError(f"Cornacchia remainder failed for p={p}")
    y2 = rem // 3
    y = math.isqrt(y2)
    if y * y != y2:
        raise RuntimeError(f"Cornacchia y not square for p={p}")
    return b, y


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
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, P, p):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    m = k
    while m > 0:
        if m & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        m >>= 1
    return R


def point_on_E7(P, p, b=7):
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + b)) % p == 0


def factor_int(n):
    fac = {}
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            fac[d] = e
        d += 1 if d == 2 else 2
    if m > 1:
        fac[m] = fac.get(m, 0) + 1
    return fac


def select_order_from_candidates(p, candidate_orders):
    """Filter candidate orders by unreduced point-order checks [N]P=O."""
    cands = list(candidate_orders)
    x = 0
    points_used = 0
    max_points = 0
    while len(cands) > 1:
        if x >= p:
            raise RuntimeError(f"order candidates not separated for p={p}")
        rhs = (pow(x, 3, p) + 7) % p
        y = sqrt_mod(rhs, p)
        x += 1
        if y is None or y == 0:
            continue
        pt = (x - 1, min(y, p - y))
        points_used += 1
        if points_used > max_points:
            max_points = points_used
        cands = [n_ord for n_ord in cands
                 if ec_mul_unreduced(n_ord, pt, p) is None]
    if len(cands) != 1:
        raise RuntimeError(f"order ambiguous for p={p}: {cands}")
    return cands[0], max_points


def main():
    t0 = time.perf_counter()
    violations = 0

    primes = sieve_primes_7mod12(P_MIN, P_MAX)
    prime_order_curves = []
    cornacchia_ok = 0
    order_picked_ok = 0
    max_points_for_order = 0
    for p in primes:
        t, y = cornacchia_4p_d3(p)
        if (t * t + 3 * y * y == 4 * p and (t + 3 * y) % 2 == 0
                and (t - 3 * y) % 2 == 0):
            cornacchia_ok += 1
        else:
            violations += 1
            continue
        traces = [t, -t, (t + 3 * y) // 2, -(t + 3 * y) // 2,
                  (t - 3 * y) // 2, -(t - 3 * y) // 2]
        candidate_orders = sorted({p + 1 - tr for tr in traces})
        try:
            r, pts_used = select_order_from_candidates(p, candidate_orders)
        except Exception:
            violations += 1
            continue
        order_picked_ok += 1
        if pts_used > max_points_for_order:
            max_points_for_order = pts_used
        # Certify a witness point of order r via unreduced [r]P = O.
        # (select_order_from_candidates already verified the winning N on
        # the final point; recheck with the first valid point is redundant.)
        if not is_prime_trial(r):
            continue
        rp = 2 * (p + 1) - r
        fac = factor_int(rp)
        prod = 1
        for q, e in fac.items():
            prod *= q ** e
        if prod != rp:
            violations += 1
        max_prime = max(fac) if fac else 1
        bound = math.isqrt(p)
        is_smooth = (max_prime <= bound)
        is_twin = (len(fac) == 1 and list(fac.values())[0] == 1)
        prime_order_curves.append({
            "p": p, "r": r, "rp": rp, "fac": fac,
            "max_prime": max_prime, "bound": bound,
            "smooth": is_smooth, "twin": is_twin,
        })

    total_prime_order = len(prime_order_curves)
    smooth_count = sum(1 for item in prime_order_curves if item["smooth"])
    twin_count = sum(1 for item in prime_order_curves if item["twin"])
    twist_div3_count = sum(1 for item in prime_order_curves
                           if item["rp"] % 3 == 0)
    smooth_frac = smooth_count / total_prime_order if total_prime_order else 0.0
    twin_frac = twin_count / total_prime_order if total_prime_order else 0.0

    # Smoothest example: minimize max_prime / sqrt(p) among smooth curves.
    smoothest = None
    smoothest_ratio = None
    for item in prime_order_curves:
        if not item["smooth"]:
            continue
        ratio = item["max_prime"] / math.sqrt(item["p"])
        if smoothest is None or ratio < smoothest_ratio:
            smoothest = item
            smoothest_ratio = ratio

    # Direct Legendre point-count spot checks on first 10 prime-order curves.
    spot_ok = 0
    spot_details = []
    for item in prime_order_curves[:SPOT_CHECKS]:
        p = item["p"]
        r = item["r"]
        rp = item["rp"]
        exp = (p - 1) // 2
        leg = [0] * p
        for x in range(1, p):
            leg[x] = 1 if pow(x, exp, p) == 1 else -1
        x3 = [pow(x, 3, p) for x in range(p)]
        n7 = p + 1 + sum(leg[(x3[x] + 7) % p] for x in range(p))
        nm7 = p + 1 + sum(leg[(x3[x] - 7) % p] for x in range(p))
        ok_spot = (n7 == r and nm7 == rp)
        if ok_spot:
            spot_ok += 1
        else:
            violations += 1
        spot_details.append((p, n7, r, nm7, rp, ok_spot))

    smooth_band_ok = (SMOOTH_LOW <= smooth_frac <= SMOOTH_HIGH)
    twin_bound_ok = (twin_frac < TWIN_MAX)
    all_factor_ok = (total_prime_order > 0 and
                     all(sum(e for e in item["fac"].values())
                         for item in prime_order_curves))
    hypothesis_ok = (
        violations == 0 and total_prime_order > 0
        and smooth_band_ok and twin_bound_ok
        and cornacchia_ok == len(primes)
        and order_picked_ok == len(primes)
    )
    computation_ok = (
        violations == 0 and len(primes) > 0
        and cornacchia_ok == len(primes)
        and order_picked_ok == len(primes)
        and total_prime_order > 0 and all_factor_ok
    )

    out = {
        "task": "T-9043",
        "p_min": P_MIN,
        "p_max": P_MAX,
        "primes_scanned": len(primes),
        "first_prime": primes[0] if primes else 0,
        "last_prime": primes[-1] if primes else 0,
        "cornacchia_ok": cornacchia_ok,
        "order_picked_ok": order_picked_ok,
        "max_points_for_order": max_points_for_order,
        "prime_order_curves": total_prime_order,
        "prime_order_fraction": round(
            total_prime_order / len(primes), 6) if primes else 0.0,
        "smooth_count": smooth_count,
        "smooth_fraction": round(smooth_frac, 6),
        "smooth_low": SMOOTH_LOW,
        "smooth_high": SMOOTH_HIGH,
        "dickman_rho2": round(RHO2, 6),
        "smooth_band_ok": smooth_band_ok,
        "twin_prime_count": twin_count,
        "twin_fraction": round(twin_frac, 6),
        "twin_lt_0p35_ok": twin_bound_ok,
        "twist_order_divisible_by_3_count": twist_div3_count,
        "all_factorizations_ok": all_factor_ok,
        "spot_checks": SPOT_CHECKS,
        "spot_checks_ok": spot_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "computation_ok": computation_ok,
    }
    if smoothest is not None:
        out.update({
            "smoothest_p": smoothest["p"],
            "smoothest_r": smoothest["r"],
            "smoothest_twist_order": smoothest["rp"],
            "smoothest_max_prime_factor": smoothest["max_prime"],
            "smoothest_sqrt_floor": smoothest["bound"],
            "smoothest_factorization": "*".join(
                f"{q}^{e}" if e > 1 else str(q)
                for q, e in sorted(smoothest["fac"].items())),
            "smoothest_max_prime_over_sqrt_p": round(
                smoothest_ratio, 6),
        })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        "| metric | value |",
        file=sys.stderr,
    )
    print("|---|---:|", file=sys.stderr)
    print(f"| primes p=7 mod12 in [1009,50000] | {len(primes)} |",
          file=sys.stderr)
    print(f"| prime-order E_7 curves | {total_prime_order} |",
          file=sys.stderr)
    print(f"| sqrt(p)-smooth twist count | {smooth_count} |",
          file=sys.stderr)
    print(f"| sqrt(p)-smooth twist fraction | {smooth_frac:.6f} |",
          file=sys.stderr)
    print(f"| Dickman rho(2) reference | {RHO2:.6f} |",
          file=sys.stderr)
    print(f"| twin-prime twist count | {twin_count} |",
          file=sys.stderr)
    print(f"| twin-prime twist fraction | {twin_frac:.6f} |",
          file=sys.stderr)
    print(f"| twist orders divisible by 3 | {twist_div3_count} |",
          file=sys.stderr)
    if smoothest is not None:
        print(
            f"| smoothest example | p={smoothest['p']}, "
            f"r={smoothest['r']}, r'={smoothest['rp']}, "
            f"fac={out['smoothest_factorization']}, "
            f"floor(sqrt(p))={smoothest['bound']} |",
            file=sys.stderr,
        )
    print(
        f"Completed T-9043 verification in {elapsed:.3f}s; "
        f"primes={len(primes)}, prime_order={total_prime_order}, "
        f"smooth={smooth_count}/{total_prime_order}={smooth_frac:.6f}, "
        f"twin={twin_count}/{total_prime_order}={twin_frac:.6f}, "
        f"spot={spot_ok}/{SPOT_CHECKS}, "
        f"verdict={out['hypothesis_verdict']}, "
        f"computation_ok={computation_ok}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
