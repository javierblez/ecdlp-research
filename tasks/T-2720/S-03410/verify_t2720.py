#!/usr/bin/env python3
"""
T-2720: Auxiliary-curve smoothness density for Maurer CDH-to-ECDLP:
Compare empirical B-smooth order frequency of #E_aux(F_r) at u = log(r)/log(B) in {2.0, 2.5, 3.0}
against Dickman's rho(u) across 40 primes r (20 at 24-bit, 20 at 28-bit) x 200 random curves = 8,000 curves.
100% pure-Python stdlib verifier (< 60s).
"""
import json, math, random, time

DICKMAN_RHO = {
    2.0: 0.3068528194400547,   # 1 - ln(2)
    2.5: 0.1303195618322514,
    3.0: 0.0486083882911316,
}

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    if n % 3 == 0: return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0: return False
        d += 6
    return True

def small_primes_up_to(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b'\x00' * ((limit - i * i) // i + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]

def largest_prime_factor(n, primes):
    rem = n
    lpf = 1
    for p in primes:
        if p * p > rem:
            break
        if rem % p == 0:
            lpf = p
            while rem % p == 0:
                rem //= p
    if rem > 1:
        lpf = max(lpf, rem)
    return lpf

def ec_add(P, Q, A, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, A, p):
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add(R, Q, A, p)
        Q = ec_add(Q, Q, A, p)
        k >>= 1
    return R

def exact_curve_order(A, B, p, rng):
    """Exact #E(F_p) via Mestre/Shanks BSGS on Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)]
    for p = 3 mod 4 (fast deterministic sqrt via pow(rhs, (p+1)//4, p))."""
    w = int(2 * math.isqrt(p)) + 1
    lo = p + 1 - w
    hi = p + 1 + w
    # Try up to 4 random points to uniquely pin down #E(F_p) (handles non-cyclic/small-order points)
    # Using x-coordinate / point BSGS on E or quadratic twist if needed.
    # For p = 3 mod 4, if rhs is NR then -rhs is QR -> point on twist with order 2(p+1) - #E!
    m = int(math.isqrt(2 * w)) + 2
    for _ in range(8):
        x = rng.randrange(1, p)
        rhs = (x * x * x + A * x + B) % p
        if rhs == 0: continue
        y = pow(rhs, (p + 1) // 4, p)
        on_twist = False
        if (y * y) % p != rhs:
            # Point on quadratic twist E' : -y^2 = x^3 + Ax + B <=> y'^2 = x^3 + A*x - B (with x'=-x)
            rhs_t = (p - rhs) % p
            y = pow(rhs_t, (p + 1) // 4, p)
            if (y * y) % p != rhs_t:
                continue
            on_twist = True
            P = ((p - x) % p, y)
            A_use = A
        else:
            P = (x, y)
            A_use = A
        # BSGS on [lo, hi]
        baby = {}
        cur = None
        for j in range(m):
            if cur not in baby:
                baby[cur] = j
            cur = ec_add(cur, P, A_use, p)
        mP = cur
        G = ec_mul(lo, P, A_use, p)
        cands = []
        steps = (2 * w) // m + 2
        for i in range(steps):
            j = baby.get(G)
            if j is not None:
                cand = lo + i * m - j
                if lo <= cand <= hi:
                    cands.append(cand)
                    if len(cands) > 1:
                        break
            G = ec_add(G, mP, A_use, p)
        if len(cands) == 1:
            order = cands[0]
            return (2 * (p + 1) - order) if on_twist else order
    return None

def wilson_ci_95(k, n):
    z = 1.959963984540054
    p = k / n
    den = 1.0 + z * z / n
    cen = (p + z * z / (2 * n)) / den
    hw = (z / den) * math.sqrt(p * (1.0 - p) / n + z * z / (4 * n * n))
    return (max(0.0, cen - hw), min(1.0, cen + hw))

def main():
    t0 = time.time()
    # 20 primes at 24-bit and 20 primes at 28-bit (all p = 3 mod 4 for fast exact sqrt)
    primes_24 = []
    p = (1 << 23) + 3
    while len(primes_24) < 20:
        if p % 4 == 3 and is_prime(p):
            primes_24.append(p)
        p += 4
    primes_28 = []
    p = (1 << 27) + 3
    while len(primes_28) < 20:
        if p % 4 == 3 and is_prime(p):
            primes_28.append(p)
        p += 4
    all_primes = primes_24 + primes_28
    assert len(all_primes) == 40

    # Sieve up to sqrt(2^28 + 2^15) ~ 16400 for exact largest prime factor
    small_p = small_primes_up_to(17000)

    rng = random.Random(27202026)
    us = [2.0, 2.5, 3.0]
    counts = {u: 0 for u in us}
    counts_24 = {u: 0 for u in us}
    counts_28 = {u: 0 for u in us}
    total_curves = 0
    total_24 = 0
    total_28 = 0

    for r in all_primes:
        Bs = {u: int(math.floor(r ** (1.0 / u))) for u in us}
        n_for_r = 0
        while n_for_r < 200:
            A = rng.randrange(1, r)
            B = rng.randrange(1, r)
            if (4 * A * A * A + 27 * B * B) % r == 0:
                continue
            M = exact_curve_order(A, B, r, rng)
            if M is None:
                continue
            lpf = largest_prime_factor(M, small_p)
            for u in us:
                if lpf <= Bs[u]:
                    counts[u] += 1
                    if r < (1 << 25):
                        counts_24[u] += 1
                    else:
                        counts_28[u] += 1
            n_for_r += 1
            total_curves += 1
            if r < (1 << 25):
                total_24 += 1
            else:
                total_28 += 1

    assert total_curves == 8000
    u_results = {}
    in_25pct_and_ci = 0
    any_refute = False
    for u in us:
        emp = counts[u] / total_curves
        rho = DICKMAN_RHO[u]
        rel_ratio = emp / rho
        ci_lo, ci_hi = wilson_ci_95(counts[u], total_curves)
        ci_covers = (ci_lo <= rho <= ci_hi)
        within_25 = (0.75 <= rel_ratio <= 1.25)
        if within_25 and ci_covers:
            in_25pct_and_ci += 1
        if (rel_ratio < 0.60 or rel_ratio > 1.40) and not ci_covers:
            any_refute = True
        u_results[str(u)] = {
            "smooth_count": counts[u],
            "empirical_prob": round(emp, 6),
            "empirical_24b": round(counts_24[u] / total_24, 6),
            "empirical_28b": round(counts_28[u] / total_28, 6),
            "dickman_rho": round(rho, 6),
            "ratio_emp_over_rho": round(rel_ratio, 4),
            "wilson_95_ci": [round(ci_lo, 6), round(ci_hi, 6)],
            "ci_covers_rho": ci_covers,
            "within_25pct": within_25,
        }

    if in_25pct_and_ci >= 2:
        verdict = "supports"
    elif any_refute:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "task": "T-2720",
        "no_sub_sqrt_claim": True,
        "verdict": verdict,
        "primes_tested": len(all_primes),
        "total_curves": total_curves,
        "in_25pct_and_ci_count": in_25pct_and_ci,
        "by_u": u_results,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    print("ECDLP_RESULT_JSON=" + json.dumps(out))

if __name__ == "__main__":
    main()
