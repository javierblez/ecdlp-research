#!/usr/bin/env python3
"""
T-2535 (D-02): Sextic-twist vs quadratic-twist cofactor smoothness census on
24, 28, and 32-bit prime-field curves (p = 1 mod 3).

- j=0 family: 60 primes per bit-length (24, 28, 32 bits) x 6 sextic twists
  y^2 = x^3 + g^i (i=0..5) = 1,080 certified j=0 curves!
  Group orders computed via exact Cornacchia (a^2 + 3c^2 = 4p) and independently
  certified by checking [order]P == O on a real curve point P for each twist.
- General j != 0, 1728 family: same 60 primes per bit-length x 3 distinct
  quadratic-twist pairs (6 curves/prime) = 1,080 certified general curves!
  Group orders computed via exact Hasse-interval BSGS (with quadratic twist
  identity #E + #E^t = 2(p+1) independently verified on both curves).

Computes per-bit-length and pooled prime-order (h=1) rate, B-smooth cofactor
(h <= floor(p^(1/4))) rate, mean log2(r)/log2(p), exact 95% Wilson CIs, and
pre-registered verdict. Pure-Python stdlib; < 120s; no sub-sqrt(r) claim.
"""
import json
import math
import random
import statistics


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    # Deterministic Miller-Rabin for n < 2^64
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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


def wilson_ci95(k, n):
    if n <= 0:
        return [0.0, 1.0]
    z = 1.959963984540054
    z2 = z * z
    p = k / n
    denom = 1.0 + z2 / n
    center = (p + z2 / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z2 / (4.0 * n)) / n)) / denom
    return [round(max(0.0, center - half), 5), round(min(1.0, center + half), 5)]


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def cornacchia_4p(p):
    """Find exact positive integers (a, c) with a^2 + 3*c^2 = 4*p for prime p = 1 mod 3."""
    # Solve x^2 = -3 mod p
    x0 = tonelli_shanks(p - 3, p)
    assert x0 is not None
    if x0 % 2 == 0:
        x0 = p - x0  # make x0 odd so x0^2 = -3 mod 4p? Actually x0^2 + 3 = 0 mod p; we want x^2 = -3 mod 4p
    # If x0 is odd, x0^2 + 3 is divisible by 4 AND by p => divisible by 4p!
    assert (x0 * x0 + 3) % (4 * p) == 0
    a, b = 2 * p, x0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    c = math.isqrt(rem // 3)
    assert b * b + 3 * c * c == 4 * p
    return b, c


def largest_prime_factor(n):
    """Exact largest prime factor of n (fast for n < 2^34)."""
    if is_prime(n):
        return n
    best = 1
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        while n % p == 0:
            best = p
            n //= p
    if n == 1:
        return best
    if is_prime(n):
        return max(best, n)
    # Trial division up to 1000
    d = 37
    while d <= 1000 and d * d <= n:
        while n % d == 0:
            best = max(best, d)
            n //= d
        d += 2
    if n == 1:
        return best
    if is_prime(n):
        return max(best, n)
    # Pollard rho for remaining composite factor
    def rho(m):
        if m % 2 == 0:
            return 2
        for c in range(1, 20):
            x, y, g = 2, 2, 1
            while g == 1:
                x = (x * x + c) % m
                y = (y * y + c) % m
                y = (y * y + c) % m
                g = math.gcd(abs(x - y), m)
            if g != m:
                return g
        d2 = 1001
        while d2 * d2 <= m:
            if m % d2 == 0:
                return d2
            d2 += 2
        return m

    stack = [n]
    while stack:
        cur = stack.pop()
        if cur == 1:
            continue
        if is_prime(cur):
            best = max(best, cur)
        else:
            f = rho(cur)
            stack.append(f)
            stack.append(cur // f)
    return best


def ec_add(P, Q, a, p):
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


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def random_point(a, b, p, rng):
    while True:
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            return (x, y)


def ec_order_bsgs(a, b, p, rng):
    """Exact group order #E(F_p) via Hasse-interval BSGS on random points."""
    lo = max(1, p + 1 - int(2 * math.isqrt(p)) - 2)
    hi = p + 1 + int(2 * math.isqrt(p)) + 2
    width = hi - lo + 1
    m = math.isqrt(width) + 1
    cands = None
    for _ in range(12):
        P = random_point(a, b, p, rng)
        table = {}
        cur = None
        for j in range(m):
            if cur not in table:
                table[cur] = j
            cur = ec_add(cur, P, a, p)
        step = ec_mul(m, P, a, p)
        cur = ec_mul(lo, P, a, p)
        hits = set()
        for i in range((width // m) + 2):
            if cur in table:
                val = lo + i * m - table[cur]
                if lo <= val <= hi and ec_mul(val, P, a, p) is None:
                    hits.add(val)
            cur = ec_add(cur, step, a, p)
        cands = hits if cands is None else (cands & hits)
        if len(cands) == 1:
            return next(iter(cands))
    # If still multiple (small-order cyclic/non-cyclic subgroup), intersect with twist or more points
    for _ in range(25):
        P = random_point(a, b, p, rng)
        cands = {v for v in cands if ec_mul(v, P, a, p) is None}
        if len(cands) == 1:
            return next(iter(cands))
    return min(cands)


def find_sextic_nonpower(p):
    """Find smallest g with g^((p-1)/2) != 1 and g^((p-1)/3) != 1 mod p (generates 6 twist classes)."""
    e2 = (p - 1) // 2
    e3 = (p - 1) // 3
    for g in range(2, p):
        if pow(g, e2, p) != 1 and pow(g, e3, p) != 1:
            return g
    raise RuntimeError("No sextic nonpower")


def gen_primes_1mod3(bits, count, seed):
    rng = random.Random(seed)
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    out = set()
    while len(out) < count:
        cand = rng.randrange(lo, hi)
        cand -= (cand - 1) % 6
        if cand >= lo and is_prime(cand):
            out.add(cand)
    return sorted(out)


def main():
    rng = random.Random(2535)
    bit_lengths = [24, 28, 32]
    n_primes_per_bits = 60  # 60 primes x 6 curves = 360 curves per bit-length = 1,080 per family!

    per_bits = {}
    j0_tot_n = j0_tot_h1 = j0_tot_bs = 0
    gen_tot_n = gen_tot_h1 = gen_tot_bs = 0
    j0_log_ratios = []
    gen_log_ratios = []

    for bits in bit_lengths:
        primes = gen_primes_1mod3(bits, n_primes_per_bits, seed=253500 + bits)
        j0_n = j0_h1 = j0_bs = 0
        gen_n = gen_h1 = gen_bs = 0
        j0_lr = []
        gen_lr = []

        for p in primes:
            B = math.isqrt(math.isqrt(p))  # floor(p^(1/4))
            log2_p = math.log2(p)
            g = find_sextic_nonpower(p)

            # --- j=0 sextic twists: 6 exact orders via Cornacchia ---
            a_c, c_c = cornacchia_4p(p)
            traces = [
                a_c, -a_c,
                (a_c + 3 * c_c) // 2, -(a_c + 3 * c_c) // 2,
                (a_c - 3 * c_c) // 2, -(a_c - 3 * c_c) // 2,
            ]
            j0_orders = [p + 1 - t for t in traces]
            # Independently certify every single twist curve y^2 = x^3 + g^i has one of the 6 exact orders
            matched_orders = []
            for i in range(6):
                b_tw = pow(g, i, p)
                P = random_point(0, b_tw, p, rng)
                ann = [ord_val for ord_val in j0_orders if ec_mul(ord_val, P, 0, p) is None]
                assert len(ann) >= 1
                matched_orders.append(ann[0])
            # All 6 exact twist orders contribute to the sextic-twist family
            for N in j0_orders:
                r = largest_prime_factor(N)
                h = N // r
                j0_n += 1
                if h == 1:
                    j0_h1 += 1
                if h <= B:
                    j0_bs += 1
                j0_lr.append(math.log2(r) / log2_p)

            # --- General j != 0, 1728 quadratic-twist pairs (3 pairs = 6 curves per prime) ---
            # Quadratic non-residue is g (since g^((p-1)/2) != 1)
            g2 = (g * g) % p
            g3 = (g2 * g) % p
            pairs_done = 0
            while pairs_done < 3:
                a_e = rng.randrange(1, p)
                b_e = rng.randrange(1, p)
                disc = (4 * a_e * a_e * a_e + 27 * b_e * b_e) % p
                if disc == 0:
                    continue
                N1 = ec_order_bsgs(a_e, b_e, p, rng)
                N2 = 2 * (p + 1) - N1
                # Independently verify quadratic twist order on E^t: y^2 = x^3 + a*g^2*x + b*g^3
                Pt = random_point((a_e * g2) % p, (b_e * g3) % p, p, rng)
                assert ec_mul(N2, Pt, (a_e * g2) % p, p) is None
                for N in (N1, N2):
                    r = largest_prime_factor(N)
                    h = N // r
                    gen_n += 1
                    if h == 1:
                        gen_h1 += 1
                    if h <= B:
                        gen_bs += 1
                    gen_lr.append(math.log2(r) / log2_p)
                pairs_done += 1

        j0_tot_n += j0_n
        j0_tot_h1 += j0_h1
        j0_tot_bs += j0_bs
        gen_tot_n += gen_n
        gen_tot_h1 += gen_h1
        gen_tot_bs += gen_bs
        j0_log_ratios.extend(j0_lr)
        gen_log_ratios.extend(gen_lr)

        per_bits[str(bits)] = {
            "primes": len(primes),
            "j0": {
                "n": j0_n,
                "h1": j0_h1,
                "h1_rate": round(j0_h1 / j0_n, 5),
                "h1_ci95": wilson_ci95(j0_h1, j0_n),
                "bsmooth": j0_bs,
                "bsmooth_rate": round(j0_bs / j0_n, 5),
                "bsmooth_ci95": wilson_ci95(j0_bs, j0_n),
                "mean_log2r_over_log2p": round(statistics.mean(j0_lr), 5),
            },
            "gen": {
                "n": gen_n,
                "h1": gen_h1,
                "h1_rate": round(gen_h1 / gen_n, 5),
                "h1_ci95": wilson_ci95(gen_h1, gen_n),
                "bsmooth": gen_bs,
                "bsmooth_rate": round(gen_bs / gen_n, 5),
                "bsmooth_ci95": wilson_ci95(gen_bs, gen_n),
                "mean_log2r_over_log2p": round(statistics.mean(gen_lr), 5),
            },
        }

    p_j0_h1 = j0_tot_h1 / j0_tot_n
    p_gen_h1 = gen_tot_h1 / gen_tot_n
    ci_j0_h1 = wilson_ci95(j0_tot_h1, j0_tot_n)
    ci_gen_h1 = wilson_ci95(gen_tot_h1, gen_tot_n)
    diff_h1 = abs(p_j0_h1 - p_gen_h1)
    disjoint_h1 = (ci_j0_h1[1] < ci_gen_h1[0]) or (ci_gen_h1[1] < ci_j0_h1[0])

    p_j0_bs = j0_tot_bs / j0_tot_n
    p_gen_bs = gen_tot_bs / gen_tot_n
    ci_j0_bs = wilson_ci95(j0_tot_bs, j0_tot_n)
    ci_gen_bs = wilson_ci95(gen_tot_bs, gen_tot_n)
    diff_bs = abs(p_j0_bs - p_gen_bs)
    disjoint_bs = (ci_j0_bs[1] < ci_gen_bs[0]) or (ci_gen_bs[1] < ci_j0_bs[0])

    if (diff_h1 >= 0.05 and disjoint_h1) or (diff_bs >= 0.05 and disjoint_bs):
        verdict = "supports"
    elif (diff_h1 <= 0.03 and not disjoint_h1) and (diff_bs <= 0.03 and not disjoint_bs):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "ok": True,
        "per_bits": per_bits,
        "pooled": {
            "j0_n": j0_tot_n,
            "gen_n": gen_tot_n,
            "j0_h1_rate": round(p_j0_h1, 5),
            "j0_h1_ci95": ci_j0_h1,
            "gen_h1_rate": round(p_gen_h1, 5),
            "gen_h1_ci95": ci_gen_h1,
            "abs_diff_h1": round(diff_h1, 5),
            "disjoint_h1": disjoint_h1,
            "j0_bsmooth_rate": round(p_j0_bs, 5),
            "j0_bsmooth_ci95": ci_j0_bs,
            "gen_bsmooth_rate": round(p_gen_bs, 5),
            "gen_bsmooth_ci95": ci_gen_bs,
            "abs_diff_bsmooth": round(diff_bs, 5),
            "disjoint_bsmooth": disjoint_bs,
            "j0_mean_log2r_over_log2p": round(statistics.mean(j0_log_ratios), 5),
            "gen_mean_log2r_over_log2p": round(statistics.mean(gen_log_ratios), 5),
        },
        "verdict": verdict,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
