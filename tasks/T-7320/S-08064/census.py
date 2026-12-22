#!/usr/bin/env python3
"""Deterministic pure-stdlib embedding-degree census for T-7320.

Groups:
  * 60 pseudo-Mersenne prime-order j=0 curves (k=16..30, four per k),
    p = 2^k - c (small odd c, p == 1 mod 3), E_b: y^2 = x^3 + b.
  * 60 size-matched generic prime-order curves (four per k, fixed seed),
    p a random k-bit prime with p == 1 mod 3 and j(E) not in {0, 1728}.

For every curve the prime group order r is certified by scalar multiplication
([r]P = O for a nonzero point P; since r is prime and r > p+1+2 sqrt(p) - r,
Hasse's bound forces r = #E(F_p)).  Exponents are computed with exact repeated
division of r-1.  The script prints one compact JSON object on its final line.
"""
import json
import math
import random
import sys

# ---------------------------------------------------------------- primality

_MR_BASES = (2, 3, 5, 7, 11)


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in _MR_BASES:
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


def sieve(limit):
    bs = bytearray(b"\x01") * (limit + 1)
    bs[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if bs[i]:
            start = i * i
            bs[start:limit + 1:i] = b"\x00" * (((limit - start) // i) + 1)
    return [i for i, v in enumerate(bs) if v]


_PRIMES = sieve(40000)


def factor_unique(n):
    out = []
    for p in _PRIMES:
        if p * p > n:
            break
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
    if n > 1:
        out.append(n)
    return out


# ------------------------------------------------------------- modular sqrt

def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def cornacchia_3(p):
    """Return (A,B) with A^2 + 3 B^2 = p for prime p == 1 mod 3."""
    root = sqrt_mod((p - 3) % p, p)
    for r0 in (root, p - root):
        a, b = p, r0
        while b * b > p:
            a, b = b, a % b
        x = b
        rem = p - x * x
        if rem >= 0 and rem % 3 == 0:
            y = math.isqrt(rem // 3)
            if x * x + 3 * y * y == p:
                return x, y
    raise ValueError("Cornacchia failed")


def primitive_root(p):
    phi = p - 1
    fs = factor_unique(phi)
    g = 2
    while True:
        if all(pow(g, phi // q, p) != 1 for q in fs):
            return g
        g += 1


# ------------------------------------------------------- Jacobian arithmetic
# Point (X:Y:Z) represents x = X/Z^2, y = Y/Z^3; (0,1,0) is infinity.

def jac_double(P, a, p):
    X, Y, Z = P
    if Z % p == 0 or Y % p == 0:
        return (0, 1, 0)
    XX = X * X % p
    YY = Y * Y % p
    YYYY = YY * YY % p
    ZZ = Z * Z % p
    S = (2 * ((X + YY) * (X + YY) - XX - YYYY)) % p
    M = (3 * XX + a * ZZ * ZZ) % p
    T = (M * M - 2 * S) % p
    X3 = T
    Y3 = (M * (S - T) - 8 * YYYY) % p
    Z3 = ((Y + Z) * (Y + Z) - YY - ZZ) % p
    return (X3, Y3, Z3)


def jac_add(P, Q, a, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 % p == 0:
        return Q
    if Z2 % p == 0:
        return P
    Z1Z1 = Z1 * Z1 % p
    Z2Z2 = Z2 * Z2 % p
    U1 = X1 * Z2Z2 % p
    U2 = X2 * Z1Z1 % p
    S1 = Y1 * Z2 * Z2Z2 % p
    S2 = Y2 * Z1 * Z1Z1 % p
    H = (U2 - U1) % p
    R = (2 * (S2 - S1)) % p
    if H == 0:
        if (S1 - S2) % p == 0:
            return jac_double(P, a, p)
        return (0, 1, 0)
    I = (2 * H) * (2 * H) % p
    J = H * I % p
    V = U1 * I % p
    X3 = (R * R - J - 2 * V) % p
    Y3 = (R * (V - X3) - 2 * S1 * J) % p
    Z3 = ((((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) % p) * H) % p
    return (X3, Y3, Z3)


def jac_mul(k, P, a, p):
    R = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = jac_add(R, Q, a, p)
        Q = jac_double(Q, a, p)
        k >>= 1
    return R


def jac_affine(P, p):
    X, Y, Z = P
    Z %= p
    if Z == 0:
        return None
    zi = pow(Z, p - 2, p)
    z2 = zi * zi % p
    return (X * z2 % p, Y * z2 % p * zi % p)


def is_inf(P, p):
    return P[2] % p == 0


# --------------------------------------------------------- curve construction

def find_point_j0(b, p):
    x = 0
    while True:
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            return (x, 0, 1)
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = sqrt_mod(rhs, p)
            if y > p - y:
                y = p - y
            return (x, y, 1)
        x += 1


def generate_pm_curves(per_k=4, kmin=16, kmax=30):
    curves = []
    for k in range(kmin, kmax + 1):
        cnt = 0
        c = 1 if (k % 2 == 1) else 3
        while cnt < per_k:
            p = (1 << k) - c
            if p > 3 and p % 3 == 1 and is_prime(p):
                A, B = cornacchia_3(p)
                traces = sorted(set((2 * A, -2 * A, A + 3 * B, -(A + 3 * B),
                                     A - 3 * B, -(A - 3 * B))))
                g = primitive_root(p)
                for j in range(6):
                    if cnt >= per_k:
                        break
                    b = pow(g, j, p)
                    for t in traces:
                        N = p + 1 - t
                        if N <= 3 or N == p or not is_prime(N):
                            continue
                        P = find_point_j0(b, p)
                        if is_inf(jac_mul(N, P, 0, p), p):
                            curves.append({
                                "k": k, "c": c, "p": p, "b": b, "twist_class": j,
                                "r": N, "t": t, "s_pm": (1 << k) - N,
                                "s_p": t - 1,
                            })
                            cnt += 1
                            break
            c += 6
    return curves


def random_point_general(a, b, p, rng):
    while True:
        x = rng.randrange(p)
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            return (x, 0, 1)
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = sqrt_mod(rhs, p)
            if rng.randrange(2):
                y = (-y) % p
            return (x, y, 1)


def bsgs_trace(P, a, p):
    """Find t in [-2sqrt(p)-4, 2sqrt(p)+4] with [p+1-t]P = O, or None."""
    B = 2 * math.isqrt(p) + 4
    m = math.isqrt(2 * B + 1)
    if m * m < 2 * B + 1:
        m += 1
    table = {}
    R = (0, 1, 0)
    for j in range(m):
        aff = jac_affine(R, p)
        if aff is None:
            if j == 0:
                table[None] = 0
        elif aff not in table:
            table[aff] = j
        R = jac_add(R, P, a, p)
    Q0 = jac_mul(p + 1 + B, P, a, p)
    mP = jac_mul(m, P, a, p)
    neg_mP = (mP[0], (-mP[1]) % p, mP[2])
    R = Q0
    max_i = (2 * B) // m + 1
    for i in range(max_i + 1):
        aff = jac_affine(R, p)
        if aff in table:
            T = i * m + table[aff]
            if T <= 2 * B:
                t = T - B
                if is_inf(jac_mul(p + 1 - t, P, a, p), p):
                    return t
        R = jac_add(R, neg_mP, a, p)
    return None


def generate_generic_curves(per_k=4, kmin=16, kmax=30, seed=3507320):
    rng = random.Random(seed)
    curves = []
    for k in range(kmin, kmax + 1):
        cnt = 0
        while cnt < per_k:
            while True:
                lo = (9 * (1 << k)) // 10
                p = rng.randrange(lo, 1 << k) | 1
                if p % 3 == 1 and is_prime(p):
                    break
            while cnt < per_k:
                a = rng.randrange(1, p)
                b = rng.randrange(1, p)
                if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                    continue
                P = random_point_general(a, b, p, rng)
                t = bsgs_trace(P, a, p)
                if t is None:
                    continue
                N = p + 1 - t
                if N <= 3 or N == p or not is_prime(N):
                    continue
                if not is_inf(jac_mul(N, P, a, p), p):
                    continue
                curves.append({
                    "k": k, "p": p, "a": a, "b": b, "r": N, "t": t,
                    "s_p": t - 1,
                })
                cnt += 1
                break
    return curves


# ------------------------------------------------------------ order / stats

def multiplicative_order(x, r, r_factors):
    x %= r
    if x == 0:
        raise ValueError("non-unit residue")
    d = r - 1
    for q in r_factors:
        while d % q == 0 and pow(x, d // q, r) == 1:
            d //= q
    return d


def average_ranks(values):
    order = sorted(range(len(values)), key=lambda i: values[i])
    ranks = [0.0] * len(values)
    i = 0
    while i < len(values):
        j = i
        while j + 1 < len(values) and values[order[j + 1]] == values[order[i]]:
            j += 1
        avg = (i + j) / 2.0 + 1.0
        for t in range(i, j + 1):
            ranks[order[t]] = avg
        i = j + 1
    return ranks


def rank_sum_stats(x, y):
    """One-sided Mann-Whitney z for x stochastically smaller than y."""
    n1, n2 = len(x), len(y)
    vals = list(x) + list(y)
    ranks = average_ranks(vals)
    r1 = sum(ranks[:n1])
    u1 = r1 - n1 * (n1 + 1) / 2.0
    N = n1 + n2
    # tie correction
    counts = {}
    for v in vals:
        counts[v] = counts.get(v, 0) + 1
    tie_term = sum(c * c * c - c for c in counts.values())
    var = n1 * n2 / 12.0 * ((N + 1) - tie_term / (N * (N - 1)))
    z = (u1 - n1 * n2 / 2.0) / math.sqrt(var) if var > 0 else 0.0
    return {"U1": u1, "z": z}


def ks_stats(x, y):
    """Directed D+ = max_t (F_x(t) - F_y(t)), and two-sided D."""
    n1, n2 = len(x), len(y)
    xs = sorted(x)
    ys = sorted(y)
    grid = sorted(set(xs) | set(ys))
    i = j = 0
    dplus = 0.0
    d = 0.0
    for t in grid:
        while i < n1 and xs[i] <= t:
            i += 1
        while j < n2 and ys[j] <= t:
            j += 1
        diff = i / n1 - j / n2
        if diff > dplus:
            dplus = diff
        if abs(diff) > d:
            d = abs(diff)
    return {"D_plus": dplus, "D_two_sided": d}


def wilson(k, n, z=1.96):
    p = k / n
    den = 1.0 + z * z / n
    ctr = (p + z * z / (2.0 * n)) / den
    half = z * math.sqrt(p * (1.0 - p) / n + z * z / (4.0 * n * n)) / den
    return [ctr - half, ctr + half]


def histogram_pairs(values):
    counts = {}
    for v in values:
        counts[v] = counts.get(v, 0) + 1
    return [[v, counts[v]] for v in sorted(counts)]


def main():
    pm = generate_pm_curves()
    gen = generate_generic_curves()

    pm_rows = []
    for cv in pm:
        r = cv["r"]
        p = cv["p"]
        t = cv["t"]
        s_p = t - 1
        s_pm = cv["s_pm"]
        rf = factor_unique(r - 1)
        d_p = multiplicative_order(p, r, rf)
        d_sp = multiplicative_order(s_p, r, rf)
        d_spm = multiplicative_order(s_pm, r, rf)
        d_2k = multiplicative_order(1 << cv["k"], r, rf)
        pm_rows.append({
            "k": cv["k"], "c": cv["c"], "p": p, "b": cv["b"], "r": r, "t": t,
            "s_p": s_p, "s_pm": s_pm, "embedding_degree": d_p,
            "ratio": d_p / (r - 1),
            "order_s_p": d_sp, "order_s_pm": d_spm, "order_2k": d_2k,
            "ord_p_eq_s_p": d_p == d_sp,
            "ord_2k_eq_s_pm": d_2k == d_spm,
            "ord_p_eq_s_pm": d_p == d_spm,
            "abs_s_p_le_2sqrtp_plus1": abs(s_p) <= 2 * math.isqrt(p) + 2,
            "abs_s_pm_le_2sqrtp_plus_c": abs(s_pm) <= abs(cv["c"]) + 2 * math.isqrt(p) + 2,
        })

    gen_rows = []
    for cv in gen:
        r = cv["r"]
        p = cv["p"]
        t = cv["t"]
        s_p = t - 1
        rf = factor_unique(r - 1)
        d_p = multiplicative_order(p, r, rf)
        d_sp = multiplicative_order(s_p, r, rf)
        gen_rows.append({
            "k": cv["k"], "p": p, "a": cv["a"], "b": cv["b"], "r": r, "t": t,
            "s_p": s_p, "embedding_degree": d_p, "ratio": d_p / (r - 1),
            "order_s_p": d_sp, "ord_p_eq_s_p": d_p == d_sp,
        })

    pm_d = [row["embedding_degree"] for row in pm_rows]
    gen_d = [row["embedding_degree"] for row in gen_rows]
    pm_ratio = [row["ratio"] for row in pm_rows]
    gen_ratio = [row["ratio"] for row in gen_rows]

    rs = rank_sum_stats(pm_d, gen_d)
    ks = ks_stats(pm_d, gen_d)
    rs_ratio = rank_sum_stats(pm_ratio, gen_ratio)
    ks_ratio = ks_stats(pm_ratio, gen_ratio)

    n1 = len(pm_d)
    n2 = len(gen_d)
    ks_crit = 1.3581 * math.sqrt((n1 + n2) / (n1 * n2))
    rank_ks_support = (rs["z"] < -1.6449) and (ks["D_plus"] > ks_crit)

    low = {}
    wilson_support = False
    for thr in (20, 100):
        k1 = sum(1 for v in pm_d if v <= thr)
        k2 = sum(1 for v in gen_d if v <= thr)
        w1 = wilson(k1, n1)
        w2 = wilson(k2, n2)
        suppressed = w1[0] > w2[1]
        if suppressed:
            wilson_support = True
        low[str(thr)] = {
            "pm_count": k1, "gen_count": k2,
            "pm_wilson95": [round(max(0.0, w1[0]), 6), round(w1[1], 6)],
            "gen_wilson95": [round(max(0.0, w2[0]), 6), round(w2[1], 6)],
            "pm_lower_gt_gen_upper": suppressed,
        }

    biased = rank_ks_support or wilson_support

    # Exact deterministic scalar summary for the platform expected-output check.
    summary = {
        "ok": True,
        "pm_count": n1,
        "generic_count": n2,
        "pm_per_k": 4,
        "generic_per_k": 4,
        "pm_order_transfer_ord_p_eq_ord_s_p": sum(1 for row in pm_rows if row["ord_p_eq_s_p"]),
        "pm_order_transfer_ord_2k_eq_ord_s_pm": sum(1 for row in pm_rows if row["ord_2k_eq_s_pm"]),
        "generic_order_transfer_ord_p_eq_ord_s_p": sum(1 for row in gen_rows if row["ord_p_eq_s_p"]),
        "pm_ord_p_eq_ord_s_pm_count": sum(1 for row in pm_rows if row["ord_p_eq_s_pm"]),
        "pm_prime_order_certified": sum(1 for row in pm_rows if is_prime(row["r"])),
        "generic_prime_order_certified": sum(1 for row in gen_rows if is_prime(row["r"])),
        "pm_ratio_median": round(sorted(pm_ratio)[n1 // 2 - 1] * 0.5 + sorted(pm_ratio)[n1 // 2] * 0.5, 6),
        "generic_ratio_median": round(sorted(gen_ratio)[n2 // 2 - 1] * 0.5 + sorted(gen_ratio)[n2 // 2] * 0.5, 6),
        "pm_degree_min": min(pm_d),
        "pm_degree_max": max(pm_d),
        "generic_degree_min": min(gen_d),
        "generic_degree_max": max(gen_d),
        "rank_sum_z_degree": round(rs["z"], 6),
        "ks_D_plus_degree": round(ks["D_plus"], 6),
        "ks_D_two_sided_degree": round(ks["D_two_sided"], 6),
        "ks_critical_95": round(ks_crit, 6),
        "rank_sum_z_ratio": round(rs_ratio["z"], 6),
        "ks_D_plus_ratio": round(ks_ratio["D_plus"], 6),
        "low_degree_20": low["20"],
        "low_degree_100": low["100"],
        "rank_ks_support": rank_ks_support,
        "wilson_support": wilson_support,
        "bias_decision": "supports_low_embedding_degree_bias" if biased else "no_bias_barrier",
        "pm_embedding_degrees_sorted": sorted(pm_d),
        "generic_embedding_degrees_sorted": sorted(gen_d),
        "pm_degree_histogram": histogram_pairs(pm_d),
        "generic_degree_histogram": histogram_pairs(gen_d),
        "pm_rows": pm_rows,
        "generic_rows": gen_rows,
    }
    print(json.dumps(summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
