#!/usr/bin/env python3
"""
T-7391: ECDSA HNP regime-B (L=4, m=24) LLL delta boundary on fresh seeds
60604 and 60605.

Pure Python standard library only.  This is a finite 64-bit synthetic
experiment; it makes no sub-sqrt or o(sqrt(r)) ECDLP claim.
"""
import sys
import time
import math
import json
import hashlib
from decimal import Decimal, localcontext
from fractions import Fraction

MASK64 = (1 << 64) - 1


class SplitMix64:
    def __init__(self, seed):
        self.state = seed & MASK64

    def next64(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return z ^ (z >> 31)


def is_prime64(n):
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
    # Deterministic Miller-Rabin bases for all n < 2^64.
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


def sqrt_mod_prime(a, p):
    a %= p
    if a == 0:
        return 0
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
        if (r * r) % p != a:
            raise ValueError("no square root")
        return r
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
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
            if i >= m:
                raise ValueError("Tonelli-Shanks failure")
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        m = i
    if (r * r) % p != a:
        raise ValueError("square root check failed")
    return r


def cornacchia_4p_a2_27b2(p):
    """Return (A, B) with 4*p = A^2 + 27*B^2 for prime p == 1 mod 6."""
    t = sqrt_mod_prime(p - 3, p)  # square root of -3 modulo p
    for rr in (t, p - t):
        a0, b0 = p, rr
        while b0 * b0 > p:
            a0, b0 = b0, a0 % b0
        x = b0
        rem = p - x * x
        if rem <= 0 or rem % 3 != 0:
            continue
        y2 = rem // 3
        y = math.isqrt(y2)
        if y * y != y2:
            continue
        if x * x + 3 * y * y != p:
            continue
        # Convert p = x^2 + 3*y^2 to 4p = X^2 + 3*Y^2 with X=2x, Y=2y,
        # then act by Eisenstein units to make Y divisible by 3.
        x0, y0 = 2 * x, 2 * y
        candidates = []
        for sg in (1, -1):
            candidates.append((sg * x0, sg * y0))
        if (x0 - y0) % 2 == 0:
            u1 = ((x0 - 3 * y0) // 2, (x0 + y0) // 2)
            u2 = ((x0 + 3 * y0) // 2, (-x0 + y0) // 2)
            for xx, yy in (u1, u2):
                for sg in (1, -1):
                    candidates.append((sg * xx, sg * yy))
        for xx, yy in candidates:
            if yy % 3 == 0:
                B = yy // 3
                if B != 0 and xx * xx + 27 * B * B == 4 * p:
                    return xx, B
    raise ValueError("Cornacchia representation not found")


def j_zero_traces(A, B, p):
    """Six Frobenius traces of the sextic twists of a j=0 curve over F_p."""
    bound = 2 * math.isqrt(p)
    traces = {A, -A}
    for s1 in (1, -1):
        for s2 in (1, -1):
            num = s1 * A + s2 * 9 * B
            if num % 2 == 0:
                t = num // 2
                if abs(t) <= bound:
                    traces.add(t)
    return sorted(traces)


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
        lam = (3 * x1 * x1) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, p)
        P = ec_add(P, P, p)
        k >>= 1
    return R


def gen_fresh_curves(seed, need=10):
    """Deterministically generate `need` certified 64-bit prime-order j=0 curves."""
    stream = SplitMix64(seed ^ 0x5EED5EED1234ABCD)
    curves = []
    seen_p = set()
    seen_r = set()
    while len(curves) < need:
        # Generate a 64-bit prime p == 1 mod 6.
        while True:
            x = stream.next64()
            p = (x & ((1 << 63) - 1)) | (1 << 63)
            p -= (p - 1) % 6
            if p >= (1 << 64):
                p -= 6
            if p < (1 << 63):
                p += 6
            if is_prime64(p):
                break
        if p in seen_p:
            continue
        A, B = cornacchia_4p_a2_27b2(p)
        if A * A + 27 * B * B != 4 * p:
            raise AssertionError("Cornacchia identity failed")
        traces = j_zero_traces(A, B, p)
        prime_orders = []
        for t in traces:
            r = p + 1 - t
            if r > 3 and r.bit_length() == 64 and is_prime64(r):
                prime_orders.append(r)
        if not prime_orders:
            continue
        # Deterministically rotate candidate orders using the stream.
        off = stream.next64() % len(prime_orders)
        prime_orders = prime_orders[off:] + prime_orders[:off]
        found = None
        for r in prime_orders:
            if r in seen_r:
                continue
            for b in range(1, 300):
                if b % p == 0:
                    continue
                point = None
                for x in range(0, 24):
                    rhs = (x * x % p * x + b) % p
                    if rhs == 0:
                        continue
                    if pow(rhs, (p - 1) // 2, p) != 1:
                        continue
                    y = sqrt_mod_prime(rhs, p)
                    G = (x, y)
                    if ec_mul(r, G, p) is None:
                        point = G
                        break
                if point is not None:
                    # Certify curve, point, and exact prime order.
                    if (point[1] * point[1] - (point[0] ** 3 + b)) % p != 0:
                        raise AssertionError("point not on curve")
                    if math.gcd(1, p) != 1 or b % p == 0:
                        raise AssertionError("singular j=0 curve")
                    if ec_mul(r, point, p) is not None:
                        raise AssertionError("r does not annihilate G")
                    if not is_prime64(r):
                        raise AssertionError("order is not prime")
                    # Hasse and strict 2r > p+1+2*sqrt(p) certify #E(F_p)=r.
                    if p + 1 + 2 * math.isqrt(p) >= 2 * r:
                        raise AssertionError("Hasse exact-order certificate failed")
                    found = (p, r, b, point)
                    break
            if found is not None:
                break
        if found is not None:
            p0, r0, b0, G0 = found
            curves.append({"p": p0, "r": r0, "b": b0, "G": G0})
            seen_p.add(p0)
            seen_r.add(r0)
    return curves


def make_instance(curve, seed, idx, L=4, m=24):
    """Create a genuine ECDSA instance with small nonces k_i <= (r-1)/2^L."""
    p = curve["p"]
    r = curve["r"]
    b = curve["b"]
    G = curve["G"]
    S = 1 << L
    kmax = (r - 1) // S
    stream = SplitMix64(
        ((seed & 0xFFFFFFFF) << 24) ^ ((idx + 1) * 0x9E3779B97F4A7C15) ^ 0xA5A55A5A0F0F1234
    )
    d = (stream.next64() % (r - 1)) + 1
    ks = []
    sigs = []
    for i in range(m):
        for attempt in range(32):
            k = (stream.next64() % kmax) + 1
            if not (1 <= k <= kmax):
                raise AssertionError("nonce range failure")
            R = ec_mul(k, G, p)
            if R is None:
                continue
            ri = R[0] % r
            if ri == 0:
                continue
            msg = ("T-7391|seed=%d|idx=%d|sig=%d|attempt=%d" % (seed, idx, i, attempt)).encode()
            h = int.from_bytes(hashlib.sha256(msg).digest(), "big") % r
            invk = pow(k, r - 2, r)
            s = (invk * ((h + ri * d) % r)) % r
            if s == 0:
                continue
            # Genuine ECDSA congruence check.
            if (s * k - h - ri * d) % r != 0:
                raise AssertionError("ECDSA congruence failure")
            ks.append(k)
            sigs.append((ri, s, h))
            break
        else:
            raise RuntimeError("could not generate signature")
    Q = ec_mul(d, G, p)
    return {"d": d, "ks": ks, "sigs": sigs, "Q": Q, "S": S, "kmax": kmax}


# ---------- Exact Gram-Schmidt helpers (Fraction) ----------

def gram_schmidt_fraction(B):
    n = len(B)
    m = len(B[0])
    G = [[0] * n for _ in range(n)]
    for i in range(n):
        Bi = B[i]
        Gi = G[i]
        for j in range(i + 1):
            Bj = B[j]
            s = 0
            for t in range(m):
                s += Bi[t] * Bj[t]
            Gi[j] = s
            G[j][i] = s
    mu = [[Fraction(0)] * n for _ in range(n)]
    Bn = [Fraction(0)] * n
    for i in range(n):
        mui = mu[i]
        Gi = G[i]
        for j in range(i):
            s = Fraction(Gi[j])
            muj = mu[j]
            for t in range(j):
                s -= mui[t] * muj[t] * Bn[t]
            mui[j] = s / Bn[j]
        s = Fraction(Gi[i])
        for t in range(i):
            s -= mui[t] * mui[t] * Bn[t]
        Bn[i] = s
    return mu, Bn, G


def init_deweger(B):
    """Return integer de Weger parameters d and lambda from exact Fraction GS."""
    n = len(B)
    mu, Bn, _ = gram_schmidt_fraction(B)
    d = [1] * (n + 1)
    for i in range(n):
        val = d[i] * Bn[i]
        if val.denominator != 1:
            raise AssertionError("non-integral determinant invariant")
        d[i + 1] = val.numerator
    lam = [[0] * n for _ in range(n)]
    for i in range(n):
        mui = mu[i]
        li = lam[i]
        for j in range(i):
            val = d[j + 1] * mui[j]
            if val.denominator != 1:
                raise AssertionError("non-integral lambda invariant")
            li[j] = val.numerator
    return d, lam


def fraction_certificate(B, delta_num, delta_den):
    """Exact Fraction Gram-Schmidt certificate for an LLL-reduced basis."""
    n = len(B)
    mu, Bn, G = gram_schmidt_fraction(B)
    for i in range(n):
        if Bn[i] <= 0:
            return False, "non-positive Gram-Schmidt norm"
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                return False, "size-reduction violation"
    delta = Fraction(delta_num, delta_den)
    for k in range(1, n):
        lhs = delta * Bn[k - 1]
        rhs = Bn[k] + mu[k][k - 1] * mu[k][k - 1] * Bn[k - 1]
        if lhs > rhs:
            return False, "Lovasz violation"
    return True, "exact Fraction Gram-Schmidt certificate passed"


# ---------- High-precision preconditioner and exact integral LLL ----------

def gs_decimal_to_float(B, prec=60):
    """Gram-Schmidt in high-precision Decimal, returned as floats."""
    n = len(B)
    m = len(B[0])
    with localcontext() as ctx:
        ctx.prec = prec
        zero = Decimal(0)
        G = [[zero] * n for _ in range(n)]
        for i in range(n):
            Bi = B[i]
            Gi = G[i]
            for j in range(i + 1):
                Bj = B[j]
                s = 0
                for t in range(m):
                    s += Bi[t] * Bj[t]
                v = Decimal(s)
                Gi[j] = v
                G[j][i] = v
        mu = [[zero] * n for _ in range(n)]
        Bn = [zero] * n
        for i in range(n):
            mui = mu[i]
            Gi = G[i]
            for j in range(i):
                s = Gi[j]
                muj = mu[j]
                for t in range(j):
                    s -= mui[t] * muj[t] * Bn[t]
                mui[j] = s / Bn[j]
            s = Gi[i]
            for t in range(i):
                s -= mui[t] * mui[t] * Bn[t]
            Bn[i] = s
        if any(Bn[i] <= 0 for i in range(n)):
            raise ArithmeticError("Decimal Gram-Schmidt loss of positivity")
        muf = [[0.0] * n for _ in range(n)]
        Bnf = [0.0] * n
        for i in range(n):
            Bnf[i] = float(Bn[i])
            for j in range(i):
                muf[i][j] = float(mu[i][j])
        return muf, Bnf


def lll_integral_preconditioned(B, delta_num, delta_den, refresh=100):
    """
    Exact integral LLL reduction of integer basis B at rational delta.

    Phase 1 applies only unimodular integer row operations, using incremental
    floating-point Gram-Schmidt refreshed periodically with 60-digit Decimal
    Gram-Schmidt.  Phase 2 runs exact integer de Weger LLL from that basis so
    the returned basis is certified exactly by Fraction Gram-Schmidt.
    """
    n = len(B)
    m = len(B[0])
    B = [row[:] for row in B]
    mu, Bn = gs_decimal_to_float(B)

    def refresh_state():
        try:
            return gs_decimal_to_float(B)
        except ArithmeticError:
            return gs_decimal_to_float(B, prec=100)

    delta = delta_num / delta_den
    k = 1
    skip = False
    since = 0
    swaps_pre = 0
    row_ops_pre = 0
    while k < n:
        if not skip:
            muk = mu[k]
            Bk = B[k]
            j = k - 1
            while j >= 0:
                L = muk[j]
                q = math.floor(L + 0.5)
                if q:
                    Bj = B[j]
                    Bk = [x - q * y for x, y in zip(Bk, Bj)]
                    muj = mu[j]
                    for i in range(j):
                        muk[i] -= q * muj[i]
                    muk[j] = L - q
                    row_ops_pre += 1
                j -= 1
            B[k] = Bk
        skip = False
        mu_old = mu[k][k - 1]
        if delta * Bn[k - 1] <= Bn[k] + mu_old * mu_old * Bn[k - 1]:
            k += 1
        else:
            B[k - 1], B[k] = B[k], B[k - 1]
            mu[k - 1], mu[k] = mu[k], mu[k - 1]
            B1 = Bn[k - 1]
            B2 = Bn[k]
            Bnew = B2 + mu_old * mu_old * B1
            c1 = mu_old * B1 / Bnew
            c2 = B2 / Bnew
            for i in range(k + 1, n):
                mui = mu[i]
                a = mui[k - 1]
                bb = mui[k]
                mui[k - 1] = a * c1 + bb * c2
                mui[k] = a - bb * mu_old
            mu[k][k - 1] = c1
            Bn[k - 1] = Bnew
            Bn[k] = B1 * B2 / Bnew
            swaps_pre += 1
            since += 1
            if since >= refresh:
                mu, Bn = refresh_state()
                since = 0
            if k >= 2:
                k -= 1
                skip = True
            else:
                k = 1
                skip = False

    # Phase 2: exact integer de Weger LLL finishing pass.
    d, lam = init_deweger(B)
    k = 1
    skip = False
    swaps_exact = 0
    while k < n:
        if not skip:
            lk = lam[k]
            Bk = B[k]
            j = k - 1
            while j >= 0:
                dj = d[j + 1]
                L = lk[j]
                q = (2 * L + dj) // (2 * dj)
                if q:
                    Bj = B[j]
                    Bk = [x - q * y for x, y in zip(Bk, Bj)]
                    lj = lam[j]
                    for i in range(j):
                        lk[i] -= q * lj[i]
                    lk[j] = L - q * dj
                    row_ops_pre += 1
                j -= 1
            B[k] = Bk
        skip = False
        L = lam[k][k - 1]
        if delta_num * d[k] * d[k] <= delta_den * (d[k + 1] * d[k - 1] + L * L):
            k += 1
        else:
            B[k - 1], B[k] = B[k], B[k - 1]
            lam[k - 1], lam[k] = lam[k], lam[k - 1]
            lam[k][k - 1] = L
            old_dk = d[k]
            old_dprev = d[k - 1]
            old_dnext = d[k + 1]
            for i in range(k + 1, n):
                li = lam[i]
                a = li[k - 1]
                bb = li[k]
                li[k - 1] = (L * a + old_dprev * bb) // old_dk
                li[k] = (old_dnext * a - L * bb) // old_dk
            d[k] = (old_dnext * old_dprev + L * L) // old_dk
            swaps_exact += 1
            if k >= 2:
                k -= 1
                skip = True
            else:
                k = 1
                skip = False

    return B, {
        "swaps_pre": swaps_pre,
        "swaps_exact": swaps_exact,
        "swaps_total": swaps_pre + swaps_exact,
    }


def make_kannan_basis(sigs, r, L=4):
    m = len(sigs)
    S = 1 << L
    Kmax = (r - 1) // S
    c = Kmax // 2
    a = []
    bb = []
    for ri, si, hi in sigs:
        inv = pow(si, r - 2, r)
        a.append((ri * inv) % r)
        bb.append((hi * inv) % r)
    rows = []
    for i in range(m):
        row = [0] * (m + 2)
        row[i] = S * r
        rows.append(row)
    rows.append([S * a[i] for i in range(m)] + [1, 0])
    rows.append([S * (bb[i] - c) for i in range(m)] + [0, r])
    return rows, S, Kmax, c


def solve_hnp_public(curve, Q, sigs, delta_num, delta_den, L=4):
    """Solver sees only public curve data, Q, and ECDSA signatures."""
    p = curve["p"]
    r = curve["r"]
    b = curve["b"]
    G = curve["G"]
    rows, S, Kmax, c = make_kannan_basis(sigs, r, L)
    t0 = time.perf_counter()
    reduced, swap_info = lll_integral_preconditioned(rows, delta_num, delta_den)
    lll_seconds = time.perf_counter() - t0

    # Recompute public slopes for a cheap nonce-range filter.
    a = []
    bb = []
    for ri, si, hi in sigs:
        inv = pow(si, r - 2, r)
        a.append((ri * inv) % r)
        bb.append((hi * inv) % r)

    seen = set()
    recovered = None
    for row in reduced:
        z = row[-1]
        if z == 0 or z % r != 0:
            continue
        zz = (z // r) % r
        if zz == 0:
            continue
        cand = (row[-2] % r) * pow(zz, r - 2, r) % r
        if cand == 0 or cand in seen:
            continue
        seen.add(cand)
        # Public-consistency filter: implied nonces must lie in [1, Kmax].
        ok_range = True
        for i in range(len(sigs)):
            ki = (a[i] * cand + bb[i]) % r
            if ki == 0 or ki > Kmax:
                ok_range = False
                break
        if not ok_range:
            continue
        if ec_mul(cand, G, p) == Q:
            recovered = cand
            break
    return recovered, lll_seconds, swap_info, len(seen), reduced


def main():
    t_start = time.perf_counter()
    seeds = [60604, 60605]
    L = 4
    m = 24
    delta_34 = (3, 4)
    delta_99 = (99, 100)
    prior_orders = {
        # T-7379 and T-7343 orders (fresh-curve separation check only; never used).
        0xC3493E08C74D1FA3, 0xE0620366F3BEA89B, 0xD9B47B9D7D7328BB,
        0xB8452D36CF81B517, 0xBCDC3730DA258E65, 0xE636F88B40D1ED65,
        0xB469ED13903350C1, 0xD6102A77580891B3, 0xD09AF0F32E8F3AC7,
        0xD1CCF92759DC9E69, 0xF83AD00D020A96AD, 0xFA82ACB706CC598F,
        0x8A6857FF5BF830CB, 0xB16391222E87ED85, 0xE223738C59036DF1,
        0xCE8E4464C76FA1EB, 0xD9B95F2F150EFA3F, 0xD7D1B444340EE473,
        0xB958D384966B6331, 0x8A0D969535B8B0E9,
    }

    per_seed_stats = {}
    all_curves_orders = {}
    pooled_75 = 0
    pooled_99 = 0
    transitions = {"neither": 0, "only_34": 0, "only_99": 0, "both": 0}
    certificates_passed = 0
    certificates_expected = 0
    total_lll_seconds = 0.0
    total_cert_seconds = 0.0
    per_instance_records = []
    all_unique_orders = set()

    for seed in seeds:
        curves = gen_fresh_curves(seed, need=10)
        seed_75 = 0
        seed_99 = 0
        seed_lll_seconds = 0.0
        seed_certs = 0
        orders_hex = []
        for idx, curve in enumerate(curves):
            p = curve["p"]
            r = curve["r"]
            if r in prior_orders or r in all_unique_orders:
                raise AssertionError("curve order not fresh or duplicated")
            all_unique_orders.add(r)
            orders_hex.append(format(r, "x"))
            inst = make_instance(curve, seed, idx, L=L, m=m)
            sigs = inst["sigs"]
            Q = inst["Q"]
            d_true = inst["d"]
            ks = inst["ks"]

            rec75, sec75, info75, cands75, red75 = solve_hnp_public(
                curve, Q, sigs, delta_34[0], delta_34[1], L=L
            )
            rec99, sec99, info99, cands99, red99 = solve_hnp_public(
                curve, Q, sigs, delta_99[0], delta_99[1], L=L
            )

            # Exact Fraction Gram-Schmidt certificates for both reduced bases.
            tc0 = time.perf_counter()
            ok75, msg75 = fraction_certificate(red75, delta_34[0], delta_34[1])
            ok99, msg99 = fraction_certificate(red99, delta_99[0], delta_99[1])
            total_cert_seconds += time.perf_counter() - tc0
            certificates_expected += 2
            if ok75:
                certificates_passed += 1
            else:
                raise AssertionError("delta=3/4 certificate failed: " + msg75)
            if ok99:
                certificates_passed += 1
            else:
                raise AssertionError("delta=0.99 certificate failed: " + msg99)

            # Solver correctness / truth checks.
            hit75 = rec75 is not None and rec75 == d_true
            hit99 = rec99 is not None and rec99 == d_true
            if rec75 is not None and rec75 != d_true:
                raise AssertionError("false delta=3/4 recovery")
            if rec99 is not None and rec99 != d_true:
                raise AssertionError("false delta=0.99 recovery")
            if hit75:
                seed_75 += 1
            if hit99:
                seed_99 += 1
            if hit75 and hit99:
                transitions["both"] += 1
            elif hit75 and not hit99:
                transitions["only_34"] += 1
            elif (not hit75) and hit99:
                transitions["only_99"] += 1
            else:
                transitions["neither"] += 1

            lll_sec = sec75 + sec99
            seed_lll_seconds += lll_sec
            total_lll_seconds += lll_sec
            seed_certs += 2
            per_instance_records.append(
                {
                    "seed": seed,
                    "index": idx,
                    "p_hex": format(p, "x"),
                    "r_hex": format(r, "x"),
                    "b": curve["b"],
                    "delta_34": hit75,
                    "delta_99": hit99,
                    "lll_seconds_34": round(sec75, 6),
                    "lll_seconds_99": round(sec99, 6),
                    "swaps_34_total": info75["swaps_total"],
                    "swaps_99_total": info99["swaps_total"],
                    "swaps_34_exact": info75["swaps_exact"],
                    "swaps_99_exact": info99["swaps_exact"],
                    "cert_34": ok75,
                    "cert_99": ok99,
                    "candidates_34": cands75,
                    "candidates_99": cands99,
                }
            )

        pooled_75 += seed_75
        pooled_99 += seed_99
        per_seed_stats[str(seed)] = {
            "delta_34": seed_75,
            "delta_99": seed_99,
            "n": 10,
            "lll_seconds": round(seed_lll_seconds, 6),
            "certificates": seed_certs,
        }
        all_curves_orders[str(seed)] = orders_hex

    n_total = 20
    seed99_counts = [per_seed_stats[str(s)]["delta_99"] for s in seeds]
    # Pre-registered verdict predicates, applied literally and reported separately.
    support_condition = bool(
        pooled_99 >= 18
        and all(x >= 8 for x in seed99_counts)
        and (pooled_99 - pooled_75) >= 2
    )
    refute_condition = bool(
        pooled_75 >= 18
        or pooled_99 <= 14
        or any(x < 6 for x in seed99_counts)
    )
    rule_conflict = bool(support_condition and refute_condition)
    if support_condition and not refute_condition:
        verdict = "supports"
    elif refute_condition and not support_condition:
        verdict = "refutes"
    else:
        # Either both predicates fire (logically inconsistent rule at this
        # boundary) or neither fires; in both cases the formal verdict is
        # inconclusive, with both predicate values reported explicitly.
        verdict = "inconclusive"

    total_seconds = time.perf_counter() - t_start
    lll_under_60s = total_seconds < 60.0
    result = {
        "ok": True,
        "task": "T-7391",
        "experiment": "ECDSA_HNP_regime_B_L4_m24_LLL_delta_boundary",
        "seeds": seeds,
        "curves": n_total,
        "L": L,
        "m": m,
        "delta_34_recovered": pooled_75,
        "delta_99_recovered": pooled_99,
        "per_seed": per_seed_stats,
        "transitions": transitions,
        "certificates_passed": certificates_passed,
        "certificates_expected": certificates_expected,
        "orders_hex": all_curves_orders,
        "lll_seconds": round(total_lll_seconds, 4),
        "certificate_seconds": round(total_cert_seconds, 4),
        "total_seconds": round(total_seconds, 4),
        "lll_under_60s": lll_under_60s,
        "no_sub_sqrt_claim": True,
        "no_o_sqrt_r_claim": True,
        "support_condition_met": support_condition,
        "refute_condition_met": refute_condition,
        "rule_conflict": rule_conflict,
        "verdict": verdict,
        "per_instance": per_instance_records,
    }
    print("T-7391 fresh-seed ECDSA HNP LLL delta boundary summary")
    for seed in seeds:
        st = per_seed_stats[str(seed)]
        print(
            "seed %d: delta=3/4 %d/10, delta=0.99 %d/10, certs=%d, lll_s=%.3f"
            % (seed, st["delta_34"], st["delta_99"], st["certificates"], st["lll_seconds"])
        )
    print(
        "pooled: delta=3/4 %d/20, delta=0.99 %d/20, transitions=%s"
        % (pooled_75, pooled_99, transitions)
    )
    print(
        "certificates=%d/%d, lll_seconds=%.3f, total_seconds=%.3f, verdict=%s"
        % (
            certificates_passed,
            certificates_expected,
            total_lll_seconds,
            total_seconds,
            verdict,
        )
    )
    # One compact final machine-readable line.
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
