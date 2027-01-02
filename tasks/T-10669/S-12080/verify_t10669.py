#!/usr/bin/env python3
"""T-10669: Prime-twist obstruction gaps for even k in [82,100] and tail growth.

Pure stdlib deterministic verifier. For each even k in 82..100:
  * finds literal smallest c == 3 (mod 6) with p=2^k-c prime (p==1 mod 3);
  * computes the six j=0 sextic-twist orders via 4p=A^2+27B^2 (Cornacchia);
  * tests primality of all six literal twist orders and gives explicit full
    prime factorizations for every composite order;
  * scans c upward for the first prime-twist order and reports gap;
  * reports max gap, all k with gap>=500, and whether any literal minimum
    has a prime twist.
Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
            59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
            127, 131, 137, 139, 149, 151, 157, 163, 167, 173)


def _small_primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]


SMALL_PRIMES = _small_primes(10000)


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in MR_BASES:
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


def pollard_rho(n):
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    # Deterministic Brent's rho with increasing c and x0.
    for c in range(1, 1000):
        y = 2 + c
        r = 1
        q = 1
        g = 1
        m = 128
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = (q * abs(x - y)) % n
                g = math.gcd(q, n)
                k += m
            r <<= 1
        if g == n:
            while True:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
                if g > 1:
                    break
        if 1 < g < n:
            return g
    raise RuntimeError("Pollard rho failed")


_FACT_CACHE = {}


def factorize(n):
    if n in _FACT_CACHE:
        return dict(_FACT_CACHE[n])
    m = n
    fac = {}

    def add(p, e=1):
        fac[p] = fac.get(p, 0) + e

    for p in SMALL_PRIMES:
        if p * p > m:
            break
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            add(p, e)
        if m == 1:
            break
    stack = [m] if m > 1 else []
    while stack:
        x = stack.pop()
        if x == 1:
            continue
        if is_prime(x):
            add(x)
            continue
        d = pollard_rho(x)
        stack.append(d)
        stack.append(x // d)
    # Verify exact complete factorization.
    prod = 1
    for p, e in fac.items():
        assert is_prime(p)
        prod *= p ** e
    assert prod == n
    _FACT_CACHE[n] = dict(fac)
    return fac


def factors_string(fac):
    return "*".join((str(p) if e == 1 else f"{p}^{e}")
                    for p, e in sorted(fac.items()))


def isqrt_exact(n):
    if n < 0:
        return None
    r = math.isqrt(n)
    return r if r * r == n else None


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
            if i >= m:
                raise ValueError("Tonelli-Shanks failure")
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def cornacchia_3(p):
    t = tonelli_shanks((-3) % p, p)
    if t * t % p != (-3) % p:
        raise ValueError("sqrt(-3) check failed")
    if t > p // 2:
        t = p - t
    r0, r1 = p, t
    while r1 * r1 > p:
        r0, r1 = r1, r0 % r1
    x = r1
    if (p - x * x) % 3 != 0:
        raise ValueError("Cornacchia failure")
    y = isqrt_exact((p - x * x) // 3)
    if y is None or x * x + 3 * y * y != p:
        raise ValueError("Cornacchia norm failed")
    return x, y


def cm_AB(p):
    x, y = cornacchia_3(p)
    for A, C in ((2 * x, 2 * y), (x - 3 * y, x + y),
                 (-x - 3 * y, x - y)):
        if C % 3 == 0:
            B = C // 3
            if A * A + 27 * B * B == 4 * p:
                if A % 3 != 1:
                    A = -A
                if A % 3 == 1 and A * A + 27 * B * B == 4 * p:
                    return A, B
    raise ValueError("CM representation failed")


def twist_orders(p):
    A, B = cm_AB(p)
    traces = [A, -A, (A + 9 * B) // 2, -(A + 9 * B) // 2,
              (A - 9 * B) // 2, -(A - 9 * B) // 2]
    orders = [p + 1 - t for t in traces]
    if any(o <= 0 for o in orders) or sum(orders) != 6 * (p + 1):
        raise ValueError("twist order sanity failed")
    return orders


def brute_twist_orders(p):
    if p % 6 != 1:
        return None
    quad = set((x * x) % p for x in range(p))
    orders = set()
    for b in range(1, p):
        cnt = 1
        for x in range(p):
            rhs = (x * x * x + b) % p
            if rhs == 0:
                cnt += 1
            elif rhs in quad:
                cnt += 2
        orders.add(cnt)
    return sorted(orders)


def validate_formula():
    checked = 0
    for p in range(7, 200):
        if p % 6 == 1 and is_prime(p):
            if sorted(twist_orders(p)) != brute_twist_orders(p):
                raise AssertionError(f"formula mismatch p={p}")
            checked += 1
    return checked


def main():
    validated = validate_formula()
    out = {
        "task": "T-10669",
        "ks": "82,84,86,88,90,92,94,96,98,100",
        "validated_small_primes": validated,
        "all_literal_prime_p_ok": True,
        "all_twist_order_sums_ok": True,
        "all_factors_verified": True,
        "literal_obstruction_count": 0,
        "literal_has_prime_twist_ks": "",
    }
    rows = []
    gaps = {}
    literal_prime_ks = []
    for k in range(82, 101, 2):
        n = 1 << k
        c = 3
        while True:
            p = n - c
            if p > 0 and is_prime(p):
                break
            c += 6
        if p % 6 != 1:
            out["all_literal_prime_p_ok"] = False
        literal_c = c
        literal_p = p
        orders = twist_orders(literal_p)
        if sum(orders) != 6 * (literal_p + 1):
            out["all_twist_order_sums_ok"] = False
        prime_flags = [is_prime(o) for o in orders]
        facs = []
        factor_strs = []
        for o, prim in zip(orders, prime_flags):
            if prim:
                facs.append(None)
                factor_strs.append("prime")
            else:
                fac = factorize(o)
                if math.prod(p0 ** e for p0, e in fac.items()) != o:
                    out["all_factors_verified"] = False
                facs.append(fac)
                factor_strs.append(factors_string(fac))
        has_prime = any(prime_flags)
        if has_prime:
            literal_prime_ks.append(k)
        else:
            out["literal_obstruction_count"] += 1
        # scan upward for first c with a prime twist order
        scan_c = literal_c
        first_c = None
        first_prime_orders = None
        while True:
            pp = n - scan_c
            if pp > 0 and is_prime(pp):
                ords2 = twist_orders(pp)
                pr2 = [o for o in ords2 if is_prime(o)]
                if pr2:
                    first_c = scan_c
                    first_prime_orders = pr2
                    break
            scan_c += 6
            if scan_c - literal_c > 100000:
                raise RuntimeError("scan bound exceeded")
        gap = first_c - literal_c
        gaps[k] = gap
        pref = f"k{k}"
        out[f"{pref}_literal_c"] = literal_c
        out[f"{pref}_literal_p"] = str(literal_p)
        out[f"{pref}_literal_p_bits"] = literal_p.bit_length()
        out[f"{pref}_literal_p_is_prime"] = bool(is_prime(literal_p))
        for idx in range(6):
            out[f"{pref}_order{idx}_value"] = str(orders[idx])
            out[f"{pref}_order{idx}_is_prime"] = bool(prime_flags[idx])
            out[f"{pref}_order{idx}_factors"] = factor_strs[idx]
        out[f"{pref}_literal_has_prime_twist"] = bool(has_prime)
        out[f"{pref}_first_prime_twist_c"] = first_c
        out[f"{pref}_gap"] = gap
        out[f"{pref}_first_prime_twist_primes"] = ",".join(
            str(o) for o in first_prime_orders)
        rows.append((k, literal_c, literal_p, orders, prime_flags,
                     factor_strs, first_c, gap, first_prime_orders))
    max_gap = max(gaps.values())
    max_gap_ks = [str(k) for k in gaps if gaps[k] == max_gap]
    gap_ge_500 = [str(k) for k in gaps if gaps[k] >= 500]
    out["max_gap"] = max_gap
    out["max_gap_ks"] = ",".join(max_gap_ks)
    out["gap_ge_500_ks"] = ",".join(gap_ge_500)
    out["literal_has_prime_twist_ks"] = ",".join(
        str(k) for k in literal_prime_ks)
    out["all_literal_obstructed"] = len(literal_prime_ks) == 0
    out["ok"] = bool(
        out["all_literal_prime_p_ok"]
        and out["all_twist_order_sums_ok"]
        and out["all_factors_verified"]
        and len(rows) == 10)
    print("T-10669 prime-twist obstruction gaps for even k in [82,100]")
    for (k, lc, lp, orders, flags, fstrs, fc, gap, fpr) in rows:
        print(f"k={k} literal_c={lc} p_bits={lp.bit_length()} "
              f"primes={sum(flags)}/6 first_c={fc} gap={gap}")
    print(f"max_gap={max_gap} at k={out['max_gap_ks']} "
          f"gap>=500 k={out['gap_ge_500_ks']} "
          f"literal_prime_twist_k={out['literal_has_prime_twist_ks']} "
          f"ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
