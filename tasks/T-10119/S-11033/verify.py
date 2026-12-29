#!/usr/bin/env python3
"""Census of prime-order j=0 curves E_b: y^2 = x^3 + b over F_p, p = 1 (mod 3).

For each prime 7 <= p <= 5000 with p = 1 (mod 3), take b representatives
modulo sixth powers (the sextic twist classes; gcd(6, p-1) = 6), count
points naively, keep prime order r = p + 1 - t, compute the embedding
degree k = ord_r(p) by factoring r - 1, and check:
  * k not in {1, 2} (for r > 3),
  * r divides Phi_k(t - 1) for the computed k (cyclotomic via mobius),
  * r | t - 2 iff k = 1 and r | t iff k = 2 (both never happen),
  * the Hasse bound t^2 <= 4p and t odd.
Also flags pseudo-Mersenne primes p = 2^m - c with 1 <= c <= 64.
Prints one JSON object on the last line.
"""
import json
from collections import Counter

LIMIT = 5000


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i, v in enumerate(sieve) if v]


PRIMES = primes_upto(100000)


def is_prime(n):
    if n < 2:
        return False
    for q in PRIMES:
        if q * q > n:
            return True
        if n % q == 0:
            return n == q
    return True


def factorize(n):
    out = {}
    for q in PRIMES:
        if q * q > n:
            break
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def order_mod(a, r):
    """Multiplicative order of a modulo prime r (a not divisible by r)."""
    a %= r
    assert a != 0
    k = r - 1
    for q, e in factorize(r - 1).items():
        for _ in range(e):
            if pow(a, k // q, r) == 1:
                k //= q
            else:
                break
    assert pow(a, k, r) == 1
    return k


def mobius(n):
    f = factorize(n)
    if any(e > 1 for e in f.values()):
        return 0
    return -1 if len(f) % 2 else 1


def cyclotomic(k, x):
    """Phi_k(x) = prod_{d|k} (x^d - 1)^{mu(k/d)} as an exact integer."""
    num, den = 1, 1
    for d in range(1, k + 1):
        if k % d == 0:
            mu = mobius(k // d)
            if mu == 1:
                num *= x ** d - 1
            elif mu == -1:
                den *= x ** d - 1
    assert den != 0 and num % den == 0
    return num // den


def primitive_root(p):
    fac = factorize(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g
    raise AssertionError


def count_points(p, b):
    # squares histogram
    squares = Counter((y * y) % p for y in range(p))
    total = 1  # point at infinity
    for x in range(p):
        total += squares.get((x * x * x + b) % p, 0)
    return total


def main():
    checked_primes = 0
    twist_classes = 0
    prime_order = []
    anomalous = 0
    small_exceptions = []
    k_counter = Counter()
    small_k = Counter()
    pseudo = []
    for p in primes_upto(LIMIT):
        if p < 7 or p % 3 != 1:
            continue
        checked_primes += 1
        # pseudo-Mersenne flag: p + c is a power of two, 1 <= c <= 64
        c = (1 << (p + 64).bit_length()) - p
        is_pseudo = 1 <= c <= 64
        g = primitive_root(p)
        reps = [pow(g, i, p) for i in range(6)]
        assert len(set(reps)) == 6
        for b in reps:
            twist_classes += 1
            r = count_points(p, b)
            t = p + 1 - r
            assert t * t <= 4 * p, (p, b, t)
            if not is_prime(r) or r <= 3:
                continue
            assert t % 2 == 1, (p, b, r, t)
            if r == p:  # anomalous t = 1: ord_r(p) undefined
                anomalous += 1
                continue
            k = order_mod(p, r)
            if p >= 17:
                assert k not in (1, 2), (p, b, r, t, k)
                assert (t - 2) % r != 0 and t % r != 0
            elif k in (1, 2):
                small_exceptions.append({"p": p, "b": b, "r": r, "t": t, "k": k})
            # exact cyclotomic condition at the trace
            assert cyclotomic(k, t - 1) % r == 0, (p, b, r, t, k)
            assert cyclotomic(k, p) % r == 0
            k_counter[k] += 1
            if k <= 12:
                small_k[k] += 1
            prime_order.append((p, b, r, t, k))
            if is_pseudo:
                pseudo.append({"p": p, "c": c, "b": b, "r": r, "t": t, "k": k})
    result = {
        "ok": True,
        "limit": LIMIT,
        "primes_p_eq_1_mod_3": checked_primes,
        "twist_classes_counted": twist_classes,
        "prime_order_curves": len(prime_order),
        "anomalous_r_eq_p_excluded": anomalous,
        "k_equals_1_or_2": k_counter.get(1, 0) + k_counter.get(2, 0),
        "small_p_exceptions": small_exceptions,
        "small_k_distribution": {str(k): small_k[k] for k in sorted(small_k)},
        "min_k": min(k_counter),
        "pseudo_mersenne_prime_order": pseudo,
        "examples_small_k": [
            {"p": p, "b": b, "r": r, "t": t, "k": k}
            for (p, b, r, t, k) in prime_order if k <= 6
        ][:20],
    }
    print(json.dumps(result, indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
