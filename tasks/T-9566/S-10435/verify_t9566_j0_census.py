#!/usr/bin/env python3
"""Deterministic pure-stdlib census for T-9566 (R978 branch 1).

Enumerates j=0 curves E_b: y^2 = x^3 + b over F_p for every prime p < 1200
with p == 1 (mod 3) and every b in F_p^*.  For p == 1 (mod 3) the six
sextic-twist classes of F_p^*/(F_p^*)^6 carry the six possible traces, so we
count one representative per class and use the class of b to inherit the order.
Reports zero embedding-degree-3 instances (r | p^2+p+1 and r not | p-1) and
analyzes the m=1 and m=3 Diophantine contradictions.  Seed is fixed.
"""
import json, random, sys

def isprime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True

SEED = 9566
random.seed(SEED)

LIM = 1200

def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i*i:n+1:i] = b'\x00' * (((n - i*i) // i) + 1)
    return [i for i in range(n + 1) if sieve[i]]

def count_points(p, b):
    """#E_b(F_p) for y^2 = x^3 + b, including point at infinity."""
    total = 1
    for x in range(p):
        rhs = (x*x*x + b) % p
        if rhs == 0:
            total += 1
        else:
            ls = pow(rhs, (p - 1) // 2, p)
            if ls == 1:
                total += 2
    return total

def primitive_root(p):
    if p == 2:
        return 1
    phi = p - 1
    factors = []
    n = phi
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.append(n)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in factors):
            return g
    return None

def main():
    total_curves = 0
    prime_order_curves = 0
    instances = []
    per_p = []
    for p in primes_upto(LIM - 1):
        if p % 3 != 1:
            continue
        g = primitive_root(p)
        # six sextic-twist representatives and their point counts
        counts = []
        for j in range(6):
            b = pow(g, j, p)
            counts.append(count_points(p, b))
        # map sextic character value -> class index
        char_to_j = {}
        for j in range(6):
            char_to_j[pow(g, j * ((p - 1) // 6), p)] = j
        prime_orders = set()
        for b in range(1, p):
            total_curves += 1
            ch = pow(b, (p - 1) // 6, p)
            j = char_to_j[ch]
            r = counts[j]
            prime_orders.add(r)
            if isprime(r):
                prime_order_curves += 1
                if (p * p + p + 1) % r == 0 and (p - 1) % r != 0:
                    instances.append((p, b, r))
        per_p.append((p, len(prime_orders), len(instances)))
        for j in range(6):
            print(f"  per-curve p={p} b={pow(g, j, p)} order={counts[j]} prime={isprime(counts[j])}")
    # m = 1: t^2 - t + 1 = r = p + 1 - t  =>  t^2 = p, impossible for prime p >= 121
    m1 = "impossible: t^2 - t + 1 = p + 1 - t gives p = t^2, not prime for t >= 11"
    # m = 3: t^2 - t + 1 = 3r = 3(p+1-t) => (t+1)^2 = 3(p+1) => p+1 = 3w^2
    #        => p = 3w^2 - 1 == 2 (mod 3), contradicting p == 1 (mod 3)
    m3 = "impossible: (t+1)^2 = 3(p+1) forces p+1 = 3w^2, so p = 3w^2 - 1 == 2 (mod 3), contradicting p == 1 (mod 3)"
    result = {
        "ok": len(instances) == 0,
        "seed": SEED,
        "limit": LIM,
        "total_j0_curves": total_curves,
        "prime_order_curves": prime_order_curves,
        "embedding_degree_3_instances": len(instances),
        "instance_examples": instances[:10],
        "m1_analysis": m1,
        "m3_analysis": m3,
        "per_p_counts": per_p,
    }
    print("per-p (p, distinct_prime_orders, cumulative_instances):")
    for p, nop, ni in per_p:
        print(f"  p={p}: distinct_prime_orders={nop}, cumulative_instances={ni}")
    print(f"total j=0 curves: {total_curves}; prime-order curves: {prime_order_curves}")
    print(f"embedding-degree-3 instances: {len(instances)}")
    print(f"m=1: {m1}")
    print(f"m=3: {m3}")
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))

if __name__ == "__main__":
    main()
