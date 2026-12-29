#!/usr/bin/env python3
"""T-10178: Pseudo-Mersenne prime-order census up to 5000"""
import sympy as sp
import math

def legendre_symbol(a, p):
    ls = pow(a, (p - 1) // 2, p)
    if ls == p - 1:
        return -1
    return ls

def count_points(p, b):
    s = 0
    for x in range(p):
        val = (pow(x, 3, p) + b) % p
        if val == 0:
            s += 0
        else:
            s += legendre_symbol(val, p)
    return 1 + p + s

def find_primitive_root(p):
    if p == 2:
        return 1
    phi = p - 1
    factors = set()
    n = phi
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors.add(d)
            n //= d
        d += 1
    if n > 1:
        factors.add(n)
    for g in range(2, p):
        ok = True
        for q in factors:
            if pow(g, phi // q, p) == 1:
                ok = False
                break
        if ok:
            return g
    return None

def find_six_coset_representatives(p):
    g = find_primitive_root(p)
    return [pow(g, i, p) for i in range(6)]

def multiplicative_order(a, n):
    if sp.gcd(a, n) != 1:
        return None
    result = 1
    pow_a = a % n
    while pow_a != 1:
        pow_a = (pow_a * a) % n
        result += 1
        if result > n:
            return None
    return result

valid_primes = []
for p in range(7, 5001):
    if p % 3 != 1:
        continue
    if not sp.isprime(p):
        continue
    bl = p.bit_length()
    c = (1 << bl) - p
    if 1 <= c <= 64:
        valid_primes.append((p, c, bl))

results = []
for p, c, m in valid_primes:
    reps = find_six_coset_representatives(p)
    for b in reps:
        r = count_points(p, b)
        if r <= 3 or r == p or not sp.isprime(r):
            continue
        if sp.gcd(p, r) != 1:
            continue
        k = multiplicative_order(p, r)
        if k is None:
            continue
        t = p + 1 - r
        results.append((p, c, b, r, t, k))

results.sort(key=lambda x: (x[0], x[2]))
for r in results:
    print(r)
print('{"ok":true}')
