#!/usr/bin/env python3
"""
Compute multiplicative energy E^×(X*) of nonzero x-coordinates on prime-order elliptic curves.
"""
import math
from collections import Counter
import sys

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True

def count_points(p, a, b):
    square_count = 0
    for x in range(p):
        x3_ax_b = (x**3 + a*x + b) % p
        ls = pow(x3_ax_b, (p-1)//2, p)
        if ls == p - 1:
            square_count += 0
        elif ls == 0:
            square_count += 1
        else:
            square_count += 2
    return square_count + 1

def compute_multiplicative_energy(p, a, b):
    n = count_points(p, a, b)
    if not is_prime(n):
        raise ValueError(f"Curve order {n} is not prime")
    
    xs = set()
    for x in range(p):
        x3_ax_b = (x**3 + a*x + b) % p
        ls = pow(x3_ax_b, (p-1)//2, p)
        if ls != p - 1:
            xs.add(x)
    xs.discard(0)
    xs_list = list(xs)
    xs_size = len(xs_list)
    
    r = Counter()
    for x1 in xs_list:
        for x2 in xs_list:
            u = (x1 * x2) % p
            r[u] += 1
    
    energy = sum(count**2 for u, count in r.items() if u != 0)
    expected_random = (xs_size**4) / (p - 1)
    residual = abs(energy - expected_random) / (p**2)
    
    return {
        'p': p, 'a': a, 'b': b,
        'order': n, 'xs_size': xs_size,
        'energy': energy,
        'expected_random': expected_random,
        'residual': residual
    }

curves = [
    (211, 0, 2, "j=0 curve"),
    (211, 0, 3, "j=0 curve"),
    (211, 0, 7, "j=0 curve"),
    (211, 0, 10, "j=0 curve"),
    (211, 1, 1, "j!=0 curve"),
    (211, 2, 10, "j!=0 curve"),
    (211, 3, 11, "j!=0 curve"),
    (211, 4, 1, "j!=0 curve"),
]

print("T-10142: Multiplicative energy computation")
print("=" * 60)

all_results = []
for idx, (p, a, b, desc) in enumerate(curves):
    result = compute_multiplicative_energy(p, a, b)
    all_results.append(result)
    print(f"Curve {idx+1}: p={p}, |X*|={result['xs_size']}, E^×={result['energy']}, "
          f"|X*|^4/(p-1)={result['expected_random']:.6f}, res/p²={result['residual']:.6e}")

print("=" * 60)
print("JSON_RESULT:" + str(all_results))
