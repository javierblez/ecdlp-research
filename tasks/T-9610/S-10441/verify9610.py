"""Independent spot-check of R1078.H3 over many finite fields.

For each prime p > 3 and random (a, b, x) with a y satisfying y^2 = x^3+a*x+b and
2*y != 0, verify the exact identity
    x(2P) - x(P) = -psi_3(x) / (4*y^2)
with the tasked affine doubling formulas, using only Python integers and modular
inverse. Pure stdlib, no dependencies.
"""
import json
import random

random.seed(9610)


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


def verify(p, trials=400):
    checked = 0
    violations = 0
    for _ in range(trials):
        a = random.randrange(p)
        b = random.randrange(p)
        if (4 * a ** 3 + 27 * b ** 2) % p == 0:
            continue
        x = random.randrange(p)
        rhs = (x ** 3 + a * x + b) % p
        # find a y with y^2 = rhs (quadratic residues only)
        if rhs == 0:
            ys = [0]
        elif pow(rhs, (p - 1) // 2, p) != 1:
            continue
        else:
            # brute-force square root is fine for p < 100000
            ys = [y for y in range(p) if y * y % p == rhs]
            if not ys:
                continue
        for y in ys:
            if (2 * y) % p == 0:
                continue
            lam = (3 * x * x + a) * pow(2 * y, -1, p) % p
            x2 = (lam * lam - 2 * x) % p
            psi3 = (3 * x ** 4 + 6 * a * x * x + 12 * b * x - a * a) % p
            lhs = (x2 - x) % p
            rhs_val = (-psi3 * pow(4 * y * y, -1, p)) % p
            checked += 1
            if lhs != rhs_val:
                violations += 1
    return checked, violations


checked_total = 0
violations_total = 0
fields = 0
for p in range(5, 2000):
    if not is_prime(p):
        continue
    fields += 1
    c, v = verify(p, trials=150)
    checked_total += c
    violations_total += v

print(json.dumps({
    "ok": violations_total == 0 and checked_total > 40000,
    "fields": fields,
    "checked": checked_total,
    "violations": violations_total,
}))