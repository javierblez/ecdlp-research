#!/usr/bin/env python3
"""Verify exact quadratic-extension Frobenius trace t_2 = t^2 - 2*p against direct F_{p^2} point counts on j=0 curves."""
def count_fp(p, b):
    cnt = 1
    for x in range(p):
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

def count_fp2(p, b):
    # F_{p^2} = F_p[u]/(u^2 - nr) where nr is a quadratic non-residue
    nr = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1)
    # Count solutions to (y0 + y1*u)^2 = (x0 + x1*u)^3 + b in F_{p^2}
    # Use norm: alpha = a0 + a1*u is a square in F_{p^2} iff N(alpha) = a0^2 - nr*a1^2 is a square in F_p
    qr = set(pow(z, 2, p) for z in range(1, p))
    cnt = 1
    for x0 in range(p):
        for x1 in range(p):
            # (x0 + x1*u)^3 = (x0^3 + 3*x0*x1^2*nr) + (3*x0^2*x1 + x1^3*nr)*u
            a0 = (x0 * x0 * x0 + 3 * x0 * x1 * x1 * nr + b) % p
            a1 = (3 * x0 * x0 * x1 + x1 * x1 * x1 * nr) % p
            if a0 == 0 and a1 == 0:
                cnt += 1
            else:
                norm = (a0 * a0 - nr * a1 * a1) % p
                if norm in qr:
                    cnt += 2
    return cnt

primes = [13, 19, 31, 37, 43, 61]
for p in primes:
    N1 = count_fp(p, 7)
    t = p + 1 - N1
    t2 = t * t - 2 * p
    N2_formula = p * p + 1 - t2
    N2_exact = count_fp2(p, 7)
    assert N2_exact == N2_formula, f"p={p}: exact={N2_exact} != formula={N2_formula}"
    assert N2_exact == (p + 1 - t) * (p + 1 + t)
print(f"PASS: Direct F_{{p^2}} point counts match t_2 = t^2 - 2*p and #E(F_p)*#E'(F_p) across {len(primes)}/{len(primes)} primes")
