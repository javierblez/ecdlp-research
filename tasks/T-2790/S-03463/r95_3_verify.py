#!/usr/bin/env python3
"""R95.3 pure-Python stdlib verifier: Z[omega] Euclidean GCD splitting 20 primes r = 1 mod 3
into prime Eisenstein elements pi = a + b*omega with N(pi) = a^2 - a*b + b^2 = r."""
import json

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5)+1):
        if n % d == 0: return False
    return True

def eisen_norm(a, b): return a*a - a*b + b*b

def eisen_mul(x, y):
    a, b = x; c, d = y
    return (a*c - b*d, a*d + b*c - b*d)

def eisen_rem(x, y):
    # Divide x = a+b*w by y = c+d*w in Q[w]: x * conj(y) / N(y), where conj(c+d*w) = (c-d) - d*w
    c, d = y
    ny = eisen_norm(c, d)
    num = eisen_mul(x, (c - d, -d))
    q1 = round(num[0] / ny); q2 = round(num[1] / ny)
    prod = eisen_mul((q1, q2), y)
    return (x[0] - prod[0], x[1] - prod[1])

def eisen_gcd(x, y):
    while y != (0, 0):
        x, y = y, eisen_rem(x, y)
    return x

def main():
    primes = [p for p in range(1000, 1600) if is_prime(p) and p % 3 == 1][:20]
    for r in primes:
        # Find lam with lam^2 + lam + 1 = 0 mod r; then gcd(r, lam - w) in Z[w] has norm r!
        lam = next(pow(g, (r - 1) // 3, r) for g in range(2, r) if pow(g, (r - 1) // 3, r) != 1)
        pi = eisen_gcd((r, 0), (lam, -1))
        assert eisen_norm(pi[0], pi[1]) == r
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R95.3", "primes_split_in_Z_omega": len(primes), "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
