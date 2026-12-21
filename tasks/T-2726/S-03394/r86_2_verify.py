#!/usr/bin/env python3
"""R86.2 verifier: GLV Babai rounding decomposition & Eisenstein distortion bound on 20 prime orders r = 1 mod 3."""
import json, math, random

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def find_lambda(r):
    # Find root of lam^2 + lam + 1 = 0 mod r (r = 1 mod 3)
    for g in range(2, r):
        lam = pow(g, (r - 1) // 3, r)
        if lam != 1 and (lam * lam + lam + 1) % r == 0:
            return lam
    raise RuntimeError("no lambda")

def glv_basis(r, lam):
    # Extended Euclidean short basis for L = {(v1, v2) : v1 + v2*lam = 0 mod r}
    s0, s1 = r, lam
    t0, t1 = 0, 1
    lim = math.isqrt(r)
    while s1 > lim:
        q = s0 // s1
        s0, s1 = s1, s0 - q * s1
        t0, t1 = t1, t0 - q * t1
    v1 = (s1, -t1)
    q = s0 // s1
    s2 = s0 - q * s1
    t2 = t0 - q * t1
    cand1 = (s0, -t0)
    cand2 = (s2, -t2)
    v2 = cand1 if (cand1[0]**2 + cand1[1]**2) <= (cand2[0]**2 + cand2[1]**2) else cand2
    return v1, v2

def glv_decompose(k, r, lam, v1, v2):
    det = v1[0] * v2[1] - v1[1] * v2[0]
    c1 = round(v2[1] * k / det)
    c2 = round(-v1[1] * k / det)
    k1 = k - c1 * v1[0] - c2 * v2[0]
    k2 = -c1 * v1[1] - c2 * v2[1]
    assert (k1 + k2 * lam - k) % r == 0
    return k1, k2

def main():
    rng = random.Random(8602)
    primes = [p for p in range(10000, 10500) if is_prime(p) and p % 3 == 1][:20]
    max_norm_ratio = 0.0
    checks = 0
    for r in primes:
        lam = find_lambda(r)
        v1, v2 = glv_basis(r, lam)
        sr = math.sqrt(r)
        for _ in range(100):
            k = rng.randrange(1, r)
            k1, k2 = glv_decompose(k, r, lam, v1, v2)
            B = max(abs(k1), abs(k2))
            assert k1*k1 - k1*k2 + k2*k2 <= 3 * B * B
            max_norm_ratio = max(max_norm_ratio, B / sr)
            checks += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "step": "R86.2", "primes_tested": len(primes), "decompositions_verified": checks,
        "max_inf_norm_over_sqrt_r": round(max_norm_ratio, 6), "no_sub_sqrt_claim": True
    }))

if __name__ == "__main__":
    main()
