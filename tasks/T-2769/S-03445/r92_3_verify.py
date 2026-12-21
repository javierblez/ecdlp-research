#!/usr/bin/env python3
"""T-2769 (J0-Proj.3) pure-Python stdlib verifier: Inversion-free Jacobian a=0 doubling (3M+4S)
vs affine doubling across 10 pseudo-Mersenne j=0 curves (p = 1 mod 3), certifying bit-exact agreement."""
import json, time

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def affine_dbl(P, p):
    x, y = P
    lam = (3 * x * x) * pow(2 * y, -1, p) % p
    x3 = (lam * lam - 2 * x) % p
    y3 = (lam * (x - x3) - y) % p
    return (x3, y3)

def jac_dbl_a0(P, p):
    # Standard a=0 Jacobian doubling (3M + 4S, zero inversions):
    # A = X1^2, B = Y1^2, C = B^2, D = 2*((X1+B)^2 - A - C), E = 3*A, F = E^2
    # X3 = F - 2*D, Y3 = E*(D - X3) - 8*C, Z3 = 2*Y1*Z1
    X1, Y1, Z1 = P
    A = (X1 * X1) % p
    B = (Y1 * Y1) % p
    C = (B * B) % p
    D = (2 * ((X1 + B) * (X1 + B) - A - C)) % p
    E = (3 * A) % p
    F = (E * E) % p
    X3 = (F - 2 * D) % p
    Y3 = (E * (D - X3) - 8 * C) % p
    Z3 = (2 * Y1 * Z1) % p
    return (X3, Y3, Z3)

def jac_to_aff(P, p):
    X, Y, Z = P
    zi = pow(Z, -1, p)
    z2 = (zi * zi) % p
    z3 = (z2 * zi) % p
    return ((X * z2) % p, (Y * z3) % p)

def main():
    t_start = time.time()
    primes = []
    for k in range(14, 22):
        for c in range(1, 200):
            p = (1 << k) - c
            if p % 3 == 1 and p % 4 == 3 and is_prime(p):
                primes.append((k, c, p))
                if len(primes) >= 10: break
        if len(primes) >= 10: break
    assert len(primes) == 10
    verified_chains = 0
    total_aff_ms = 0.0
    total_jac_ms = 0.0
    for k, c, p in primes:
        b = 7
        P = None
        for x in range(1, 100):
            rhs = (x**3 + b) % p
            if pow(rhs, (p - 1) // 2, p) == 1:
                y = pow(rhs, (p + 1) // 4, p)
                if (y * y) % p == rhs:
                    P = (x, y); break
        assert P is not None
        # Verify 20-step repeated doubling bit-exactness
        Pa = P; Pj = (P[0], P[1], 1)
        for _ in range(20):
            Pa = affine_dbl(Pa, p)
            Pj = jac_dbl_a0(Pj, p)
            assert jac_to_aff(Pj, p) == Pa
        verified_chains += 20
        # Benchmark 2,000 doublings each
        t0 = time.perf_counter()
        Q = P
        for _ in range(2000): Q = affine_dbl(Q, p)
        total_aff_ms += (time.perf_counter() - t0) * 1000
        t0 = time.perf_counter()
        Qj = (P[0], P[1], 1)
        for _ in range(2000): Qj = jac_dbl_a0(Qj, p)
        total_jac_ms += (time.perf_counter() - t0) * 1000
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "task": "T-2769",
        "j0_primes_tested": len(primes),
        "bit_exact_doublings": verified_chains,
        "total_affine_ms": round(total_aff_ms, 2),
        "total_jacobian_ms": round(total_jac_ms, 2),
        "jac_over_aff_ratio": round(total_jac_ms / total_aff_ms, 4),
        "elapsed_sec": round(time.time() - t_start, 2),
        "no_sub_sqrt_claim": True,
    }))

if __name__ == "__main__":
    main()
