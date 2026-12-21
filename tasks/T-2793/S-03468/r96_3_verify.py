#!/usr/bin/env python3
"""T-2793 (Mixed-Jac.3) pure-Python stdlib verifier: Mixed Jacobian-affine (7M+4S) vs
full Jacobian (11M+5S) addition across 10 pseudo-Mersenne j=0 curves (100% bit-exact)."""
import json, time

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def aff_add(P, Q, p):
    x1, y1 = P; x2, y2 = Q
    lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def jac_add_full(P1, P2, p):
    # Full Jacobian addition (11M + 5S)
    X1, Y1, Z1 = P1; X2, Y2, Z2 = P2
    Z1Z1 = (Z1 * Z1) % p; Z2Z2 = (Z2 * Z2) % p
    U1 = (X1 * Z2Z2) % p; U2 = (X2 * Z1Z1) % p
    S1 = (Y1 * Z2 * Z2Z2) % p; S2 = (Y2 * Z1 * Z1Z1) % p
    H = (U2 - U1) % p; I = ((2 * H) * (2 * H)) % p
    J = (H * I) % p; r = (2 * (S2 - S1)) % p
    V = (U1 * I) % p
    X3 = (r * r - J - 2 * V) % p
    Y3 = (r * (V - X3) - 2 * S1 * J) % p
    Z3 = (((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) * H) % p
    return (X3, Y3, Z3)

def jac_add_mixed(P1, P2_aff, p):
    # Mixed Jacobian-affine addition (Z2 = 1; 7M + 4S)
    X1, Y1, Z1 = P1; x2, y2 = P2_aff
    Z1Z1 = (Z1 * Z1) % p
    U2 = (x2 * Z1Z1) % p
    S2 = (y2 * Z1 * Z1Z1) % p
    H = (U2 - X1) % p
    HH = (H * H) % p
    I = (4 * HH) % p
    J = (H * I) % p
    r = (2 * (S2 - Y1)) % p
    V = (X1 * I) % p
    X3 = (r * r - J - 2 * V) % p
    Y3 = (r * (V - X3) - 2 * Y1 * J) % p
    Z3 = ((Z1 + H) * (Z1 + H) - Z1Z1 - HH) % p
    return (X3, Y3, Z3)

def jac_to_aff(P, p):
    X, Y, Z = P
    zi = pow(Z, -1, p); z2 = (zi * zi) % p; z3 = (z2 * zi) % p
    return ((X * z2) % p, (Y * z3) % p)

def main():
    t_start = time.time()
    primes = []
    for k in range(14, 22):
        for c in range(1, 200):
            p = (1 << k) - c
            if p % 3 == 1 and p % 4 == 3 and is_prime(p):
                primes.append(p)
                if len(primes) >= 10: break
        if len(primes) >= 10: break
    assert len(primes) == 10
    verified = 0; tot_full = 0.0; tot_mix = 0.0
    for p in primes:
        b = 7
        pts = []
        for x in range(1, 100):
            rhs = (x**3 + b) % p
            if pow(rhs, (p - 1) // 2, p) == 1:
                y = pow(rhs, (p + 1) // 4, p)
                if (y * y) % p == rhs:
                    pts.append((x, y))
                    if len(pts) == 2: break
        P, Q = pts[0], pts[1]
        # Scale P into non-trivial Z1 = 7 Jacobian coords
        z = 7; Pj = ((P[0]*z*z)%p, (P[1]*z*z*z)%p, z)
        Qj = ((Q[0]*11*11)%p, (Q[1]*11*11*11)%p, 11)
        R_aff = aff_add(P, Q, p)
        R_full = jac_add_full(Pj, Qj, p)
        R_mix = jac_add_mixed(Pj, Q, p)
        assert jac_to_aff(R_full, p) == R_aff and jac_to_aff(R_mix, p) == R_aff
        verified += 1
        t0 = time.perf_counter()
        cur = Pj
        for _ in range(1000): cur = jac_add_full(cur, Qj, p)
        tot_full += (time.perf_counter() - t0) * 1000
        t0 = time.perf_counter()
        cur = Pj
        for _ in range(1000): cur = jac_add_mixed(cur, Q, p)
        tot_mix += (time.perf_counter() - t0) * 1000
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "task": "T-2793",
        "j0_curves_tested": len(primes),
        "bit_exact_verified": verified,
        "total_full_ms": round(tot_full, 2),
        "total_mixed_ms": round(tot_mix, 2),
        "mixed_over_full_ratio": round(tot_mix / tot_full, 4),
        "elapsed_sec": round(time.time() - t_start, 2),
        "no_sub_sqrt_claim": True,
    }))

if __name__ == "__main__":
    main()
