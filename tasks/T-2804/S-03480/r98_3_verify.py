#!/usr/bin/env python3
"""T-2804 (Batch-Inv.3) pure-Python stdlib verifier: Batched affine addition (W=32 walkers
using Montgomery batch inversion) vs unbatched affine addition across 10 pseudo-Mersenne j=0 curves."""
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

def batch_aff_add(Ps, Qs, p):
    n = len(Ps)
    ds = [(Qs[i][0] - Ps[i][0]) % p for i in range(n)]
    pref = [0] * n
    pref[0] = ds[0]
    for i in range(1, n):
        pref[i] = (pref[i - 1] * ds[i]) % p
    inv_all = pow(pref[-1], -1, p)
    out = [None] * n
    for i in range(n - 1, -1, -1):
        di = (inv_all * pref[i - 1]) % p if i > 0 else inv_all
        inv_all = (inv_all * ds[i]) % p
        x1, y1 = Ps[i]; x2, y2 = Qs[i]
        lam = ((y2 - y1) * di) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        out[i] = (x3, y3)
    return out

def main():
    t_start = time.time()
    primes = []
    for k in range(16, 23):
        for c in range(1, 200):
            p = (1 << k) - c
            if p % 3 == 1 and p % 4 == 3 and is_prime(p):
                primes.append(p)
                if len(primes) >= 10: break
        if len(primes) >= 10: break
    assert len(primes) == 10
    W = 32
    verified = 0; tot_unb = 0.0; tot_bat = 0.0
    for p in primes:
        b = 7
        pts = []
        for x in range(1, 400):
            rhs = (x**3 + b) % p
            if pow(rhs, (p - 1) // 2, p) == 1:
                y = pow(rhs, (p + 1) // 4, p)
                if (y * y) % p == rhs:
                    pts.append((x, y))
                    if len(pts) == 2 * W: break
        Ps = pts[:W]; Qs = pts[W:]
        ref = [aff_add(Ps[i], Qs[i], p) for i in range(W)]
        bat = batch_aff_add(Ps, Qs, p)
        assert ref == bat
        verified += W
        t0 = time.perf_counter()
        for _ in range(50):
            _ = [aff_add(Ps[i], Qs[i], p) for i in range(W)]
        tot_unb += (time.perf_counter() - t0) * 1000
        t0 = time.perf_counter()
        for _ in range(50):
            _ = batch_aff_add(Ps, Qs, p)
        tot_bat += (time.perf_counter() - t0) * 1000
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "task": "T-2804",
        "j0_curves_tested": len(primes),
        "batch_width_W": W,
        "bit_exact_additions": verified,
        "total_unbatched_ms": round(tot_unb, 2),
        "total_batched_ms": round(tot_bat, 2),
        "batched_over_unbatched_ratio": round(tot_bat / tot_unb, 4),
        "elapsed_sec": round(time.time() - t_start, 2),
        "no_sub_sqrt_claim": True,
    }))

if __name__ == "__main__":
    main()
