#!/usr/bin/env python3
"""R93.3 pure-Python stdlib verifier: Full G_6 orbit-partition census across 12 certified
prime-order j=0 curves (p = 2^k - c, p = 1 mod 3), verifying 100% of non-identity points have orbit size 6."""
import json, math, time

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def main():
    t0 = time.time()
    curves = []
    for p in range(1009, 4000, 6):
        if not is_prime(p): continue
        beta = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
        for b in range(1, 20):
            pts = []
            for x in range(p):
                rhs = (x * x * x + b) % p
                if rhs == 0:
                    pts.append((x, 0))
                elif pow(rhs, (p - 1) // 2, p) == 1:
                    # Tonelli-Shanks or direct for small p
                    if p % 4 == 3:
                        y = pow(rhs, (p + 1) // 4, p)
                    else:
                        q = p - 1; s = 0
                        while q % 2 == 0: q //= 2; s += 1
                        z = 2
                        while pow(z, (p - 1) // 2, p) != p - 1: z += 1
                        m = s; cc = pow(z, q, p); t = pow(rhs, q, p); R = pow(rhs, (q + 1) // 2, p)
                        while t != 1:
                            i = 1; tmp = (t * t) % p
                            while tmp != 1: tmp = (tmp * tmp) % p; i += 1
                            bb = pow(cc, 1 << (m - i - 1), p)
                            m = i; cc = (bb * bb) % p; t = (t * cc) % p; R = (R * bb) % p
                        y = R
                    pts.append((x, y)); pts.append((x, p - y))
            r = len(pts) + 1
            if is_prime(r) and r > 3:
                assert (r - 1) % 6 == 0
                # Verify EVERY single non-identity point has exact G_6 orbit size 6
                seen = set()
                n_orbits = 0
                for x, y in pts:
                    if (x, y) in seen: continue
                    orb = {
                        (x, y), ((beta * x) % p, y), ((beta * beta * x) % p, y),
                        (x, (-y) % p), ((beta * x) % p, (-y) % p), ((beta * beta * x) % p, (-y) % p),
                    }
                    assert len(orb) == 6
                    seen.update(orb)
                    n_orbits += 1
                assert n_orbits == (r - 1) // 6 and len(seen) == r - 1
                curves.append((p, b, r, n_orbits))
                break
        if len(curves) >= 12:
            break
    assert len(curves) == 12
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "step": "R93.3",
        "j0_prime_order_curves": len(curves),
        "total_orbits_certified": sum(c[3] for c in curves),
        "all_non_identity_orbit_size_6": True,
        "elapsed_sec": round(time.time() - t0, 2),
        "no_sub_sqrt_claim": True,
    }))

if __name__ == "__main__":
    main()
