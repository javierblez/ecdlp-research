#!/usr/bin/env python3
"""R110.3 pure-Python stdlib verifier: Exact Semaev S_3 vanishing on 12 certified prime-order
elliptic curves and empirical factor-base smoothness density for B = floor(p^(1/2)) vs floor(p^(1/3))."""
import json, math, random, time

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def ec_add(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, a, p):
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R

def semaev_s3(a, b, x1, x2, x3, p):
    t1 = ((x1 - x2) ** 2) * (x3 ** 2)
    t2 = -2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3
    t3 = ((x1 * x2 - a) ** 2) - 4 * b * (x1 + x2)
    return (t1 + t2 + t3) % p

def find_prime_order_curves(count=12):
    curves = []
    for p in range(4003, 9000, 2):
        if p % 4 != 3 or not is_prime(p): continue
        a = 1
        for b in range(1, 30):
            if (4 * a**3 + 27 * b**2) % p == 0: continue
            P = None
            for x in range(1, 50):
                rhs = (x**3 + a * x + b) % p
                if pow(rhs, (p - 1) // 2, p) == 1:
                    y = pow(rhs, (p + 1) // 4, p)
                    if (y * y) % p == rhs:
                        P = (x, y); break
            if P is None: continue
            w = int(2 * math.isqrt(p)) + 2
            m = int(math.isqrt(2 * w)) + 2
            baby = {}; cur = None
            for j in range(m):
                baby[cur] = j; cur = ec_add(cur, P, a, p)
            mP = cur; base = p + 1 - w; G = ec_mul(base, P, a, p)
            order = None
            for i in range((2 * w) // m + 3):
                if G in baby:
                    cand = base + i * m - baby[G]
                    if cand > 0 and ec_mul(cand, P, a, p) is None:
                        order = cand; break
                G = ec_add(G, mP, a, p)
            if order and is_prime(order):
                curves.append((p, a, b, order, P))
                if len(curves) >= count:
                    return curves
                break
    return curves

def main():
    t0 = time.time()
    rng = random.Random(11003)
    curves = find_prime_order_curves(12)
    assert len(curves) == 12
    s3_verified = 0
    hits_half = 0
    hits_third = 0
    total_trials = 0
    for p, a, b, r, P in curves:
        B_half = math.isqrt(p)
        B_third = int(round(p ** (1.0 / 3.0)))
        for _ in range(100):
            k1 = rng.randrange(2, r - 1)
            k2 = rng.randrange(2, r - 1)
            P1 = ec_mul(k1, P, a, p)
            P2 = ec_mul(k2, P, a, p)
            if P1 is None or P2 is None or P1[0] == P2[0]:
                continue
            P3 = ec_add(P1, P2, a, p)
            if P3 is None: continue
            assert semaev_s3(a, b, P1[0], P2[0], P3[0], p) == 0
            assert semaev_s3(a, b, P2[0], P1[0], P3[0], p) == 0
            assert semaev_s3(a, b, P1[0], P3[0], P2[0], p) == 0
            s3_verified += 1
            if P3[0] < B_half: hits_half += 1
            if P3[0] < B_third: hits_third += 1
            total_trials += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "step": "R110.3",
        "curves_tested": len(curves),
        "s3_vanishing_verified": s3_verified,
        "total_trials": total_trials,
        "fb_half_hit_rate": round(hits_half / total_trials, 5),
        "fb_third_hit_rate": round(hits_third / total_trials, 5),
        "elapsed_sec": round(time.time() - t0, 2),
        "no_sub_sqrt_claim": True,
    }))

if __name__ == "__main__":
    main()
