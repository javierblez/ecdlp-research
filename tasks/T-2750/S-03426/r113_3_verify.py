#!/usr/bin/env python3
"""T-2750 (MOV-Embed.3) pure-Python stdlib verifier: Empirical embedding-degree census
ord_r(p) across 30 certified random prime-order curves (14-18 bits)."""
import json, math, time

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

def mult_order(p, r):
    # Exact ord_r(p) by factoring r - 1
    n = r - 1
    rem = n
    facs = []
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            facs.append(d)
            while rem % d == 0: rem //= d
        d += 1
    if rem > 1: facs.append(rem)
    k = n
    for q in facs:
        while k % q == 0 and pow(p, k // q, r) == 1:
            k //= q
    assert pow(p, k, r) == 1
    return k

def main():
    t0 = time.time()
    curves = []
    for p in range(16387, 35000, 4):
        if not is_prime(p): continue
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
            if order and is_prime(order) and order != p:
                k = mult_order(p, order)
                curves.append((p, order, k, k / (order - 1)))
                if len(curves) >= 30:
                    break
                break
        if len(curves) >= 30:
            break
    assert len(curves) == 30
    ratios = sorted(c[3] for c in curves)
    med_ratio = 0.5 * (ratios[14] + ratios[15])
    small_k = sum(1 for c in curves if c[2] <= 12)
    min_k = min(c[2] for c in curves)
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "task": "T-2750",
        "curves_certified": len(curves),
        "median_k_over_r_minus_1": round(med_ratio, 4),
        "min_embedding_degree": min_k,
        "curves_with_k_le_12": small_k,
        "elapsed_sec": round(time.time() - t0, 2),
        "no_sub_sqrt_claim": True,
    }))

if __name__ == "__main__":
    main()
