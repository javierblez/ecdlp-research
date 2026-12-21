#!/usr/bin/env python3
"""
T-2751: Embedding-degree lower tail on random prime-order curves:
Certify 60 random prime-order short Weierstrass curves E/F_p (15 each at 16, 18, 20, 22 bits),
compute exact embedding degree k = ord_r(p) via factorization of r - 1, and test whether
>= 80% satisfy k >= (r-1)/10 (Wilson 95% CI lower > 0.65) and 0/60 have k <= 20.
100% pure-Python stdlib verifier (< 30s).
"""
import json, math, time

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    if n % 3 == 0: return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0: return False
        d += 6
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
    n = r - 1; rem = n; facs = []; d = 2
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

def wilson_ci_95(k, n):
    z = 1.959963984540054
    p = k / n
    den = 1.0 + z * z / n
    cen = (p + z * z / (2 * n)) / den
    hw = (z / den) * math.sqrt(p * (1.0 - p) / n + z * z / (4 * n * n))
    return (max(0.0, cen - hw), min(1.0, cen + hw))

def main():
    t0 = time.time()
    curves = []
    by_bits = {}
    for bits in [16, 18, 20, 22]:
        found = []
        p = (1 << (bits - 1)) + 3
        while len(found) < 15:
            if p % 4 == 3 and is_prime(p):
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
                        found.append((p, order, k, k / (order - 1)))
                        break
            p += 4
        curves.extend(found)
        ge10 = sum(1 for c in found if c[2] * 10 >= (c[1] - 1))
        ratios = sorted(c[3] for c in found)
        by_bits[f"{bits}b"] = {
            "n": len(found),
            "ge_tenth_count": ge10,
            "median_ratio": round(ratios[len(ratios) // 2], 4),
            "min_k": min(c[2] for c in found),
        }

    assert len(curves) == 60
    ge_tenth = sum(1 for c in curves if c[2] * 10 >= (c[1] - 1))
    le_20 = sum(1 for c in curves if c[2] <= 20)
    frac = ge_tenth / 60.0
    ci_lo, ci_hi = wilson_ci_95(ge_tenth, 60)

    if frac >= 0.80 and ci_lo > 0.65 and le_20 == 0:
        verdict = "supports"
    elif frac < 0.60 or le_20 >= 3:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "task": "T-2751",
        "no_sub_sqrt_claim": True,
        "verdict": verdict,
        "curves_certified": 60,
        "ge_tenth_count": ge_tenth,
        "ge_tenth_frac": round(frac, 4),
        "wilson_95_ci": [round(ci_lo, 4), round(ci_hi, 4)],
        "k_le_20_count": le_20,
        "min_embedding_degree": min(c[2] for c in curves),
        "by_bits": by_bits,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    print("ECDLP_RESULT_JSON=" + json.dumps(out))

if __name__ == "__main__":
    main()
