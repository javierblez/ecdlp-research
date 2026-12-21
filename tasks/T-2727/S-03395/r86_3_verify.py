#!/usr/bin/env python3
"""R86.3 verifier: Real j=0 CM curves y^2 = x^3 + b over pseudo-Mersenne primes p = 2^k - c (p = 1 mod 3):
verify phi(x,y)=(beta*x,y) satisfies phi(P)=[lambda]P and GLV decomposition k*P = k1*P + k2*phi(P)
across 12 certified prime-order j=0 curves."""
import json, math, random

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p):
    if k < 0:
        P = None if P is None else (P[0], (-P[1]) % p)
        k = -k
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R

def find_cube_root_unity(p):
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1 and (b * b + b + 1) % p == 0:
            return b
    raise RuntimeError("no beta")

def find_j0_curves(count=12):
    curves = []
    # Pseudo-Mersenne primes p = 2^k - c with p = 1 mod 3
    for k in range(13, 22):
        for c in range(1, 500):
            p = (1 << k) - c
            if p % 3 != 1 or not is_prime(p):
                continue
            beta = find_cube_root_unity(p)
            for b in range(1, 40):
                # Find point
                P = None
                for x in range(1, 60):
                    rhs = (x * x * x + b) % p
                    if pow(rhs, (p - 1) // 2, p) == 1:
                        # Tonelli-Shanks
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
                        if (y * y) % p == rhs:
                            P = (x, y); break
                if P is None: continue
                # BSGS for order
                w = int(2 * math.isqrt(p)) + 2
                m = int(math.isqrt(2 * w)) + 2
                baby = {}
                cur = None
                for j in range(m):
                    baby[cur] = j
                    cur = ec_add(cur, P, p)
                mP = cur
                base = p + 1 - w
                G = ec_mul(base, P, p)
                order = None
                for i in range((2 * w) // m + 3):
                    if G in baby:
                        cand = base + i * m - baby[G]
                        if cand > 0 and ec_mul(cand, P, p) is None:
                            order = cand; break
                    G = ec_add(G, mP, p)
                if order and is_prime(order) and order % 3 == 1:
                    # Find lambda such that phi(P) = [lambda]P
                    phiP = ((beta * P[0]) % p, P[1])
                    lam = find_cube_root_unity(order)
                    if ec_mul(lam, P, p) != phiP:
                        lam = (-lam - 1) % order
                    assert ec_mul(lam, P, p) == phiP
                    curves.append((p, c, b, beta, order, lam, P))
                    if len(curves) >= count:
                        return curves
                    break
    return curves

def glv_decompose(k, r, lam):
    s0, s1 = r, lam
    t0, t1 = 0, 1
    lim = math.isqrt(r)
    while s1 > lim:
        q = s0 // s1
        s0, s1 = s1, s0 - q * s1
        t0, t1 = t1, t0 - q * t1
    v1 = (s1, -t1)
    q = s0 // s1
    c1 = (s0, -t0); c2 = (s0 - q * s1, -(t0 - q * t1))
    v2 = c1 if (c1[0]**2 + c1[1]**2) <= (c2[0]**2 + c2[1]**2) else c2
    det = v1[0] * v2[1] - v1[1] * v2[0]
    a1 = round(v2[1] * k / det); a2 = round(-v1[1] * k / det)
    return k - a1 * v1[0] - a2 * v2[0], -a1 * v1[1] - a2 * v2[1]

def main():
    curves = find_j0_curves(12)
    assert len(curves) == 12
    rng = random.Random(8603)
    verified = 0
    max_ratio = 0.0
    for p, c, b, beta, r, lam, P in curves:
        phiP = ((beta * P[0]) % p, P[1])
        sr = math.sqrt(r)
        for _ in range(25):
            k = rng.randrange(2, r - 1)
            k1, k2 = glv_decompose(k, r, lam)
            lhs = ec_mul(k, P, p)
            rhs = ec_add(ec_mul(k1, P, p), ec_mul(k2, phiP, p), p)
            assert lhs == rhs
            max_ratio = max(max_ratio, max(abs(k1), abs(k2)) / sr)
            verified += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "step": "R86.3", "j0_curves_certified": len(curves), "glv_mul_verified": verified,
        "max_component_over_sqrt_r": round(max_ratio, 6), "no_sub_sqrt_claim": True
    }))

if __name__ == "__main__":
    main()
