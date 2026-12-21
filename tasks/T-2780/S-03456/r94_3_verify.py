#!/usr/bin/env python3
"""T-2780 (GLV-NAF.3) pure-Python stdlib verifier: GLV Shamir's trick + NAF scalar multiplication
vs standard binary double-and-add across 12 certified prime-order j=0 curves (100% point equality)."""
import json, math, random, time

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

def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)

def binary_mul_count(k, P, p):
    R = None; ops = 0
    for bit in bin(k)[2:]:
        if R is not None:
            R = ec_add(R, R, p); ops += 1
        if bit == '1':
            R = ec_add(R, P, p); ops += 1
    return R, ops

def to_naf(k):
    sign = 1
    if k < 0: sign = -1; k = -k
    ds = []
    while k > 0:
        if k & 1:
            d = 2 - (k % 4)
            k -= d
        else:
            d = 0
        ds.append(sign * d)
        k >>= 1
    return ds

def glv_shamir_naf_count(k1, k2, P, phiP, p):
    d1 = to_naf(k1); d2 = to_naf(k2)
    L = max(len(d1), len(d2))
    d1 += [0] * (L - len(d1))
    d2 += [0] * (L - len(d2))
    # Precompute P+phiP and P-phiP (2 adds)
    PpQ = ec_add(P, phiP, p)
    PmQ = ec_add(P, ec_neg(phiP, p), p)
    ops = 2
    R = None
    for i in range(L - 1, -1, -1):
        if R is not None:
            R = ec_add(R, R, p); ops += 1
        a, b = d1[i], d2[i]
        if a == 0 and b == 0: continue
        if a == 1 and b == 0: T = P
        elif a == -1 and b == 0: T = ec_neg(P, p)
        elif a == 0 and b == 1: T = phiP
        elif a == 0 and b == -1: T = ec_neg(phiP, p)
        elif a == 1 and b == 1: T = PpQ
        elif a == -1 and b == -1: T = ec_neg(PpQ, p)
        elif a == 1 and b == -1: T = PmQ
        else: T = ec_neg(PmQ, p)
        R = ec_add(R, T, p); ops += 1
    return R, ops

def find_cube_root(p):
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1 and (b * b + b + 1) % p == 0:
            return b
    raise RuntimeError("no beta")

def glv_decompose(k, r, lam):
    s0, s1 = r, lam; t0, t1 = 0, 1; lim = math.isqrt(r)
    while s1 > lim:
        q = s0 // s1
        s0, s1 = s1, s0 - q * s1
        t0, t1 = t1, t0 - q * t1
    v1 = (s1, -t1); q = s0 // s1
    c1 = (s0, -t0); c2 = (s0 - q * s1, -(t0 - q * t1))
    v2 = c1 if (c1[0]**2 + c1[1]**2) <= (c2[0]**2 + c2[1]**2) else c2
    det = v1[0] * v2[1] - v1[1] * v2[0]
    a1 = round(v2[1] * k / det); a2 = round(-v1[1] * k / det)
    return k - a1 * v1[0] - a2 * v2[0], -a1 * v1[1] - a2 * v2[1]

def main():
    t0 = time.time()
    rng = random.Random(2780)
    curves = []
    for k in range(14, 21):
        for c in range(1, 300):
            p = (1 << k) - c
            if p % 3 != 1 or p % 4 != 3 or not is_prime(p): continue
            beta = find_cube_root(p)
            for b in range(1, 30):
                P = None
                for x in range(1, 50):
                    rhs = (x**3 + b) % p
                    if pow(rhs, (p - 1) // 2, p) == 1:
                        y = pow(rhs, (p + 1) // 4, p)
                        if (y * y) % p == rhs:
                            P = (x, y); break
                if P is None: continue
                w = int(2 * math.isqrt(p)) + 2; m = int(math.isqrt(2 * w)) + 2
                baby = {}; cur = None
                for j in range(m): baby[cur] = j; cur = ec_add(cur, P, p)
                mP = cur; base = p + 1 - w
                G, _ = binary_mul_count(base, P, p)
                order = None
                for i in range((2 * w) // m + 3):
                    if G in baby:
                        cand = base + i * m - baby[G]
                        if cand > 0 and binary_mul_count(cand, P, p)[0] is None:
                            order = cand; break
                    G = ec_add(G, mP, p)
                if order and is_prime(order) and order % 3 == 1:
                    phiP = ((beta * P[0]) % p, P[1])
                    lam = find_cube_root(order)
                    if binary_mul_count(lam, P, p)[0] != phiP:
                        lam = (-lam - 1) % order
                    assert binary_mul_count(lam, P, p)[0] == phiP
                    curves.append((p, b, beta, order, lam, P, phiP))
                    break
            if len(curves) >= 12: break
        if len(curves) >= 12: break
    assert len(curves) == 12
    tot_bin = 0; tot_glv = 0; verified = 0
    for p, b, beta, r, lam, P, phiP in curves:
        for _ in range(25):
            k = rng.randrange(2, r - 1)
            k1, k2 = glv_decompose(k, r, lam)
            R_bin, op_bin = binary_mul_count(k, P, p)
            R_glv, op_glv = glv_shamir_naf_count(k1, k2, P, phiP, p)
            assert R_bin == R_glv
            tot_bin += op_bin; tot_glv += op_glv; verified += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "task": "T-2780",
        "j0_curves_certified": len(curves),
        "scalar_muls_verified": verified,
        "mean_ops_binary": round(tot_bin / verified, 2),
        "mean_ops_glv_shamir_naf": round(tot_glv / verified, 2),
        "glv_over_binary_ops_ratio": round(tot_glv / tot_bin, 4),
        "elapsed_sec": round(time.time() - t0, 2),
        "no_sub_sqrt_claim": True,
    }))

if __name__ == "__main__":
    main()
