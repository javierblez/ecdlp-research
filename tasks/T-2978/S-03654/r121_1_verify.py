#!/usr/bin/env python3
import random

# Real Miller's loop Tate pairing on supersingular j=0 curve E : y^2 = x^3 + 1 over F_{p^2} (p = 2 mod 3)
# Here #E(F_p) = p + 1, embedding degree k = 2, distortion map phi(x, y) = (w*x, y) where w in F_{p^2} satisfies w^2 + w + 1 = 0!
# F_{p^2} = F_p[i] / (i^2 + 1) for p = 3 mod 4 (so p = 11 mod 12!)

def fp2_add(a, b, p): return ((a[0]+b[0])%p, (a[1]+b[1])%p)
def fp2_sub(a, b, p): return ((a[0]-b[0])%p, (a[1]-b[1])%p)
def fp2_mul(a, b, p): return ((a[0]*b[0] - a[1]*b[1])%p, (a[0]*b[1] + a[1]*b[0])%p)
def fp2_inv(a, p):
    den = (a[0]*a[0] + a[1]*a[1]) % p
    inv = pow(den, p - 2, p)
    return ((a[0]*inv)%p, (-a[1]*inv)%p)
def fp2_div(a, b, p): return fp2_mul(a, fp2_inv(b, p), p)
def fp2_pow(a, e, p):
    R = (1, 0); B = a
    while e > 0:
        if e & 1: R = fp2_mul(R, B, p)
        B = fp2_mul(B, B, p)
        e >>= 1
    return R

def ec_add(A, B, p):
    if A is None: return B
    if B is None: return A
    x1, y1 = A; x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3*x1*x1) * pow(2*y1, p-2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p-2, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1 - x3) - y1) % p)

def ec_mul(k, A, p):
    R = None
    while k > 0:
        if k & 1: R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R

def line_eval(T, Q, P_fp2, p):
    # Evaluate chord/tangent through T, Q (on E(F_p)) at P_fp2 = (px, py) in E(F_{p^2})
    px, py = P_fp2
    x1, y1 = (T[0], 0), (T[1], 0)
    if T == Q:
        if T[1] == 0:
            return fp2_sub(px, x1, p)
        lam = ((3 * T[0] * T[0]) * pow(2 * T[1], p - 2, p)) % p
    else:
        if T[0] == Q[0]:
            return fp2_sub(px, x1, p)
        lam = ((Q[1] - T[1]) * pow((Q[0] - T[0]) % p, p - 2, p)) % p
    # (py - y1) - lam*(px - x1)
    return fp2_sub(fp2_sub(py, y1, p), fp2_mul((lam, 0), fp2_sub(px, x1, p), p), p)

def vert_eval(R, P_fp2, p):
    if R is None: return (1, 0)
    return fp2_sub(P_fp2[0], (R[0], 0), p)

def miller_tate(P, Q_fp2, r, p):
    # Compute f_{r, P}(Q_fp2)^((p^2 - 1)/r)
    f = (1, 0)
    T = P
    bits = bin(r)[3:]  # skip '0b1'
    for bit in bits:
        num = line_eval(T, T, Q_fp2, p)
        T2 = ec_add(T, T, p)
        den = vert_eval(T2, Q_fp2, p)
        f = fp2_mul(fp2_mul(f, f, p), fp2_div(num, den, p), p)
        T = T2
        if bit == '1':
            num = line_eval(T, P, Q_fp2, p)
            TP = ec_add(T, P, p)
            den = vert_eval(TP, Q_fp2, p)
            f = fp2_mul(f, fp2_div(num, den, p), p)
            T = TP
    return fp2_pow(f, (p * p - 1) // r, p)

def main():
    # Supersingular j=0 curve y^2 = x^3 + 1 over F_p with p = 11 mod 12:
    # Choose p = 503 (= 11 mod 12), #E(F_p) = p + 1 = 504 = 8 * 9 * 7 -> prime subgroup r = 7!
    # Better: p = 587 (= 11 mod 12), p+1 = 588 = 12 * 49; p = 719, p+1 = 720; p = 1019, p+1 = 1020 = 60 * 17;
    # p = 2027 (= 11 mod 12), p+1 = 2028 = 12 * 169; p = 1319, p+1 = 1320 = 120 * 11;
    # p = 263 (= 11 mod 12), p+1 = 264 = 24 * 11; p = 1091, p+1 = 1092 = 84 * 13;
    # Find p = 11 mod 12 where (p+1)//12 is a prime r > 50!
    p, r = None, None
    for cand in range(611, 2000, 12):
        if any(cand % d == 0 for d in range(2, int(cand**0.5)+1)): continue
        rr = (cand + 1) // 12
        if rr > 50 and all(rr % d != 0 for d in range(2, int(rr**0.5)+1)):
            p, r = cand, rr; break
    assert p is not None and (p + 1) == 12 * r
    # Cube root of unity w = (-1 + sqrt(-3))/2 in F_{p^2} where i^2 = -1 -> sqrt(-3) = i*sqrt(3) if 3 is QR mod p!
    # Find w in F_{p^2} with w^2 + w + 1 = 0:
    inv2 = (p + 1) // 2
    # Since p = 11 mod 12, (-3/p) = (p/3)... wait: 3 is QR mod p iff p = +-1 mod 12 (so 3 is QR mod p=11 mod 12!)
    s3 = pow(3, (p + 1) // 4, p)
    assert (s3 * s3) % p == 3
    w = ((-inv2) % p, (s3 * inv2) % p)
    assert fp2_add(fp2_add(fp2_mul(w, w, p), w, p), (1, 0), p) == (0, 0)
    # Find point P of exact order r on y^2 = x^3 + 1
    P = None
    for x in range(1, p):
        rhs = (x**3 + 1) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            Q0 = ec_mul(12, (x, y), p)
            if Q0 is not None and ec_mul(r, Q0, p) is None:
                P = Q0; break
    assert P is not None
    # Distortion map phi(P) = (w * P.x, P.y) in E(F_{p^2})
    phi_P = (fp2_mul(w, (P[0], 0), p), (P[1], 0))
    base_pair = miller_tate(P, phi_P, r, p)
    assert base_pair != (1, 0) and fp2_pow(base_pair, r, p) == (1, 0)
    # Solve 25 real ECDLP instances via MOV transfer to F_{p^2}^*!
    rng = random.Random(20261211)
    solved = 0
    for _ in range(25):
        d = rng.randrange(1, r)
        Q = ec_mul(d, P, p)
        val = miller_tate(Q, phi_P, r, p)
        assert val == fp2_pow(base_pair, d, p)
        # Solve FFDLP in F_{p^2}^* (order r)
        cur = (1, 0)
        d_rec = None
        for k in range(r):
            if cur == val: d_rec = k; break
            cur = fp2_mul(cur, base_pair, p)
        assert d_rec == d
        solved += 1
    print(f"PASS: R121.1 executed REAL Miller's loop Tate pairing + MOV transfer solving {solved}/25 supersingular j=0 ECDLP instances (p={p}, r={r}, k=2)")

if __name__ == "__main__":
    main()
