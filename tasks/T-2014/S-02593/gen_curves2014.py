#!/usr/bin/env python3
"""Fresh curve generator for T-2014: 20 certified supersingular j=0 curves y^2 = x^3 + 1 over
p = 6r - 1 with r a 36-bit prime (p = 2 mod 3, #E = p + 1, P = [6]R of prime order r checked by
[r]P = O, P != O). Uses my own Miller-Rabin, Tonelli-Shanks and affine EC arithmetic."""
import hashlib, random, sys

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def eadd(P, Q, p, b=1):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        m = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    return (x3, (m * (x1 - x3) - y1) % p)

def emul(k, P, p, b=1):
    R, A = None, P
    while k:
        if k & 1: R = eadd(R, A, p, b)
        k >>= 1
        if k: A = eadd(A, A, p, b)
    return R

def sqrt_mod(a, p):
    a %= p
    if a == 0: return 0
    if pow(a, (p - 1) // 2, p) != 1: return None
    q, s = p - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1: z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1: t2 = t2 * t2 % p; i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, bb * bb % p, t * (bb * bb % p) % p, r * bb % p
    return r

def main():
    curves = []
    # deterministic search for 36-bit primes r with p = 6r - 1 prime, starting near 2^35 * 1.37
    r = (1 << 35) + 0x20140001
    while len(curves) < 20:
        if r % 2 == 1 and is_prime(r):
            p = 6 * r - 1
            if is_prime(p):
                idx = len(curves)
                # find P = [6]R of order r
                for att in range(400):
                    seed = int(hashlib.sha256(("T2014|curve|%d|%d" % (idx, att)).encode()).hexdigest()[:16], 16)
                    x = random.Random(seed).randrange(p)
                    y = sqrt_mod((x * x % p * x + 1) % p, p)
                    if y is None: continue
                    P = emul(6, (x, y), p, 1)
                    if P is None or emul(r, P, p, 1) is not None: continue
                    assert P[1] * P[1] % p == (P[0] ** 3 + 1) % p
                    assert p.bit_length() in (38, 39) and r.bit_length() == 36 and p % 3 == 2 and p + 1 == 6 * r
                    curves.append((idx, r, p, 1, P[0], P[1]))
                    break
                else:
                    raise RuntimeError("no point for curve %d" % idx)
        r += 2
    out = sys.argv[1] if len(sys.argv) > 1 else "curves2014.txt"
    with open(out, "w", encoding="ascii", newline="\n") as f:
        for c in curves:
            f.write("%d %d %d %d %d %d\n" % c)
    print("wrote", out, len(curves), "curves; r bit length", curves[0][1].bit_length(), "p bit length", curves[0][2].bit_length())
    print("first:", curves[0]); print("last:", curves[-1])

if __name__ == "__main__":
    main()
