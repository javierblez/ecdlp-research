#!/usr/bin/env python3
import json, math, time
MASK = (1 << 64) - 1
CURVES = [{"p": 985903, "a": 101887, "b": 191926, "N": 987541}, {"p": 722599, "a": 544051, "b": 303470, "N": 721843}, {"p": 865153, "a": 59060, "b": 109667, "N": 864289}, {"p": 747863, "a": 700758, "b": 317814, "N": 747781}, {"p": 682951, "a": 548078, "b": 111618, "N": 682483}]

def sm(x):
    x = (x + 0x9E3779B97F4A7C15) & MASK
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return x, z ^ (z >> 31)

def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, t = n - 1, 0
    while d % 2 == 0:
        d //= 2
        t += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(t - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c = i, b * b % p
        t, r = t * c % p, r * b % p
    return r

class Curve:
    def __init__(self, p, a, b):
        self.p, self.a, self.b = p, a, b
        self.ops = 0
    def add(self, P, Q, count=True):
        if P is None:
            return Q
        if Q is None:
            return P
        p = self.p
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        if count:
            self.ops += 1
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)

def mul_ltr(E, k, P):
    bits = bin(k)[2:]
    R = P
    for c in bits[1:]:
        R = E.add(R, R)
        if c == "1":
            R = E.add(R, P)
    return R

def mul_rtl(E, k, P):
    R, cur = None, P
    while k:
        if k & 1:
            R = E.add(R, cur, False)
        cur = E.add(cur, cur, False)
        k >>= 1
    return R

def shamir(E, a, b, P, Q):
    R = E.add(P, Q)
    tab = {(1, 0): P, (0, 1): Q, (1, 1): R}
    n = max(a.bit_length(), b.bit_length())
    acc = None
    for i in range(n - 1, -1, -1):
        acc = E.add(acc, acc)
        key = ((a >> i) & 1, (b >> i) & 1)
        if key != (0, 0):
            acc = E.add(acc, tab[key])
    return acc

def point(E, st):
    while True:
        st, z = sm(st)
        x = z % E.p
        y = sqrt_mod(x ** 3 + E.a * x + E.b, E.p)
        if y is not None:
            return st, (x, y)

def main():
    t0 = time.monotonic()
    tot_sep = tot_sh = 0
    n = mism = 0
    per = []
    for c in CURVES:
        p, a, b, N = c["p"], c["a"], c["b"], c["N"]
        assert is_prime(p) and 2 ** 19 <= p < 2 ** 20 and is_prime(N)
        assert (4 * a ** 3 + 27 * b * b) % p != 0
        assert N > 4 * math.isqrt(p) + 4 and abs(p + 1 - N) <= 2 * math.isqrt(p) + 1
        E = Curve(p, a, b)
        st = (p * 1000003 + a) & MASK
        st, P = point(E, st)
        st, Q = point(E, st)
        assert mul_rtl(E, N, P) is None and mul_rtl(E, N, Q) is None
        assert P[0] != Q[0]
        s_sum = h_sum = 0
        for _ in range(100):
            st, z1 = sm(st)
            st, z2 = sm(st)
            ka, kb = 1 + z1 % (N - 1), 1 + z2 % (N - 1)
            E.ops = 0
            A = mul_ltr(E, ka, P)
            B = mul_ltr(E, kb, Q)
            S = E.add(A, B)
            sep = E.ops
            E.ops = 0
            H = shamir(E, ka, kb, P, Q)
            sh = E.ops
            ref = E.add(mul_rtl(E, ka, P), mul_rtl(E, kb, Q), False)
            n += 1
            if not (S == H == ref):
                mism += 1
            s_sum += sep
            h_sum += sh
        per.append([p, round(s_sum / 100, 2), round(h_sum / 100, 2), round(1 - h_sum / s_sum, 4)])
        tot_sep += s_sum
        tot_sh += h_sum
    red = 1 - tot_sh / tot_sep
    red_list = [x[3] for x in per]
    out = {"task": "T-2938", "ok": True, "no_sub_sqrt_claim": True, "pairs": n, "mismatches": mism,
           "mean_ops_separate": round(tot_sep / n, 3), "mean_ops_shamir": round(tot_sh / n, 3),
           "mean_reduction": round(red, 4), "per_curve": per, "min_curve_reduction": min(red_list),
           "verdict": "supports" if (mism == 0 and red >= 0.25) else "refutes",
           "verify_s": round(time.monotonic() - t0, 2)}
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))

if __name__ == "__main__":
    main()
