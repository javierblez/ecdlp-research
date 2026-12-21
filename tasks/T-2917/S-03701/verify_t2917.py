#!/usr/bin/env python3
import json, math, time
MASK = (1 << 64) - 1
CURVES = [{"p": 898133, "a": 376879, "b": 849976, "N": 897077}, {"p": 583301, "a": 103550, "b": 223837, "N": 584347}, {"p": 774919, "a": 243707, "b": 401839, "N": 776651}, {"p": 582451, "a": 202676, "b": 487706, "N": 580969}, {"p": 624973, "a": 546294, "b": 359243, "N": 624191}, {"p": 1047821, "a": 2341, "b": 776445, "N": 1049809}, {"p": 955483, "a": 943612, "b": 938, "N": 956513}, {"p": 903407, "a": 840008, "b": 210039, "N": 901811}, {"p": 989477, "a": 347300, "b": 565545, "N": 988861}, {"p": 802531, "a": 343235, "b": 397437, "N": 802523}]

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

def pippenger(E, scal, pts, c=4):
    bits = max(k.bit_length() for k in scal)
    nw = (bits + c - 1) // c
    total = None
    for w in range(nw - 1, -1, -1):
        for _ in range(c):
            total = E.add(total, total)
        buckets = [None] * (1 << c)
        for k, P in zip(scal, pts):
            d = (k >> (w * c)) & ((1 << c) - 1)
            if d:
                buckets[d] = E.add(buckets[d], P)
        run = None
        acc = None
        for d in range((1 << c) - 1, 0, -1):
            run = E.add(run, buckets[d])
            acc = E.add(acc, run)
        total = E.add(total, acc)
    return total

def naive(E, scal, pts):
    acc = None
    for k, P in zip(scal, pts):
        acc = E.add(acc, mul_ltr(E, k, P))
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
    n = 64
    ratios = []
    tn = tp = 0
    mism = 0
    per = []
    for c in CURVES:
        p, a, b, N = c["p"], c["a"], c["b"], c["N"]
        assert is_prime(p) and 2 ** 19 <= p < 2 ** 20 and is_prime(N)
        assert (4 * a ** 3 + 27 * b * b) % p != 0
        assert N > 4 * math.isqrt(p) + 4 and abs(p + 1 - N) <= 2 * math.isqrt(p) + 1
        E = Curve(p, a, b)
        st = (p * 1000003 + a) & MASK
        st, P0 = point(E, st)
        assert mul_rtl(E, N, P0) is None
        cn = cp = 0
        for _ in range(5):
            pts = []
            scal = []
            for _ in range(n):
                st, z = sm(st)
                st, P = point(E, st)
                pts.append(P)
                st, z1 = sm(st)
                scal.append(1 + z1 % (N - 1))
            E.ops = 0
            A = naive(E, scal, pts)
            on = E.ops
            E.ops = 0
            B = pippenger(E, scal, pts, 4)
            op = E.ops
            ref = None
            for k, P in zip(scal, pts):
                ref = E.add(ref, mul_rtl(E, k, P), False)
            if not (A == B == ref):
                mism += 1
            ratios.append(on / op)
            cn += on
            cp += op
        per.append([p, round(cn / 5, 1), round(cp / 5, 1), round(cn / cp, 3)])
        tn += cn
        tp += cp
    m = len(ratios)
    mean = sum(ratios) / m
    sd = (sum((r - mean) ** 2 for r in ratios) / (m - 1)) ** 0.5
    half = 2.009575 * sd / m ** 0.5
    out = {"task": "T-2917", "ok": True, "no_sub_sqrt_claim": True, "trials": m, "mismatches": mism,
           "mean_ops_naive": round(tn / m, 1), "mean_ops_pippenger": round(tp / m, 1),
           "mean_speedup": round(mean, 4), "ci95": [round(mean - half, 4), round(mean + half, 4)],
           "min_speedup": round(min(ratios), 4), "max_speedup": round(max(ratios), 4),
           "pooled_speedup": round(tn / tp, 4), "per_curve": per,
           "verdict": "supports" if (mism == 0 and mean >= 4.0) else "refutes",
           "verify_s": round(time.monotonic() - t0, 2)}
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))

if __name__ == "__main__":
    main()
