#!/usr/bin/env python3
import json, math, random, statistics, time
MASK = (1 << 64) - 1
CURVES = [{"p": 50311, "b": 39107, "N": 50311, "bits": 16}, {"p": 52609, "b": 34378, "N": 52153, "bits": 16}, {"p": 52153, "b": 9349, "N": 52609, "bits": 16}, {"p": 62131, "b": 22723, "N": 62533, "bits": 16}, {"p": 124297, "b": 43912, "N": 124753, "bits": 17}, {"p": 110059, "b": 83044, "N": 110641, "bits": 17}, {"p": 82141, "b": 80252, "N": 82471, "bits": 17}, {"p": 74509, "b": 22130, "N": 74047, "bits": 17}, {"p": 192043, "b": 90818, "N": 192799, "bits": 18}, {"p": 242551, "b": 116827, "N": 242371, "bits": 18}, {"p": 144169, "b": 60863, "N": 143419, "bits": 18}, {"p": 191227, "b": 88577, "N": 192097, "bits": 18}, {"p": 438589, "b": 380243, "N": 439867, "bits": 19}, {"p": 513679, "b": 276880, "N": 512251, "bits": 19}, {"p": 322591, "b": 241071, "N": 321721, "bits": 19}, {"p": 486223, "b": 39576, "N": 485899, "bits": 19}]

def sm(x):
    x = (x + 0x9E3779B97F4A7C15) & MASK
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return x, z ^ (z >> 31)

class Rng:
    def __init__(self, s):
        self.s = s & MASK
    def below(self, n):
        self.s, z = sm(self.s)
        return z % n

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
    def mul(self, k, P, count=False):
        R, cur = None, P
        while k:
            if k & 1:
                R = self.add(R, cur, count)
            cur = self.add(cur, cur, count)
            k >>= 1
        return R

def find_lambda(E, N, P, rng):
    p = E.p
    while True:
        c = 2 + rng.below(p - 3)
        w = pow(c, (p - 1) // 3, p)
        if w != 1:
            break
    s = sqrt_mod(-3 % N, N)
    for w2 in (w, w * w % p):
        for lam in ((-1 + s) * pow(2, -1, N) % N, (-1 - s) * pow(2, -1, N) % N):
            if E.mul(lam, P) == (w2 * P[0] % p, P[1]):
                return w2, lam
    raise AssertionError("no automorphism eigenvalue")

def walk(E, N, P, Q, A, B, rng, g6, w, lam, mult):
    m = len(A)
    p = E.p
    steps = [E.add(E.mul(A[i], P), E.mul(B[i], Q), False) for i in range(m)]
    count = 0
    w2 = w * w % p
    def canon(X, al, be):
        best = None
        x, y = X
        for i, xx in enumerate((x, w * x % p, w2 * x % p)):
            for sg, yy in ((0, y), (1, (p - y) % p)):
                key = (xx, yy)
                if best is None or key < best[0]:
                    best = (key, i, sg)
        key, i, sg = best
        s = mult[i][sg]
        return key, al * s % N, be * s % N
    while True:
        al, be = rng.below(N), rng.below(N)
        X = E.add(E.mul(al, P), E.mul(be, Q), False)
        if X is None:
            continue
        if g6:
            X, al, be = canon(X, al, be)
        T, ta, tb = X, al, be
        power, lm = 1, 0
        recent = []
        dead = False
        while True:
            i = X[0] % m
            Y = E.add(X, steps[i], False)
            count += 1
            al = (al + A[i]) % N
            be = (be + B[i]) % N
            if Y is None:
                dead = True
                break
            if g6:
                Y, al, be = canon(Y, al, be)
                tries = 0
                while Y in recent and tries < 4:
                    tries += 1
                    Y2 = E.add(Y, Y, False)
                    count += 1
                    al = 2 * al % N
                    be = 2 * be % N
                    if Y2 is None:
                        dead = True
                        break
                    Y, al, be = canon(Y2, al, be)
                if dead:
                    break
                recent.append(Y)
                if len(recent) > 8:
                    recent.pop(0)
            X = Y
            lm += 1
            if X == T:
                db = (be - tb) % N
                if db:
                    return ((ta - al) * pow(db, -1, N)) % N, count
                dead = True
                break
            if lm == power:
                T, ta, tb = X, al, be
                power *= 2
                lm = 0
            if count > 400000:
                dead = True
                break
        if count > 400000:
            return None, count

def main():
    t0 = time.monotonic()
    M, PER = 16, 25
    pairs = []
    mism = 0
    for ci, c in enumerate(CURVES):
        p, b, N = c["p"], c["b"], c["N"]
        assert is_prime(p) and p % 3 == 1 and is_prime(N) and N % 3 == 1
        assert N > 4 * math.isqrt(p) + 4 and abs(p + 1 - N) <= 2 * math.isqrt(p) + 1 and b % p
        assert 16 <= p.bit_length() <= 19
        E = Curve(p, 0, b)
        rng = Rng(p * 7919 + b)
        while True:
            x = rng.below(p)
            y = sqrt_mod(x ** 3 + b, p)
            if y:
                P = (x, y)
                break
        assert E.mul(N, P) is None
        w, lam = find_lambda(E, N, P, rng)
        assert (lam * lam + lam + 1) % N == 0 and (w * w + w + 1) % p == 0
        mult = [[pow(lam, i, N), (-pow(lam, i, N)) % N] for i in range(3)]
        for t in range(PER):
            k = 1 + rng.below(N - 1)
            Q = E.mul(k, P)
            A = [rng.below(N) for _ in range(M)]
            B = [rng.below(N) for _ in range(M)]
            seed = rng.below(1 << 60)
            r = []
            for g6 in (False, True):
                kk, cnt = walk(E, N, P, Q, A, B, Rng(seed), g6, w, lam, mult)
                if kk != k:
                    mism += 1
                r.append(cnt)
            pairs.append((ci, r[0], r[1]))
    tp = sum(x[1] for x in pairs)
    tg = sum(x[2] for x in pairs)
    ratio = tp / tg
    br = Rng(2777)
    n = len(pairs)
    boots = []
    for _ in range(1000):
        idx = [br.below(n) for _ in range(n)]
        boots.append(sum(pairs[i][1] for i in idx) / sum(pairs[i][2] for i in idx))
    boots.sort()
    lo, hi = boots[24], boots[974]
    cb = []
    byc = {}
    for ci, a, g in pairs:
        s = byc.setdefault(ci, [0, 0])
        s[0] += a
        s[1] += g
    cl = list(byc.values())
    for _ in range(1000):
        idx = [br.below(len(cl)) for _ in range(len(cl))]
        cb.append(sum(cl[i][0] for i in idx) / sum(cl[i][1] for i in idx))
    cb.sort()
    s6 = 6 ** 0.5
    if 2.08 <= ratio <= 2.82 and lo <= s6 <= hi:
        verdict = "supports"
    elif (ratio < 1.80 or ratio > 3.10) and not (lo <= s6 <= hi):
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    out = {"task": "T-2777", "ok": mism == 0, "no_sub_sqrt_claim": True, "curves": len(CURVES),
           "pairs": n, "recoveries": 2 * n - mism, "mismatches": mism,
           "mean_steps_plain": round(tp / n, 1), "mean_steps_g6": round(tg / n, 1),
           "ratio": round(ratio, 4), "ci95_pair": [round(lo, 4), round(hi, 4)],
           "ci95_curve_cluster": [round(cb[24], 4), round(cb[974], 4)],
           "per_bits_ratio": {str(b): round(sum(a for ci, a, g in pairs if CURVES[ci]["bits"] == b) / sum(g for ci, a, g in pairs if CURVES[ci]["bits"] == b), 3) for b in (16, 17, 18, 19)},
           "verdict": verdict, "verify_s": round(time.monotonic() - t0, 1)}
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))

if __name__ == "__main__":
    main()
