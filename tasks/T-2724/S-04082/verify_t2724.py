#!/usr/bin/env python3
import json, math, random, statistics, time
MASK = (1 << 64) - 1
CURVES = [{"p": 235997, "a": 137453, "b": 102772, "N": 236111, "bits": 18}, {"p": 392059, "a": 78195, "b": 123589, "N": 391757, "bits": 19}, {"p": 987211, "a": 222124, "b": 933466, "N": 986113, "bits": 20}, {"p": 1924579, "a": 818980, "b": 1648425, "N": 1923791, "bits": 21}, {"p": 3966197, "a": 870154, "b": 3291439, "N": 3968801, "bits": 22}, {"p": 205759, "a": 72603, "b": 53254, "N": 205339, "bits": 18}, {"p": 470651, "a": 46942, "b": 346314, "N": 471871, "bits": 19}, {"p": 704023, "a": 251076, "b": 500574, "N": 705269, "bits": 20}, {"p": 1925611, "a": 1317488, "b": 278021, "N": 1923991, "bits": 21}, {"p": 2623991, "a": 2267820, "b": 2505303, "N": 2625349, "bits": 22}, {"p": 248839, "a": 152868, "b": 10536, "N": 249317, "bits": 18}, {"p": 265271, "a": 123987, "b": 165288, "N": 265717, "bits": 19}, {"p": 551179, "a": 413592, "b": 278590, "N": 550951, "bits": 20}, {"p": 1582597, "a": 619407, "b": 1523252, "N": 1581709, "bits": 21}, {"p": 3786337, "a": 3682150, "b": 579064, "N": 3783463, "bits": 22}, {"p": 200401, "a": 146368, "b": 40481, "N": 200171, "bits": 18}, {"p": 491633, "a": 289553, "b": 215214, "N": 491483, "bits": 19}, {"p": 844421, "a": 62791, "b": 519108, "N": 844447, "bits": 20}, {"p": 1304309, "a": 279430, "b": 502926, "N": 1305517, "bits": 21}, {"p": 3109307, "a": 1336749, "b": 1924459, "N": 3110251, "bits": 22}]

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

def sidon_set(N, m, rng):
    while True:
        S = [0]
        used = set()
        tries = 0
        while len(S) < m and tries < 20000:
            tries += 1
            a = rng.below(N - 1) + 1
            if a in S:
                continue
            new = set()
            ok = True
            for s in S:
                for d in ((a - s) % N, (s - a) % N):
                    if d in used or d in new:
                        ok = False
                        break
                    new.add(d)
                if not ok:
                    break
            if ok:
                used |= new
                S.append(a)
        if len(S) == m:
            return S

def is_sidon(S, N):
    seen = set()
    for i in S:
        for j in S:
            if i != j:
                d = (i - j) % N
                if d in seen:
                    return False
                seen.add(d)
    return True

def rho(E, N, P, Q, A, B, rng, limit):
    m = len(A)
    steps = [E.add(E.mul(A[i], P), E.mul(B[i], Q), False) for i in range(m)]
    E.ops = 0
    while True:
        al, be = rng.below(N), rng.below(N)
        X = E.add(E.mul(al, P), E.mul(be, Q), False)
        if X is None:
            continue
        T, ta, tb = X, al, be
        power, lam = 1, 0
        while E.ops < limit:
            if X is None:
                break
            i = X[0] % m
            X = E.add(X, steps[i])
            al = (al + A[i]) % N
            be = (be + B[i]) % N
            lam += 1
            if X == T:
                db = (be - tb) % N
                if db:
                    return ((ta - al) * pow(db, -1, N)) % N
                break
            if lam == power:
                T, ta, tb = X, al, be
                power *= 2
                lam = 0
        else:
            return None

def main():
    t0 = time.monotonic()
    M, PER = 16, 50
    sums = []
    sums2 = []
    mism = 0
    solves = 0
    sidon_ok = True
    for ci, c in enumerate(CURVES):
        p, a, b, N = c["p"], c["a"], c["b"], c["N"]
        assert is_prime(p) and is_prime(N) and N > 4 * math.isqrt(p) + 4
        assert abs(p + 1 - N) <= 2 * math.isqrt(p) + 1 and (4 * a ** 3 + 27 * b * b) % p
        assert 18 <= p.bit_length() <= 22
        E = Curve(p, a, b)
        rng = Rng(p * 7919 + a)
        while True:
            x = rng.below(p)
            y = sqrt_mod(x ** 3 + a * x + b, p)
            if y is not None and y:
                P = (x, y)
                break
        assert E.mul(N, P) is None
        sp = sr = 0
        sp2 = sr2 = 0
        for t in range(PER):
            k = 1 + rng.below(N - 1)
            Q = E.mul(k, P)
            Brand = [rng.below(N) for _ in range(M)]
            Asid = sidon_set(N, M, rng)
            if not is_sidon(Asid, N):
                sidon_ok = False
            Arnd = [rng.below(N) for _ in range(M)]
            seed = rng.below(1 << 60)
            for design, B in (("coupled", [1] * M), ("decoupled", Brand)):
                res = []
                for A in (Asid, Arnd):
                    r2 = Rng(seed)
                    E.ops = 0
                    kk = None
                    while kk is None:
                        kk = rho(E, N, P, Q, A, B, r2, 50 * N ** 0.5 + 1000)
                    if kk != k:
                        mism += 1
                    res.append(E.ops)
                    solves += 1
                if design == "coupled":
                    sp += res[0]
                    sr += res[1]
                else:
                    sp2 += res[0]
                    sr2 += res[1]
        sums.append((sp, sr))
        sums2.append((sp2, sr2))
    def analyse(sm_, seed):
        tot_s = sum(x for x, _ in sm_)
        tot_r = sum(y for _, y in sm_)
        ratio = tot_s / tot_r
        br = Rng(seed)
        boots = []
        n = len(sm_)
        for _ in range(2000):
            idx = [br.below(n) for _ in range(n)]
            boots.append(sum(sm_[i][0] for i in idx) / sum(sm_[i][1] for i in idx))
        boots.sort()
        lo, hi = boots[49], boots[1949]
        if ratio <= 0.95 and hi < 0.98:
            v = "supports"
        elif ratio >= 0.98 and lo > 0.95:
            v = "refutes"
        else:
            v = "inconclusive"
        return tot_s, tot_r, ratio, lo, hi, v
    tot_s, tot_r, ratio, lo, hi, verdict = analyse(sums, 2724)
    t2s, t2r, ratio2, lo2, hi2, verdict2 = analyse(sums2, 2725)
    out = {"task": "T-2724", "ok": mism == 0 and sidon_ok, "no_sub_sqrt_claim": True, "curves": len(CURVES),
           "solves": solves, "mismatches": mism, "sidon_sets_certified": sidon_ok,
           "mean_ops_sidon": round(tot_s / (len(CURVES) * PER), 1), "mean_ops_random": round(tot_r / (len(CURVES) * PER), 1),
           "ratio": round(ratio, 4), "ci95": [round(lo, 4), round(hi, 4)],
           "per_curve_ratio": [round(x / y, 3) for x, y in sums], "verdict": verdict,
           "decoupled_ratio": round(ratio2, 4), "decoupled_ci95": [round(lo2, 4), round(hi2, 4)], "decoupled_verdict": verdict2,
           "verify_s": round(time.monotonic() - t0, 1)}
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))

if __name__ == "__main__":
    main()
