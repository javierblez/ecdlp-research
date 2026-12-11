import json
import math
import random
import sys
import time
from math import isqrt, pi, log2, sqrt



def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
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
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = 3 * x1 * x1 * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def mul(k, P, p):
    R = None
    while k:
        if k & 1:
            R = add(R, P, p)
        P = add(P, P, p)
        k >>= 1
    return R


def make_curve(bits, rng):
    while True:
        p = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if p % 3 != 1 or not is_prime(p):
            continue
        LM = None
        for M in range(1, isqrt(4 * p // 3) + 1):
            rem = 4 * p - 3 * M * M
            L = isqrt(rem)
            if L * L == rem:
                LM = (L, M)
                break
        if LM is None:
            continue
        L, M = LM
        traces = set()
        for t in (L, (L + 3 * M) // 2, (L - 3 * M) // 2):
            traces.add(t)
            traces.add(-t)
        cands = [p + 1 - t for t in traces if is_prime(p + 1 - t) and (p + 1 - t).bit_length() == bits]
        if not cands:
            continue
        for _ in range(400):
            b = rng.randrange(1, p)
            while True:
                x = rng.randrange(1, p)
                rhs = (x * x * x + b) % p
                yy = sqrt_mod(rhs, p)
                if yy is not None and yy != 0:
                    break
            P = (x, yy)
            for N in cands:
                if mul(N, P, p) is None:
                    return p, b, N, P
        continue


def glv_setup(p, r, P, rng):
    w = 1
    while w == 1:
        w = pow(rng.randrange(2, p), (p - 1) // 3, p)
    lam = 1
    while lam == 1:
        lam = pow(rng.randrange(2, r), (r - 1) // 3, r)
    phiP = (w * P[0] % p, P[1])
    if mul(lam, P, p) != phiP:
        lam = lam * lam % r
        if mul(lam, P, p) != phiP:
            w = w * w % p
            phiP = (w * P[0] % p, P[1])
            if mul(lam, P, p) != phiP:
                lam = lam * lam % r
    assert mul(lam, P, p) == (w * P[0] % p, P[1])
    assert (lam * lam + lam + 1) % r == 0
    return w, lam


def short_basis(r, lam):
    u, v = (r, 0), (-lam % r, 1)

    def dot(s, t):
        return s[0] * t[0] + s[1] * t[1]

    while True:
        if dot(u, u) < dot(v, v):
            u, v = v, u
        m = (2 * dot(u, v) + dot(v, v)) // (2 * dot(v, v))
        if m == 0:
            break
        u = (u[0] - m * v[0], u[1] - m * v[1])
    return u, v


def glv_decompose(n, r, lam):
    v1, v2 = short_basis(r, lam)
    det = v1[0] * v2[1] - v1[1] * v2[0]
    num1 = n * v2[1]
    num2 = -n * v1[1]
    c1 = (2 * num1 + det) // (2 * det)
    c2 = (2 * num2 + det) // (2 * det)
    k1 = n - c1 * v1[0] - c2 * v2[0]
    k2 = -c1 * v1[1] - c2 * v2[1]
    return k1, k2



def main():
    rng = random.Random(605)
    sizes = [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46]
    rows = []
    all_ok = True
    for bits in sizes:
        p, b, r, P = make_curve(bits, rng)
        w, lam = glv_setup(p, r, P, rng)
        v1, v2 = short_basis(r, lam)
        if v1[0] ** 2 + v1[1] ** 2 > v2[0] ** 2 + v2[1] ** 2:
            v1, v2 = v2, v1
        n1, n2 = sqrt(v1[0] ** 2 + v1[1] ** 2), sqrt(v2[0] ** 2 + v2[1] ** 2)
        det = abs(v1[0] * v2[1] - v1[1] * v2[0])
        lat_ok = det == r and all((v[0] + v[1] * lam) % r == 0 for v in (v1, v2))
        sr = sqrt(r)
        gauss_ok = 3 * (v1[0] ** 2 + v1[1] ** 2) ** 2 <= 4 * r * r and 2 * abs(v1[0] * v2[0] + v1[1] * v2[1]) <= v1[0] ** 2 + v1[1] ** 2
        mx = []
        dec_ok = True
        for _ in range(1000):
            n = rng.randrange(r)
            k1, k2 = glv_decompose(n, r, lam)
            if (k1 + k2 * lam - n) % r != 0:
                dec_ok = False
            mx.append(max(abs(k1), abs(k2)) / sr)
        mx.sort()
        bound = (n1 + n2) / 2 / sr
        all_ok = all_ok and lat_ok and gauss_ok and dec_ok and mx[-1] <= bound + 1e-9
        rows.append({
            "bits": bits, "n1": round(n1 / sr, 4), "n2": round(n2 / sr, 4),
            "kmax_mean": round(sum(mx) / len(mx), 4), "kmax_p99": round(mx[989], 4),
            "kmax_max": round(mx[-1], 4), "bound": round(bound, 4),
            "lattice_ok": lat_ok, "gauss_ok": gauss_ok, "decomp_ok": dec_ok,
        })
    print(json.dumps({"rows": rows}), file=sys.stderr)
    for r_ in rows:
        print(r_, file=sys.stderr)
    mean_n1 = sum(r_["n1"] for r_ in rows) / len(rows)
    mean_n2 = sum(r_["n2"] for r_ in rows) / len(rows)
    print(json.dumps({"mean_n1_over_sqrt_r": round(mean_n1, 4), "mean_n2_over_sqrt_r": round(mean_n2, 4)}), file=sys.stderr)
    print(json.dumps({"ok": bool(all_ok), "curves": len(rows)}))


if __name__ == "__main__":
    main()
