import json
import math
import random
import sys
import time
from math import isqrt, pi, log2, sqrt

BITS = [18, 20, 22, 24, 26, 28, 30, 32, 34]
TRIALS = {18: 60, 20: 60, 22: 60, 24: 48, 26: 40, 28: 32, 30: 24, 32: 16, 34: 12}
TABLE = 512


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


def rho(p, r, P, Q, w, lam, g6, table, rng, step_cap):
    w2 = w * w % p
    mult = [1, lam % r, lam * lam % r]
    ws = [1, w, w2]
    seen = {}
    ops = 0
    mask = len(table) - 1
    while True:
        a, b = rng.randrange(r), rng.randrange(r)
        X = add(mul(a, P, p), mul(b, Q, p), p)
        if X is None:
            continue
        walker_steps = 0
        while True:
            if g6:
                best = None
                for k in range(3):
                    xk = ws[k] * X[0] % p
                    if best is None or xk < best[0]:
                        best = (xk, k)
                xk, k = best
                y = X[1]
                s = 1
                if p - y < y:
                    y = p - y
                    s = -1
                if k or s < 0:
                    f = mult[k] if s > 0 else (-mult[k]) % r
                    a = a * f % r
                    b = b * f % r
                X = (xk, y)
                key = xk
            else:
                key = X
            hit = seen.get(key)
            if hit is not None:
                a2, b2 = hit
                db = (b - b2) % r
                if db != 0:
                    n = (a2 - a) * pow(db, -1, r) % r
                    return ops, n
                break
            seen[key] = (a, b)
            j = X[0] & mask
            Mj, aj, bj = table[j]
            X = add(X, Mj, p)
            ops += 1
            walker_steps += 1
            if X is None:
                break
            a = (a + aj) % r
            b = (b + bj) % r
            if walker_steps > step_cap:
                break


def build_table(p, r, P, Q, rng):
    tab = []
    for _ in range(TABLE):
        aj, bj = rng.randrange(1, r), rng.randrange(1, r)
        tab.append((add(mul(aj, P, p), mul(bj, Q, p), p), aj, bj))
    return tab


def ols(xs, ys):
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sxx
    icpt = my - slope * mx
    res = sum((y - icpt - slope * x) ** 2 for x, y in zip(xs, ys))
    se = sqrt(res / (n - 2) / sxx)
    return slope, icpt, se


def main():
    rng = random.Random(610)
    t0 = time.time()
    rows = []
    glv_ok = True
    glv_max_ratio = 0.0
    for bits in BITS:
        p, b, r, P = make_curve(bits, rng)
        w, lam = glv_setup(p, r, P, rng)
        for _ in range(50):
            n = rng.randrange(r)
            k1, k2 = glv_decompose(n, r, lam)
            if (k1 + k2 * lam - n) % r != 0:
                glv_ok = False
            glv_max_ratio = max(glv_max_ratio, max(abs(k1), abs(k2)) / sqrt(r))
        res = {}
        for mode in ("plain", "g6"):
            ops_list = []
            for t in range(TRIALS[bits]):
                trng = random.Random(1000 * bits + t)
                n_true = trng.randrange(2, r - 1)
                Q = mul(n_true, P, p)
                tr = random.Random(7919 * bits + t + (0 if mode == "plain" else 104729))
                Qt = Q
                cap = max(64, int(8 * sqrt(r)))
                tabQ = build_table(p, r, P, Qt, tr)
                ops, n = rho(p, r, P, Qt, w, lam, mode == "g6", tabQ, tr, cap)
                if n != n_true:
                    print("WRONG LOG", bits, mode, file=sys.stderr)
                    print(json.dumps({"ok": False}))
                    return
                ops_list.append(ops)
            res[mode] = sum(ops_list) / len(ops_list)
        exp_plain = sqrt(pi * r / 2)
        exp_g6 = sqrt(pi * r / 12)
        rows.append({
            "bits": bits, "r": r, "trials": TRIALS[bits],
            "ops_plain": res["plain"], "ops_g6": res["g6"],
            "c_plain": res["plain"] / exp_plain, "c_g6": res["g6"] / exp_g6,
            "speedup": res["plain"] / res["g6"],
        })
        print(json.dumps(rows[-1]), file=sys.stderr)
    xs = [log2(r["r"]) for r in rows]
    out = {}
    for mode in ("plain", "g6"):
        ys = [log2(r["ops_" + mode]) for r in rows]
        s, i, se = ols(xs, ys)
        out[mode] = {"slope": round(s, 4), "se": round(se, 4), "intercept": round(i, 4)}
    sp = [r["speedup"] for r in rows]
    mean_sp = sum(sp) / len(sp)
    mean_cg6 = sum(r["c_g6"] for r in rows) / len(rows)
    mean_cpl = sum(r["c_plain"] for r in rows) / len(rows)
    detail = {
        "fit": out, "mean_speedup": round(mean_sp, 3), "sqrt6": round(sqrt(6), 3),
        "mean_c_g6": round(mean_cg6, 3), "mean_c_plain": round(mean_cpl, 3),
        "glv_decomposition_ok": glv_ok, "glv_max_k_over_sqrt_r": round(glv_max_ratio, 3),
        "rows": [{k: (round(v, 3) if isinstance(v, float) else v) for k, v in r.items()} for r in rows],
        "seconds": round(time.time() - t0, 1),
    }
    print(json.dumps(detail))
    sl = out["g6"]["slope"]
    ok = glv_ok and abs(sl - 0.5) < 0.1 and 1.8 < mean_sp < 3.2
    print(json.dumps({"ok": bool(ok)}))


if __name__ == "__main__":
    main()
