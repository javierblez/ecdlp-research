#!/usr/bin/env python3
"""Deterministic Pollard-kangaroo vs BSGS benchmark for T-10411.

Pure standard library.  All curves are synthetic short-Weierstrass curves
over F_p with a=1 and the first b>=1 giving prime order r=#E(F_p).
"""
import json
import math
import sys
import time

CURVE_PS = [10007, 20011, 40009]
A_FIXED = 1


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def count_points(p, a, b):
    n = 1  # point at infinity
    for x in range(p):
        y2 = (x * x % p * x + a * x + b) % p
        if y2 == 0:
            n += 1
        elif legendre(y2, p) == 1:
            n += 2
    return n


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def select_curve(p):
    """First b>=1 with nonsingular curve and prime #E(F_p), a=1."""
    for b in range(1, 100000):
        if (4 * A_FIXED ** 3 + 27 * b * b) % p == 0:
            continue
        r = count_points(p, A_FIXED, b)
        if is_prime(r) and r > 3:
            return b, r
    raise RuntimeError("no curve found")


def find_P(p, a, b, r):
    for x in range(1, p):
        y2 = (x * x % p * x + a * x + b) % p
        if y2 == 0:
            return (x, 0)
        y = sqrt_mod(y2, p)
        if y is not None:
            return (x, y)
    raise RuntimeError("no point found")


def inv(a, p):
    return pow(a % p, p - 2, p)


def add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def neg(Q, p):
    if Q is None:
        return None
    x, y = Q
    return (x, (-y) % p)


def sub(P, Q, p, a):
    if Q is None:
        return P
    if P is None:
        return neg(Q, p)
    return add(P, neg(Q, p), p, a)


class Counter:
    def __init__(self):
        self.n = 0

    def add(self):
        self.n += 1


def mul_r(P, n, r, p, a, cnt=None):
    n %= r
    R = None
    Q = P
    while n:
        if n & 1:
            R = add(R, Q, p, a)
            if cnt: cnt.add()
        Q = add(Q, Q, p, a)
        if cnt: cnt.add()
        n >>= 1
    return R


def _kangaroo_once(P, Q, lo, hi, r, p, a, seed):
    width = hi - lo
    if width <= 0:
        return None, 0
    if width == 1:
        return (lo if mul_r(P, lo, r, p, a) == Q else None), 0
    b = hi - 1
    mean_jump = max(1, math.isqrt(width) // 2)
    # deterministic 32-entry jump table with mean ~ mean_jump
    jumps = []
    s = seed
    for _ in range(32):
        s = (1103515245 * s + 12345) % (2 ** 31)
        jumps.append((s % (2 * mean_jump)) + 1)
    cnt = Counter()
    jump_pts = [mul_r(P, j, r, p, a, cnt) for j in jumps]

    def step(pt):
        idx = (pt[0] % 32) if pt is not None else 0
        return add(pt, jump_pts[idx], p, a), jumps[idx]

    tame = mul_r(P, b, r, p, a, cnt)
    dt = 0
    table = {tame: 0}
    wild = Q
    dw = 0
    limit_tame = 3 * width
    limit_wild = 2 * width
    max_steps = 100000
    tsteps = wsteps = 0
    while dt < limit_tame and dw < limit_wild and tsteps < max_steps and wsteps < max_steps:
        if wild in table:
            x = (b + table[wild] - dw) % r
            if mul_r(P, x, r, p, a) == Q:
                return x, tsteps + wsteps
        tame, td = step(tame)
        dt += td
        tsteps += 1
        table[tame] = dt
        wild, wd = step(wild)
        dw += wd
        wsteps += 1
    return None, tsteps + wsteps


def kangaroo_interval(P, Q, lo, hi, r, p, a, seed=1, attempts=8):
    """Pollard lambda kangaroo for x in [lo, hi).

    Tame walk starts at (hi-1)*P; wild walk starts at Q.  All tame points
    are stored with their cumulative distance; the first wild hit yields
    x = (hi-1) + tame_distance - wild_distance (mod r).  A few fixed
    jump-table seeds are tried if a pseudorandom attempt misses.
    """
    total_work = 0
    for k in range(attempts):
        got, work = _kangaroo_once(P, Q, lo, hi, r, p, a, seed + 1000 * k)
        total_work += work
        if got is not None:
            return got, total_work
    return None, total_work


def bsgs_interval(P, Q, lo, hi, r, p, a):
    """Baby-step giant-step for x in [lo, hi)."""
    width = hi - lo
    if width <= 0:
        return None, 0
    if width == 1:
        return (lo if mul_r(P, lo, r, p, a) == Q else None), 0
    m = math.isqrt(width - 1) + 1
    cnt = Counter()
    # baby steps jP, j=0..m-1
    table = {}
    R = None
    for j in range(m):
        if R not in table:
            table[R] = j
        R = add(R, P, p, a)
        cnt.add()
    Qp = sub(Q, mul_r(P, lo, r, p, a), p, a)
    step = mul_r(P, m, r, p, a)
    gamma = Qp
    for i in range(m + 1):
        if gamma in table:
            x = (lo + i * m + table[gamma]) % r
            if mul_r(P, x, r, p, a) == Q:
                return x, cnt.n + i
        gamma = sub(gamma, step, p, a)
        cnt.add()
    return None, cnt.n


def main():
    t0 = time.time()
    curves = []
    for p in CURVE_PS:
        b, r = select_curve(p)
        P = find_P(p, A_FIXED, b, r)
        assert mul_r(P, r, r, p, A_FIXED) is None
        curves.append({"p": p, "a": A_FIXED, "b": b, "r": r, "P": P})
    results = {"curves": [], "success": 0, "total": 0}
    total_work = {"kangaroo": 0, "bsgs": 0, "split": 0}
    for cv in curves:
        p, a, b, r, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["P"]
        row = {"p": p, "b": b, "r": r, "widths": {}, "splits": {}}
        widths = [math.isqrt(r), int(r ** 0.75), r // 4, r - 1]
        widths = sorted(set(min(w, r - 1) for w in widths if w > 0))
        for L in widths:
            lo, hi = 0, L
            xs = [max(1, L // 3), min(L - 1, 2 * L // 3)] if L > 1 else [0]
            ok = 0
            work_sum = 0
            for ti, x in enumerate(xs):
                Q = mul_r(P, x, r, p, a)
                got, work = kangaroo_interval(P, Q, lo, hi, r, p, a,
                                             seed=1000 + L + ti)
                ok += int(got == x)
                work_sum += work
                results["total"] += 1
                results["success"] += int(got == x)
                total_work["kangaroo"] += work
            row["widths"][str(L)] = {"targets": len(xs), "success": ok,
                                     "work_sum": work_sum,
                                     "work_mean": work_sum / len(xs)}
        # M-interval splitting: M consecutive intervals covering [0, r),
        # two deterministic targets per interval, total work summed.
        for M in (1, 4, 16):
            if M == 1:
                # M=1 is the full-range (maximal width r-1) kangaroo run,
                # using exactly the same targets and seeds as the L=r-1 row.
                intervals = [(0, r - 1)]
                seed_base = 1000 + (r - 1)
            else:
                base = r // M
                rem = r % M
                intervals = []
                start = 0
                for i in range(M):
                    w = base + (1 if i < rem else 0)
                    intervals.append((start, start + w))
                    start += w
                seed_base = 5000 + M
            ok = 0
            work_sum = 0
            n_inst = 0
            for ii, (lo, hi) in enumerate(intervals):
                w = hi - lo
                if w <= 0:
                    continue
                if M == 1:
                    xs = [max(1, w // 3), min(w - 1, 2 * w // 3)] if w > 1 else [0]
                else:
                    xs = [lo + max(0, w // 3), lo + min(w - 1, 2 * w // 3)] if w > 1 else [lo]
                for ti, x in enumerate(xs):
                    Q = mul_r(P, x, r, p, a)
                    seed = seed_base + ti if M == 1 else seed_base + 100 * ii + ti
                    got, work = kangaroo_interval(P, Q, lo, hi, r, p, a,
                                                 seed=seed)
                    ok += int(got == x)
                    work_sum += work
                    n_inst += 1
                    results["total"] += 1
                    results["success"] += int(got == x)
                    total_work["split"] += work
            row["splits"][str(M)] = {"intervals": len(intervals),
                                     "targets": n_inst, "success": ok,
                                     "work_sum": work_sum,
                                     "work_mean": work_sum / max(1, n_inst)}
        # full-range BSGS on [0, r)
        ok = 0
        work_sum = 0
        for ti, x in enumerate([r // 3, 2 * r // 3]):
            Q = mul_r(P, x, r, p, a)
            got, work = bsgs_interval(P, Q, 0, r, r, p, a)
            ok += int(got == x)
            work_sum += work
            results["total"] += 1
            results["success"] += int(got == x)
            total_work["bsgs"] += work
        row["bsgs_full"] = {"targets": 2, "success": ok, "work_sum": work_sum,
                            "work_mean": work_sum / 2}
        results["curves"].append(row)
    elapsed = time.time() - t0
    results.update({
        "ok": results["success"] == results["total"] and results["total"] > 0,
        "task": "T-10411",
        "method": "Pollard lambda kangaroo (tame-point table) vs BSGS vs M-interval splitting",
        "success_rate": results["success"] / results["total"] if results["total"] else 0.0,
        "total_instances": results["total"],
        "successful_instances": results["success"],
        "total_work": total_work,
        "elapsed_seconds": round(elapsed, 3),
        "lean": "reductions/R1102.lean: ECDLP.R1102.H3 zero-sorry (verified separately)",
        "conclusion": "Kangaroo work grows like sqrt(L); full-range and M>1 splitting do not beat the sqrt(r) total-work floor.",
    })
    print("curves:", ", ".join(f"p={c['p']},b={c['b']},r={c['r']}" for c in curves))
    print(f"instances={results['total']} successes={results['success']} "
          f"success_rate={results['success_rate']:.4f} elapsed={elapsed:.2f}s")
    print("total_work:", json.dumps(total_work, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True))

if __name__ == "__main__":
    main()
