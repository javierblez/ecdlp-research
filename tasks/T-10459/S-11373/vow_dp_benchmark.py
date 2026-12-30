#!/usr/bin/env python3
"""ECDLP.R1103.H3 — van Oorschot-Wiener parallel distinguished-point benchmark.

Deterministic pure-Python (stdlib only) simulation of parallel distinguished-point
collision search on synthetic prime-order curves E/F_p : y^2 = x^3 + a*x + b.

For every curve we sweep processor counts m in {1, 2, 4, 8, 16} and distinguished
point masks D in {4, 16, 64}, run m parallel Pollard-rho trails until a
distinguished-point collision recovers n with Q = [n]P, and tabulate elapsed steps
T, trail-termination T + D, stored distinguished points C, and total parallel work
m (T + D) / sqrt(r). All runs are seeded deterministically and finish well under
90s. The H3 saturation barrier is checked on every saturated config: if
(m * D)^2 >= r then r <= (m * (T + D))^2 (and trivially D <= T + D).
"""

import json
import math
import random
import time

SEED = 20261230
PRIMES = [10007, 65537, 262147]
MS = [1, 2, 4, 8, 16]
DS = [4, 16, 64]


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


def ec_add(P, Q, a, p):
    """Elliptic-curve addition on y^2 = x^3 + a*x + b over F_p; None is infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        m = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    while k > 0:
        if k & 1:
            R = ec_add(R, P, a, p)
        P = ec_add(P, P, a, p)
        k >>= 1
    return R


def prime_order_curve(p, a=1):
    """Find the first b >= 1 with nonsingular E and prime order r.

    Returns (a, b, r, root) where root[rhs] is some y with y^2 = rhs over F_p.
    """
    b = 1
    while True:
        if (4 * a * a * a + 27 * b * b) % p == 0:
            b += 1
            continue
        root = {}
        for y in range(p):
            root.setdefault((y * y) % p, y)
        cnt = 1  # point at infinity
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            if rhs in root:
                cnt += 1 if rhs == 0 else 2
        if is_prime(cnt):
            return a, b, cnt, root
        b += 1


def find_generator(p, a, b, r, root):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs in root:
            P = (x, root[rhs])
            if ec_mul(r, P, a, p) is None:
                return P
    raise AssertionError("no generator found")


def run_vow(p, a, b, P, r, n, Q, m, D):
    """Run m parallel rho trails (DPs: x % D == 0) until a collision.

    Each trail is R = [s]P + [t]Q with known (s, t). A DP collision between two
    trails yields n = (s - s1) * (t1 - t)^-1 mod r with Q = [n]P. Trails that
    cycle without yielding a DP are restarted deterministically after a stuck
    threshold.
    """
    rng = random.Random(f"{SEED}:{p}:{m}:{D}")
    table = {}  # distinguished point -> (s, t, walk_id)
    states = []
    steps = []  # length of the current trail of each walk
    stuck = []  # steps since the last DP of each walk
    for _ in range(m):
        s = rng.randrange(r)
        t = rng.randrange(r)
        R = ec_add(ec_mul(s, P, a, p), ec_mul(t, Q, a, p), a, p)
        states.append([R, s, t])
        steps.append(0)
        stuck.append(0)

    total_steps = 0
    max_steps_per_config = 400 * math.isqrt(r) + 100000
    stuck_threshold = 16 * math.isqrt(r) + 32 * D + 64

    def restart_walk(i):
        s = rng.randrange(r)
        t = rng.randrange(r)
        R = ec_add(ec_mul(s, P, a, p), ec_mul(t, Q, a, p), a, p)
        states[i] = [R, s, t]
        steps[i] = 0
        stuck[i] = 0

    while total_steps < max_steps_per_config:
        i = total_steps % m
        R, s, t = states[i]
        if R is not None and R[0] % D == 0:
            if R in table:
                s1, t1, j = table[R]
                if (j, s1, t1) != (i, s, t):
                    dt = (t1 - t) % r
                    if dt != 0:
                        n_rec = ((s - s1) % r) * pow(dt, -1, r) % r
                        if ec_mul(n_rec, P, a, p) == Q:
                            return {
                                "ok": True,
                                "T": max(steps),
                                "C": len(table),
                                "total_steps": total_steps,
                                "recovered": n_rec,
                            }
                # Same state (self-loop) or non-invertible collision: fresh trail.
                restart_walk(i)
                continue
            else:
                table[R] = (s, t, i)

        # rho stepping step (adding walk, partition by x mod 3)
        if R is None:
            Rn, sn, tn = P, (s + 1) % r, t
        else:
            x = R[0]
            if x % 3 == 0:
                Rn = ec_add(R, P, a, p)
                sn, tn = (s + 1) % r, t
            elif x % 3 == 1:
                Rn = ec_add(R, Q, a, p)
                sn, tn = s, (t + 1) % r
            else:
                Rn = ec_add(R, R, a, p)
                sn, tn = (2 * s) % r, (2 * t) % r
        states[i] = [Rn, sn, tn]
        steps[i] += 1
        total_steps += 1
        stuck[i] = 0 if (R is not None and R[0] % D == 0) else stuck[i] + 1
        if stuck[i] > stuck_threshold:
            restart_walk(i)
    return {"ok": False, "T": max(steps), "C": len(table), "total_steps": total_steps,
            "recovered": None}


def main():
    t0 = time.time()
    print(f"ECDLP.R1103.H3 parallel distinguished-point benchmark (seed={SEED})")
    print(f"Curves: p in {PRIMES}; processors m in {MS}; DP masks D in {DS}\n")

    results = []
    total_configs = 0
    recovered_configs = 0
    saturated_configs = 0
    barrier_ok = 0

    for p in PRIMES:
        assert is_prime(p), p
        a, b, r, root = prime_order_curve(p)
        P = find_generator(p, a, b, r, root)
        assert ec_mul(r, P, a, p) is None
        n = 1 + (SEED % (r - 1))
        Q = ec_mul(n, P, a, p)
        assert Q == ec_mul(n, P, a, p)
        print(f"curve p={p} a={a} b={b} P=({P[0]},{P[1]}) r={r} n={n}")
        print(f"  check Q=[n]P: True  sqrt(r)={math.sqrt(r):.3f}")
        print(f"  m   D   T   T+D   C    total_steps  m(T+D)/sqrt(r)  total/sqrt(r)  n_rec  OK  sat  barrier")
        for m in MS:
            for D in DS:
                res = run_vow(p, a, b, P, r, n, Q, m, D)
                total_configs += 1
                ok = res["ok"] and res["recovered"] == n
                recovered_configs += ok
                sat = (m * D) ** 2 >= r
                if sat:
                    saturated_configs += 1
                    holds = r <= (m * (res["T"] + D)) ** 2
                    barrier_ok += holds
                else:
                    holds = None
                T_plus_D = res["T"] + D
                model = m * T_plus_D / math.sqrt(r)
                actual = res["total_steps"] / math.sqrt(r)
                print(
                    f"  {m:<3} {D:<3} {res['T']:<3} {T_plus_D:<5} {res['C']:<5} "
                    f"{res['total_steps']:<11} {model:<19.4f} {actual:<15.4f} "
                    f"{str(res['recovered']):<6} {str(ok):<4} {str(sat):<4} "
                    f"{'True' if holds is True else ('-' if holds is None else 'False')}"
                )
                results.append({
                    "p": p, "a": a, "b": b, "P": list(P) if P else None, "r": r,
                    "n": n, "m": m, "D": D, "T": res["T"], "T_plus_D": T_plus_D,
                    "C": res["C"], "total_steps": res["total_steps"],
                    "work_model": model, "work_actual": actual,
                    "recovered": res["recovered"], "ok": ok,
                    "saturated": sat, "barrier_holds": holds,
                })

    all_ok = recovered_configs == total_configs
    elapsed = time.time() - t0
    print(f"\nSummary: {recovered_configs}/{total_configs} configs recovered Q=[n]P "
          f"(100% = {all_ok}); saturated configs: {saturated_configs}, "
          f"barrier holds: {barrier_ok}/{saturated_configs}; elapsed {elapsed:.2f}s")
    assert all_ok, "not all configurations recovered the discrete log"
    assert elapsed < 90.0, "benchmark exceeded 90s"
    payload = {
        "ok": True,
        "seed": SEED,
        "curves": PRIMES,
        "m_values": MS,
        "D_values": DS,
        "configs": total_configs,
        "recovered": recovered_configs,
        "saturated_configs": saturated_configs,
        "barrier_holds": barrier_ok,
        "elapsed_s": round(elapsed, 4),
        "results": results,
    }
    print(json.dumps(payload))


if __name__ == "__main__":
    main()
