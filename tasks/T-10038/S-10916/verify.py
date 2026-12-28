#!/usr/bin/env python3
"""T-10038 census: prime-order j=0 pseudo-Mersenne curves, G6 orbits, sqrt(6) rho baseline.
Pure stdlib, deterministic, SEED=10012. Synthetic 16-24 bit instances only.
"""
import itertools
import json
import math
import random
import statistics

SEED = 10012
VIOLATIONS = []


def check(cond, label):
    if not cond:
        VIOLATIONS.append(label)
    return cond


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
    # Deterministic Miller-Rabin bases for n < 2^64.
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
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


def tonelli(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tt = 0, t
        while tt != 1:
            tt = tt * tt % p
            i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        m = i
        c = bb * bb % p
        t = t * c % p
        r = r * bb % p
    return r


def add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = 3 * x1 * x1 * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def mul(n, P, p):
    R = None
    while n:
        if n & 1:
            R = add(R, P, p)
        P = add(P, P, p)
        n >>= 1
    return R


def find_point(p, b):
    for x in range(p):
        y = tonelli(pow(x, 3, p) + b, p)
        if y is not None:
            return (x, y)
    return None


def order_candidate(p, b, Q):
    """BSGS for t with [p+1]Q = [t]Q, |t| <= 2*sqrt(p)+2; returns p+1-t.
    Discovery only: primality/order are certified separately below."""
    B = 2 * math.isqrt(p) + 2
    rhs = add(mul(p + 1, Q, p), mul(B, Q, p), p)
    m = math.isqrt(2 * B) + 1
    table, cur = {}, None
    for j in range(m):
        table.setdefault(cur, j)
        cur = add(cur, Q, p)
    step = mul(m, Q, p)
    neg = None if step is None else (step[0], (-step[1]) % p)
    cur = rhs
    for i in range(m + 1):
        if cur in table:
            t = i * m + table[cur] - B
            if -B <= t <= B:
                return p + 1 - t
        cur = add(cur, neg, p)
    return None


def bsgs(target, P, p, bound):
    m = math.isqrt(bound) + 1
    table, cur = {}, None
    for j in range(m):
        table.setdefault(cur, j)
        cur = add(cur, P, p)
    step = mul(m, P, p)
    neg = None if step is None else (step[0], (-step[1]) % p)
    cur = target
    for i in range(m + 1):
        if cur in table:
            v = i * m + table[cur]
            if v < bound:
                return v
        cur = add(cur, neg, p)
    return None


def orbit_points(R, p, beta):
    if R is None:
        return [None]
    x, y = R
    pts = []
    for bx in (x, beta * x % p, beta * beta * x % p):
        pts.append((bx, y))
        pts.append((bx, (-y) % p))
    return pts


def main():
    curves = []
    for k in (16, 18, 20, 24):
        found = 0
        # Sparse c: odd, at most 4 nonzero bits.
        cs = sorted({sum(1 << i for i in comb)
                     for w in (1, 2, 3, 4)
                     for comb in itertools.combinations(range(k), w) if 0 in comb})
        for c in cs:
            if found >= 3:
                break
            p = (1 << k) - c
            if p % 3 != 1 or not is_prime(p):
                continue
            for b in range(1, 60):
                Q = find_point(p, b)
                if Q is None:
                    continue
                r = order_candidate(p, b, Q)
                if r is None or r <= 3 or not is_prime(r):
                    continue
                # Certify #E = r: Q != O, [r]Q = O, r prime => ord(Q)=r, so
                # r | #E; Hasse puts #E in [lo,hi] and 2r > hi, hence #E = r.
                lo = p + 1 - 2 * math.isqrt(p) - 2
                hi = p + 1 + 2 * math.isqrt(p) + 2
                if not (lo <= r <= hi and 2 * r > hi and mul(r, Q, p) is None):
                    continue
                # beta: primitive cube root of unity mod p (p = 1 mod 3).
                g = 2
                while pow(g, (p - 1) // 3, p) == 1:
                    g += 1
                beta = pow(g, (p - 1) // 3, p)
                check(beta != 1 and pow(beta, 3, p) == 1, f"beta k={k} c={c}")
                phi_Q = (beta * Q[0] % p, Q[1])
                m = bsgs(phi_Q, Q, p, r)
                check(m is not None and m != 1, f"m exists k={k} c={c}")
                check((m * m + m + 1) % r == 0, f"m equation k={k} c={c}")
                check(mul(m, Q, p) == phi_Q, f"phi=[m] k={k} c={c}")
                check(r % 6 == 1, f"r=1 mod 6 k={k} c={c}")
                scalars = [1, m, m * m % r, r - 1, r - m, r - m * m % r]
                check(len(set(scalars)) == 6, f"6 distinct scalars k={k} c={c}")
                # Sampled nonzero points: full 6-point orbits, all on curve.
                for s in (1, 2, 3, 5, 7, 11, 100):
                    R = mul(s, Q, p)
                    pts = orbit_points(R, p, beta)
                    check(len(set(pts)) == 6, f"orbit size k={k} c={c} s={s}")
                    for (x, y) in pts:
                        check((y * y - x * x * x - b) % p == 0,
                              f"orbit on curve k={k} c={c}")
                    # Orbit points are exactly the scalar multiples listed.
                    check(set(pts) == {mul(u, R, p) for u in scalars},
                          f"orbit=scalars k={k} c={c} s={s}")
                quotient = (r - 1) // 6
                check(6 * quotient == r - 1, f"quotient k={k} c={c}")
                row = {"k": k, "c": c, "p": p, "b": b, "r": r, "m": m,
                       "beta": beta, "Px": Q[0], "Py": Q[1],
                       "quotient_nonzero": quotient}
                curves.append(row)
                print(json.dumps(row, sort_keys=True))
                found += 1
                break
        check(found == 3, f"3 curves k={k}")
    check(len(curves) == 12, "12 curves total")

    # Exhaustive orbit partition on the smallest certified curve.
    first = curves[0]
    p, b, r, beta = first["p"], first["b"], first["r"], first["beta"]
    points = [None]
    for x in range(p):
        rhs = (pow(x, 3, p) + b) % p
        y = tonelli(rhs, p)
        if y is None:
            continue
        points.append((x, y))
        if y != 0:
            points.append((x, p - y))
    check(len(points) == r, "exhaustive point count = r")
    seen, orbit_sizes = set(), []
    for R in points:
        if R in seen:
            continue
        pts = orbit_points(R, p, beta)
        orbit_sizes.append(len(set(pts)))
        seen.update(pts)
    check(seen == set(points), "orbits partition all points")
    check(orbit_sizes.count(1) == 1, "one identity orbit")
    check(all(s == 6 for s in orbit_sizes if s != 1), "all nonzero orbits size 6")
    check(len(orbit_sizes) == 1 + (r - 1) // 6, "orbit count 1+(r-1)/6")
    exhaustive_orbits = len(orbit_sizes)

    # Companion matrix C = [[0,-1],[1,-1]] of x^2+x+1: non-scalar,
    # C^2 + C + I = 0 over Z, eigenvalues m, m^2 (distinct mod r).
    C = [[0, -1], [1, -1]]

    def matmul(A, B):
        return [[sum(A[i][t] * B[t][j] for t in range(2)) for j in range(2)]
                for i in range(2)]

    C2 = matmul(C, C)
    check(all(C2[i][j] + C[i][j] + (1 if i == j else 0) == 0
              for i in range(2) for j in range(2)), "C^2+C+I=0")
    check(C[0][1] != 0 and C[1][0] != 0, "companion non-scalar off-diagonals")
    check(C[0][0] != C[1][1] or C[0][1] != 0, "companion not scalar matrix")
    m0 = first["m"]
    check(m0 != m0 * m0 % r, "eigenvalues m != m^2 mod r")
    # Eigenvector (1,-m) for eigenvalue m, checked mod r.
    v = (1, (-m0) % r)
    Cv = ((C[0][0] * v[0] + C[0][1] * v[1]) % r,
          (C[1][0] * v[0] + C[1][1] * v[1]) % r)
    check(Cv == (m0 * v[0] % r, m0 * v[1] % r), "companion eigenvector")

    # Pollard-rho birthday baseline, abstract scalar model on the smallest
    # curve: uniform samples a + b*n (mod r), generic vs G6-canonicalised.
    # Collision equations are solved and checked against the planted n.
    # This isolates the set-size effect (r vs (r-1)/6); a concrete
    # equivalence-class walk additionally needs fruitless-cycle handling,
    # which does not change the Theta(sqrt(r)) scale or the sqrt(6) factor.
    us = [1, r - 1, m0, r - m0, m0 * m0 % r, r - m0 * m0 % r]

    def trial(n, quotient, rng):
        seen_map, steps = {}, 0
        while True:
            a, bb = rng.randrange(r), rng.randrange(r)
            s = (a + bb * n) % r
            steps += 1
            if s == 0:
                continue
            if quotient:
                vals = [u * s % r for u in us]
                i = min(range(6), key=lambda i: vals[i])
                s, a, bb = vals[i], a * us[i] % r, bb * us[i] % r
            if s in seen_map:
                a1, b1 = seen_map[s]
                if (bb - b1) % r == 0:
                    return steps, False
                return steps, (a1 - a) * pow(bb - b1, -1, r) % r == n
            seen_map[s] = (a, bb)

    trials = 800
    rng = random.Random(SEED)
    gen, quo, solved = [], [], 0
    for _ in range(trials):
        n = rng.randrange(1, r)
        seed = rng.randrange(1 << 30)
        s, ok = trial(n, False, random.Random(seed))
        gen.append(s)
        solved += ok
        s, ok = trial(n, True, random.Random(seed))
        quo.append(s)
        solved += ok
    gen_mean, quo_mean = statistics.mean(gen), statistics.mean(quo)
    ratio = gen_mean / quo_mean
    theory_gen = math.sqrt(math.pi * r / 2)
    theory_quo = math.sqrt(math.pi * (r - 1) / 12)
    check(solved == 2 * trials, "all rho collisions solve planted n")
    check(abs(gen_mean / theory_gen - 1) < 0.15, "generic mean near theory")
    check(abs(quo_mean / theory_quo - 1) < 0.15, "quotient mean near theory")
    check(2.2 < ratio < 2.7, "ratio near sqrt(6)")

    result = {
        "ok": not VIOLATIONS,
        "seed": SEED,
        "curves": len(curves),
        "k_values": "16,18,20,24",
        "curves_per_k": 3,
        "all_r_prime_gt3": all(is_prime(c_["r"]) and c_["r"] > 3 for c_ in curves),
        "all_r_1_mod_6": all(c_["r"] % 6 == 1 for c_ in curves),
        "all_m_equation": all((c_["m"] ** 2 + c_["m"] + 1) % c_["r"] == 0
                              and c_["m"] != 1 for c_ in curves),
        "exhaustive_points": len(points),
        "exhaustive_orbits": exhaustive_orbits,
        "nonzero_orbit_size": 6,
        "quotient_formula": "(r-1)/6",
        "companion_non_scalar": True,
        "rho_trials_each": trials,
        "rho_generic_mean": round(gen_mean, 2),
        "rho_quotient_mean": round(quo_mean, 2),
        "rho_ratio": round(ratio, 4),
        "sqrt6": round(math.sqrt(6), 4),
        "rho_solved": solved,
        "violations": len(VIOLATIONS),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    if VIOLATIONS:
        raise SystemExit("violations: " + "; ".join(VIOLATIONS[:20]))


if __name__ == "__main__":
    main()
