#!/usr/bin/env python3
"""
T-9572: Empirical test of Velu 3-isogeny ECDLP transfer exactness and
Pollard-rho step-count invariance on j=0 curves E_b -> E_{-27b}.

Pure Python standard library, deterministic seeding.  All claims are computed
at runtime from the certified curve table below (the table was generated
offline with the j=0 trace formula 4p = A^2 + 27B^2 and is re-verified here:
primality, b square, #E_b = 3r, r prime in [2^13,2^16], generator order r).

Curves: E_b: y^2 = x^3 + b over F_p, p == 1 mod 3, b = c^2 a square,
#E_b(F_p) = 3r with r prime.  The rational 3-torsion is K = {O,(0,c),(0,-c)}.
Velu 3-isogeny phi: E_b -> E_{-27b},
    phi(x,y) = ((x^3+4b)/x^2, y*(x^3-8b)/x^3).
Dual phi_hat: E_{-27b} -> E_{729b} is the same formula with b -> -27b,
and (x,y) -> (9x,27y) is the scaling isomorphism E_b -> E_{729b}.
Expected identity: phi_hat(phi(P)) == (9*[3]P.x, 27*[3]P.y).
"""
import json
import math
import random
import statistics

# ---------------------------------------------------------------- curve algebra
def inv(a, p):
    return pow(a % p, -1, p)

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
        m = (3 * x1 * x1) % p * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) % p * inv((x2 - x1) % p, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)

def mul(k, P, p):
    R = None
    while k > 0:
        if k & 1:
            R = add(R, P, p)
        P = add(P, P, p)
        k >>= 1
    return R

def oncurve(P, p, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0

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

def count_points(p, b):
    """#E_b(F_p) by summing Legendre symbols (p ~ 1e5, trivial)."""
    n = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            n += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            n += 2
    return n

def velu3(P, b, p):
    """phi: E_b -> E_{-27b}; None on the kernel points (0, +/-c)."""
    if P is None:
        return None
    x, y = P
    if x % p == 0:
        return None
    nx = (x * x * x + 4 * b) % p * inv(x * x % p, p) % p
    ny = (y * ((x * x * x - 8 * b) % p) % p) * pow(x, -3, p) % p
    return (nx, ny)

def scale_to_729(P, p):
    """Scaling isomorphism E_b -> E_{729b}: (x,y) -> (9x,27y)."""
    if P is None:
        return None
    return ((9 * P[0]) % p, (27 * P[1]) % p)

# ---------------------------------------------------------------- certified curve table
# Generated offline with 4p = A^2 + 27B^2 (j=0 trace formula); verified below.
CURVES = [
    (100129, 25),
    (100153, 4),
    (100207, 4),
    (100213, 4),
    (100237, 9),
    (100267, 25),
]

def find_generator(p, b, r, seed=0):
    rng = random.Random(seed)
    for _ in range(200000):
        Q = (rng.randrange(p), rng.randrange(p))
        if not oncurve(Q, p, b):
            continue
        Q3 = mul(3, Q, p)
        if Q3 is not None and mul(r, Q3, p) is None:
            return Q3  # exact order r (Q3 != O)
    return None

# ---------------------------------------------------------------- Pollard rho (r-adding, L=32)
def rho_solve(P, Q, r, p, seed, L=32, max_iter=200000):
    """L=32 r-adding Pollard-rho collision solver.

    Walk R = a*P + b*Q with bucketed additive updates (u,v) chosen from x(R) mod L.
    A collision R == R0 gives (a-a0)P + (b-b0)Q = O, hence
    Q = (a0-a)*(b-b0)^{-1} P mod r when b != b0.  Full-state repeats (db==0)
    restart with a fresh seed/start multiplier; negligible for r ~ 2^15.
    """
    it = 0
    for attempt in range(30):
        rng = random.Random(seed + attempt * 7919)
        steps = [(rng.randrange(1, r), rng.randrange(0, r)) for _ in range(L)]
        s0 = attempt + 1
        a, b = s0 % r, 0
        R = mul(s0, P, p)
        seen = {R: (a, b)}
        it = 0
        while it < max_iter:
            it += 1
            k = R[0] % L if R is not None else 0
            u, v = steps[k]
            R = add(add(R, mul(u, P, p), p), mul(v, Q, p), p)
            a = (a + u) % r
            b = (b + v) % r
            if R in seen:
                a0, b0 = seen[R]
                da = (a - a0) % r
                db = (b - b0) % r
                if db != 0:
                    n = (-da) * pow(db, -1, r) % r
                    return n, it
                break  # full state repeat, restart with new seed/start
            seen[R] = (a, b)
    return None, it

# ---------------------------------------------------------------- main experiment
def main():
    rng = random.Random(20240517)
    per_curve = []
    total_instances = 0
    total_assertions = 0
    violations = 0
    exact_recoveries = 0
    total_solves = 0
    steps_b, steps_phi = [], []

    for idx, (p, b) in enumerate(CURVES):
        assert is_prime(p) and p % 3 == 1
        assert pow(b, (p - 1) // 2, p) == 1, "b not a square"
        n = count_points(p, b)
        assert n % 3 == 0, "order not divisible by 3"
        r = n // 3
        assert is_prime(r) and 2 ** 13 <= r <= 2 ** 16, "r not prime in range"
        P = find_generator(p, b, r, seed=1000 + idx)
        assert P is not None and mul(r, P, p) is None

        b2 = (-27 * b) % p
        b3 = (729 * b) % p
        phiP = velu3(P, b, p)
        assert oncurve(phiP, p, b2)

        # 100 random scalars per curve, with n=1 forced in (criterion (c) for P)
        scalars = [rng.randrange(1, r) for _ in range(100)]
        if 1 not in scalars:
            scalars[0] = 1
        for nn in scalars:
            Pn = mul(nn, P, p)
            lhs1 = velu3(Pn, b, p)                 # phi(nP) in E_{-27b}
            rhs1 = mul(nn, phiP, p)                 # n*phi(P)
            if not oncurve(lhs1, p, b2):            # (a) codomain
                violations += 1
            if lhs1 != rhs1:                       # (b) homomorphism
                violations += 1
            lhs2 = velu3(lhs1, b2, p)               # phi_hat(phi(nP)) in E_{729b}
            rhs2 = scale_to_729(mul(3 * nn % r, P, p), p)  # scaling([3]nP)
            if lhs2 != rhs2:                       # (c) dual composition
                violations += 1
            total_instances += 1
            total_assertions += 3
        # explicit criterion (c) for P itself (n=1), one dual application
        if velu3(phiP, b2, p) != scale_to_729(mul(3, P, p), p):
            violations += 1
            total_instances += 1
            total_assertions += 1

        # 30 deterministically seeded solves per side per curve
        sb, sph = [], []
        for _ in range(30):
            nn = rng.randrange(1, r)
            Q = mul(nn, P, p)
            n_rec, st = rho_solve(P, Q, r, p, rng.randrange(1 << 30))
            assert n_rec == nn, ("E_b dlog mismatch", p, nn, n_rec)
            exact_recoveries += 1
            total_solves += 1
            sb.append(st)

            Q2 = velu3(Q, b, p)
            assert Q2 == mul(nn, phiP, p)
            n_rec2, st2 = rho_solve(phiP, Q2, r, p, rng.randrange(1 << 30))
            assert n_rec2 == nn, ("E_{-27b} dlog mismatch", p, nn, n_rec2)
            exact_recoveries += 1
            total_solves += 1
            sph.append(st2)
        steps_b.extend(sb)
        steps_phi.extend(sph)
        per_curve.append({
            "p": p, "b": b, "r": r,
            "mean_steps_Eb": statistics.mean(sb),
            "mean_steps_Eiso": statistics.mean(sph),
            "ratio": statistics.mean(sph) / statistics.mean(sb),
        })

    # pooled statistics
    mb, mphi = statistics.mean(steps_b), statistics.mean(steps_phi)
    sb_sd, sph_sd = statistics.stdev(steps_b), statistics.stdev(steps_phi)
    nb, nph = len(steps_b), len(steps_phi)
    se = math.sqrt(sb_sd * sb_sd / nb + sph_sd * sph_sd / nph)
    diff = mphi - mb
    welch_t = diff / se if se > 0 else float("nan")
    df = (sb_sd * sb_sd / nb + sph_sd * sph_sd / nph) ** 2 / (
        (sb_sd * sb_sd / nb) ** 2 / (nb - 1) + (sph_sd * sph_sd / nph) ** 2 / (nph - 1)
    ) if nb > 1 and nph > 1 else float("nan")
    mean_curve_ratio = statistics.mean(c["ratio"] for c in per_curve)
    pooled_ratio = mphi / mb if mb else None

    ok = (violations == 0 and exact_recoveries == total_solves)
    print("curves_tested:", len(CURVES))
    print("scalar_instances:", total_instances, "assertions:", total_assertions,
          "violations:", violations)
    print("rho_solves:", total_solves, "exact_recoveries:", exact_recoveries)
    for c in per_curve:
        print(f"  p={c['p']} b={c['b']} r={c['r']} "
              f"mean_Eb={c['mean_steps_Eb']:.1f} mean_Eiso={c['mean_steps_Eiso']:.1f} "
              f"ratio={c['ratio']:.4f}")
    print(f"pooled: mean_Eb={mb:.2f} mean_Eiso={mphi:.2f} "
          f"ratio_of_means={pooled_ratio:.4f} mean_per_curve_ratio={mean_curve_ratio:.4f}")
    print(f"Welch t={welch_t:.4f} df={df:.2f} z={welch_t:.4f} "
          f"|z|<2: {abs(welch_t) < 2}")
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": ok}))

if __name__ == "__main__":
    main()
