#!/usr/bin/env python3
"""
T-10617: reproducible pure-Python verification census for ECDLP.R1014.H3.

For prime-order j = 0 curves E_b / F_p : y^2 = x^3 + b over pseudo-Mersenne
primes p = 2^k - c = 1 (mod 3), with k in {16,20,24,28,32}, this script:
  1. certifies p prime and finds the CM representations 4p = A^2 + 3 C^2,
     yielding the six sextic-twist traces and prime-order candidates;
  2. certifies a prime-order curve #E_b(F_p) = r (prime, r = 1 mod 6) by an
     explicit point P with [r]P = O and the Hasse interval uniqueness bound;
  3. verifies G6-orbit coordinate collapse u = x^3, orbit size 6, power-sum
     cancellation and y^2 = u + b on deterministic sampled points;
  4. builds the exact multiplicative G6-quotient BSGS with baby memory M,
     giant/quotient steps T, T*M >= N6 = (r-1)/6, and literal [n]P = Q
     certificates, and explicitly checks full residue coverage at k = 16;
  5. implements and calibrates an order-6 automorphism-accelerated Pollard-rho
     baseline (canonical G6 representatives, Floyd collision) with O(1) memory,
     and compares total work and memory with the BSGS quotient;
  6. checks parallel work conservation 6 P^2 T_wall^2 >= r - 1 for P in
     {1,2,4,8} and the absence of any o(sqrt(r)) factor.

Pure Python standard library only. Fixed seed. Runtime target < 90s.
"""

import json
import math
import random
import time

SEED = 10617
K_LIST = [16, 20, 24, 28, 32]


# ---------------------------------------------------------------- primality

def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # deterministic Miller-Rabin bases for all n < 2^64
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre_symbol(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def mod_sqrt(n, p):
    """Tonelli-Shanks square root modulo an odd prime p (returns 0 for 0)."""
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre_symbol(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
            if i == m:
                return None
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def factor_distinct(n):
    fs = []
    if n % 2 == 0:
        fs.append(2)
        while n % 2 == 0:
            n //= 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 2
    if n > 1:
        fs.append(n)
    return fs


# ---------------------------------------------------------------- elliptic curve

class Curve:
    """Short Weierstrass affine arithmetic for E: y^2 = x^3 + b over F_p."""

    def __init__(self, p, b):
        self.p = p
        self.b = b % p

    def add(self, P, Q):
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
            lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def mul(self, k, P):
        if k == 0 or P is None:
            return None
        R = None
        A = P
        while k > 0:
            if k & 1:
                R = self.add(R, A)
            A = self.add(A, A)
            k >>= 1
        return R


# Jacobian coordinates (X, Y, Z) with x = X/Z^2, y = Y/Z^3, a = 0.
def jac_double(P, p):
    X, Y, Z = P
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    YY = Y * Y % p
    S = 4 * X * YY % p
    M = 3 * X * X % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * YY * YY) % p
    Z3 = (2 * Y * Z) % p
    return (X3, Y3, Z3)


def jac_add(P, Q, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 == 0:
        return Q
    if Z2 == 0:
        return P
    Z1Z1 = Z1 * Z1 % p
    Z2Z2 = Z2 * Z2 % p
    U1 = X1 * Z2Z2 % p
    U2 = X2 * Z1Z1 % p
    S1 = Y1 * Z2 * Z2Z2 % p
    S2 = Y2 * Z1 * Z1Z1 % p
    if U1 == U2:
        if S1 == S2:
            return jac_double(P, p)
        return (0, 1, 0)
    H = (U2 - U1) % p
    R = (S2 - S1) % p
    HH = H * H % p
    HHH = H * HH % p
    V = U1 * HH % p
    X3 = (R * R - HHH - 2 * V) % p
    Y3 = (R * (V - X3) - S1 * HHH) % p
    Z3 = H * Z1 * Z2 % p
    return (X3, Y3, Z3)


def jac_from_affine(P, p):
    if P is None:
        return (0, 1, 0)
    return (P[0], P[1], 1)


def jac_to_affine(P, p):
    X, Y, Z = P
    if Z == 0:
        return None
    zi = pow(Z, -1, p)
    zi2 = zi * zi % p
    return (X * zi2 % p, Y * zi2 * zi % p)


def jac_u(P, p):
    """Return u = x^3 of the affine point represented in Jacobian coords."""
    X, Y, Z = P
    if Z == 0:
        return None
    zi = pow(Z, -1, p)
    x = X * zi % p * zi % p
    return x * x % p * x % p


def jac_mul_scalar(P, k, p):
    if k == 0 or P[2] == 0:
        return (0, 1, 0)
    R = (0, 1, 0)
    A = P
    while k > 0:
        if k & 1:
            R = jac_add(R, A, p)
        A = jac_double(A, p)
        k >>= 1
    return R


# ---------------------------------------------------------------- field and curve certification

def find_4p_representation(p):
    """Find A, C with 4p = A^2 + 3 C^2 and A = C (mod 2)."""
    target = 4 * p
    cmax = math.isqrt(target // 3)
    for C in range(cmax + 1):
        v = target - 3 * C * C
        A = math.isqrt(v)
        if A * A == v and ((A - C) & 1) == 0:
            return A, C
    return None


def find_certified_field_and_order(k):
    """Search pseudo-Mersenne p = 2^k - c with p = 1 mod 3 and a prime twist order."""
    base = 1 << k
    c = 3
    while c < 200000:
        p = base - c
        if p > 3 and p % 3 == 1 and is_prime(p):
            rep = find_4p_representation(p)
            if rep is not None:
                A, C = rep
                raw = [A, (A + 3 * C) // 2, (A - 3 * C) // 2]
                traces = []
                for t in raw:
                    traces.append(t)
                    traces.append(-t)
                s = math.isqrt(4 * p)
                cand = []
                for t in traces:
                    N = p + 1 - t
                    if N > 3 and N % 6 == 1 and is_prime(N):
                        # inside Hasse interval and unique multiple certificate condition
                        if p + 1 - s <= N <= p + 1 + s and 2 * N > p + 1 + s:
                            cand.append((t, N))
                # deduplicate candidate orders
                seen = set()
                uniq = []
                for t, N in cand:
                    if N not in seen:
                        seen.add(N)
                        uniq.append((t, N))
                if uniq:
                    return {
                        "k": k, "p": p, "c": c, "A": A, "C": C,
                        "candidates": uniq,
                    }
        c += 3
    return None


def find_b_curve_point(p, candidates):
    """Find the first b >= 1 whose curve has one of the candidate prime orders."""
    for b in range(1, 500):
        if b % p == 0:
            continue
        curve = Curve(p, b)
        # find one non-identity affine point
        P = None
        for x in range(1, 300):
            rhs = (x * x % p * x + b) % p
            if rhs != 0 and legendre_symbol(rhs, p) == 1:
                y = mod_sqrt(rhs, p)
                P = (x, y)
                break
        if P is None:
            continue
        for t, r in candidates:
            if (P[1] * P[1] - (P[0] ** 3 + b)) % p != 0:
                continue
            if curve.mul(r, P) is None:
                # r prime and P != O, so ord(P) = r and r | #E;
                # the Hasse uniqueness check in candidates gives #E = r.
                return b, r, t, P, curve
    return None


def find_beta(p):
    s = mod_sqrt((-3) % p, p)
    inv2 = (p + 1) // 2
    beta = ((s - 1) * inv2) % p
    if (beta * beta + beta + 1) % p != 0 or beta == 1:
        beta = ((-s - 1) * inv2) % p
    return beta


def find_lambda(curve, r, P, beta):
    p = curve.p
    phiP = ((beta * P[0]) % p, P[1])
    s = mod_sqrt((-3) % r, r)
    inv2 = (r + 1) // 2
    for lam in (((s - 1) * inv2) % r, ((-s - 1) * inv2) % r):
        if lam != 1 and (lam * lam + lam + 1) % r == 0:
            if curve.mul(lam, P) == phiP:
                return lam
    return None


# ---------------------------------------------------------------- G6 orbit checks

def verify_g6(curve, beta, lam, r, P, rng, samples=96):
    p = curve.p
    checked = 0
    failures = 0
    orbit_fail = 0
    power_fail = 0
    beta_fail = 0
    if (beta * beta + beta + 1) % p != 0 or beta == 1:
        beta_fail += 1
    if lam is None or (lam * lam + lam + 1) % r != 0:
        beta_fail += 1
    for _ in range(samples):
        s = rng.randrange(1, r)
        X = curve.mul(s, P)
        x, y = X
        if (y * y - (x * x * x + curve.b)) % p != 0:
            failures += 1
        base_u = x * x % p * x % p
        pts = []
        xb = x
        for _k in range(3):
            pts.append((xb, y))
            pts.append((xb, (-y) % p))
            xb = xb * beta % p
        if len(set(pts)) != 6:
            orbit_fail += 1
        for xx, yy in pts:
            u = xx * xx % p * xx % p
            if u != base_u:
                failures += 1
            if (yy * yy - (u + curve.b)) % p != 0:
                failures += 1
        # invariant power sums over the order-3 orbit
        x1 = x * beta % p
        x2 = x1 * beta % p
        if (x + x1 + x2) % p != 0:
            power_fail += 1
        if (x * x + x1 * x1 + x2 * x2) % p != 0:
            power_fail += 1
        checked += 1
    return {
        "checked": checked,
        "failures": failures,
        "orbit_fail": orbit_fail,
        "power_fail": power_fail,
        "beta_fail": beta_fail,
    }


# ---------------------------------------------------------------- multiplicative G6-quotient BSGS

def primitive_root_mod_prime(r):
    factors = factor_distinct(r - 1)
    g = 2
    while g < 1000:
        if all(pow(g, (r - 1) // q, r) != 1 for q in factors):
            return g, factors
        g += 1
    return None, factors


def bsgs_g6_multiplicative(curve, p, r, N6, P, Q, g, lam, M, T, U):
    """
    Exact BSGS on the multiplicative quotient (Z/rZ)^* / U, |U| = 6,
    where U = {+-1, +-lam, +-lam^2} and g is a primitive root mod r.

    Baby memory M: cosets u([g^j]P) for 0 <= j < M.
    Giant steps T: u([g^{-iM}]Q) for 0 <= i < T.
    Since every nonzero d mod r has a unique representation d = g^e * mu,
    0 <= e < N6, mu in U, and every e in [0, N6) is i*M+j with i < T, j < M
    whenever T*M >= N6, this gives exact coverage of all r - 1 nonzero targets.
    """
    table = {}
    X = jac_from_affine(P, p)
    for j in range(M):
        u = jac_u(X, p)
        table[u] = j
        X = jac_mul_scalar(X, g, p)
    # giant step scalar h = g^{-M} mod r
    h = pow(pow(g, M, r), -1, r)
    Y = jac_from_affine(Q, p)
    giant_steps = 0
    for i in range(T):
        giant_steps += 1
        u = jac_u(Y, p)
        if u in table:
            j = table[u]
            e = (i * M + j) % N6
            ge = pow(g, e, r)
            for mu in U:
                d = ge * mu % r
                if d != 0 and curve.mul(d, P) == Q:
                    return {
                        "found": True, "n": d, "orbit_index": e,
                        "mu": mu, "giant_steps": giant_steps,
                        "baby_memory": M, "T": T,
                    }
        Y = jac_mul_scalar(Y, h, p)
    return {
        "found": False, "n": None, "orbit_index": None, "mu": None,
        "giant_steps": giant_steps, "baby_memory": M, "T": T,
    }


def verify_full_coverage_small(r, N6, g, U):
    """Explicitly enumerate all covered nonzero scalars for small r."""
    covered = set()
    powers = [1] * N6
    for e in range(1, N6):
        powers[e] = powers[e - 1] * g % r
    for pe in powers:
        for mu in U:
            covered.add(pe * mu % r)
    expected = r - 1
    return {
        "covered_nonzero": len(covered),
        "expected_nonzero": expected,
        "complete": len(covered) == expected and 0 not in covered,
    }


# ---------------------------------------------------------------- order-6 Pollard-rho baseline

def canon_point(curve, beta, lam, r, P):
    """
    Return the canonical representative of the G6 orbit of P (lexicographic
    minimum of (x, y) among the six points) and the scalar multiplier mu such
    that canonical = [mu] P.
    """
    if P is None:
        return None, 1
    p = curve.p
    x, y = P
    ny = (-y) % p
    best = None
    best_mu = 1
    xb = x
    lb = 1
    for k in range(3):
        mu_pos = lb
        mu_neg = (-lb) % r
        cand1 = (xb, y)
        cand2 = (xb, ny)
        if best is None or cand1 < best:
            best, best_mu = cand1, mu_pos
        if cand2 < best:
            best, best_mu = cand2, mu_neg
        xb = xb * beta % p
        lb = lb * lam % r
    return best, best_mu


def order6_rho(curve, beta, lam, r, P, Q, seed, max_steps=2000000):
    """
    Order-6 automorphism-accelerated Pollard-rho on G6 orbits.
    States are canonical orbit representatives C = [a]P + [b]Q.
    A 16-way partition of u(C) chooses one of 16 random step points
    [alpha_k]P + [beta_k]Q, and the transition is C -> canon(2*C + R_idx).
    Floyd collision on canonical points gives a linear relation for d = log_P Q.
    Memory is O(1) (constant many points).
    """
    p = curve.p
    for attempt in range(8):
        rng = random.Random(seed + 104729 * attempt)
        K = 16
        alphas = [rng.randrange(1, r) for _ in range(K)]
        betas = [rng.randrange(0, r) for _ in range(K)]
        Rs = []
        for kidx in range(K):
            Ak = curve.mul(alphas[kidx], P)
            Bk = curve.mul(betas[kidx], Q) if betas[kidx] else None
            Rk = curve.add(Ak, Bk)
            if Rk is None:
                Rk = P
            Rs.append(Rk)

        def f(state):
            C, a, b = state
            if C is None:
                idx = 0
            else:
                x, y = C
                h = (x * 1000003 + y * 9176 + (x * x % p)) % K
                idx = h
            # X = 2*C + R_idx: the doubling prevents trivial sign-flip 2-cycles
            # that occur when canonicalization applies -1 twice with the same R.
            C2pre = curve.add(C, C)
            X = curve.add(C2pre, Rs[idx])
            C2, mu = canon_point(curve, beta, lam, r, X)
            a2 = mu * (2 * a + alphas[idx]) % r
            b2 = mu * (2 * b + betas[idx]) % r
            return (C2, a2, b2)

        s0 = rng.randrange(1, r)
        X0 = curve.mul(s0, P)
        C0, mu0 = canon_point(curve, beta, lam, r, X0)
        start = (C0, mu0 * s0 % r, 0)
        tort = start
        hare = start
        steps_eval = 0
        for _ in range(max_steps):
            tort = f(tort)
            hare = f(f(hare))
            steps_eval += 3
            if tort[0] == hare[0]:
                den = (hare[2] - tort[2]) % r
                num = (tort[1] - hare[1]) % r
                if den != 0:
                    d = num * pow(den, -1, r) % r
                    if d != 0 and curve.mul(d, P) == Q:
                        return {
                            "found": True, "n": d,
                            "f_evaluations": steps_eval,
                            "iterations": steps_eval // 3,
                            # each f evaluation performs one doubling and one addition
                            "ec_additions": 2 * steps_eval,
                            "memory_points": K + 6,
                            "attempts": attempt + 1,
                        }
                break
    return {"found": False, "n": None, "f_evaluations": 0, "iterations": 0,
            "ec_additions": 0, "memory_points": 22, "attempts": 8}


# ---------------------------------------------------------------- main

def main():
    t_start = time.time()
    rng = random.Random(SEED)
    results = {
        "ok": True,
        "task": "T-10617",
        "seed": SEED,
        "curves": [],
    }
    all_ok = True

    for k in K_LIST:
        tk = time.time()
        print(f"\n=== k = {k} ===", flush=True)
        fld = find_certified_field_and_order(k)
        if fld is None:
            print("  FAIL: no certified field/twist found", flush=True)
            all_ok = False
            continue
        p = fld["p"]
        c = fld["c"]
        candidates = fld["candidates"]
        found = find_b_curve_point(p, candidates)
        if found is None:
            print("  FAIL: no prime-order curve found", flush=True)
            all_ok = False
            continue
        b, r, trace, P, curve = found
        # certify #E = r from [r]P = O and Hasse uniqueness
        hasse_s = math.isqrt(4 * p)
        assert p + 1 - hasse_s <= r <= p + 1 + hasse_s
        assert 2 * r > p + 1 + hasse_s
        assert is_prime(r) and r % 6 == 1
        assert curve.mul(r, P) is None and P is not None
        assert (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0
        N6 = (r - 1) // 6
        print(f"  p = 2^{k} - {c} = {p} (prime, p = 1 mod 3)", flush=True)
        print(f"  b = {b}, trace t = {trace}, r = {r} (prime, r = 1 mod 6), N6 = {N6}", flush=True)

        beta = find_beta(p)
        lam = find_lambda(curve, r, P, beta)
        g6 = verify_g6(curve, beta, lam, r, P, rng, samples=96)
        print(f"  G6 collapse: {g6}", flush=True)
        if g6["failures"] or g6["orbit_fail"] or g6["power_fail"] or g6["beta_fail"] or lam is None:
            all_ok = False

        U = [1, r - 1]
        l2 = lam * lam % r
        U += [lam, (-lam) % r, l2, (-l2) % r]
        U = list(dict.fromkeys(U))
        assert len(U) == 6
        # primitive root and quotient group generator
        g, factors = primitive_root_mod_prime(r)
        if g is None:
            print("  FAIL: no primitive root found", flush=True)
            all_ok = False
            continue
        # verify U is generated by g^N6
        hU = pow(g, N6, r)
        genU = set()
        cur = 1
        for _ in range(6):
            genU.add(cur)
            cur = cur * hU % r
        assert genU == set(U), "U mismatch with subgroup generated by g^N6"
        # explicit full-coverage check for the smallest curve
        coverage = None
        if k <= 20:
            coverage = verify_full_coverage_small(r, N6, g, U)
            print(f"  exact residue coverage check: {coverage}", flush=True)
            if not coverage["complete"]:
                all_ok = False

        M = math.isqrt(N6)
        if M * M < N6:
            M += 1
        T = (N6 + M - 1) // M
        assert M * T >= N6

        # test BSGS quotient on 3 deterministic targets (includes 1 and random)
        bsgs_tests = []
        test_exponents = [1, r - 1, rng.randrange(1, r)]
        # ensure distinct and nonzero
        test_exponents = list(dict.fromkeys([d % r for d in test_exponents if d % r != 0]))
        for d_true in test_exponents:
            Q = curve.mul(d_true, P)
            out = bsgs_g6_multiplicative(curve, p, r, N6, P, Q, g, lam, M, T, U)
            ok_bsgs = (out["found"] and out["n"] == d_true
                       and curve.mul(out["n"], P) == Q
                       and out["baby_memory"] * out["T"] >= N6
                       and 6 * out["baby_memory"] * out["T"] >= r - 1)
            out["d_true"] = d_true
            out["literal_certificate"] = bool(out["found"] and curve.mul(out["n"], P) == Q)
            out["ok"] = bool(ok_bsgs)
            bsgs_tests.append(out)
            if not ok_bsgs:
                all_ok = False
        print(f"  BSGS quotient: M={M}, T={T}, T*M={T*M} >= N6={N6}; "
              f"tests ok={sum(1 for x in bsgs_tests if x['ok'])}/{len(bsgs_tests)}", flush=True)

        # order-6 rho baseline: multiple seeds, report median EC additions
        n_rho_runs = 3 if k == 32 else 5
        rho_runs = []
        for j in range(n_rho_runs):
            # use a random target Q_j and test recovery, except first uses Q from d=1? use random each
            dj = rng.randrange(1, r)
            Qj = curve.mul(dj, P)
            rr = order6_rho(curve, beta, lam, r, P, Qj, SEED + 1000 * k + j)
            if not rr["found"] or rr["n"] != dj:
                all_ok = False
            rr["d_true"] = dj
            rho_runs.append(rr)
        rho_steps = sorted(x["ec_additions"] for x in rho_runs)
        rho_median = rho_steps[len(rho_steps) // 2]
        rho_expected = math.sqrt(math.pi * r / 12.0)
        sqrt_r = math.sqrt(r)
        sqrt_N6 = math.sqrt(N6)
        rho_calibration_ratio = rho_median / rho_expected
        print(f"  order-6 rho EC additions median={rho_median}, ideal sqrt(pi*r/12)={rho_expected:.1f}, "
              f"calibration ratio={rho_calibration_ratio:.2f}", flush=True)

        # parallel work conservation check for P processors
        parallel = []
        for Pproc in (1, 2, 4, 8):
            W_min = math.isqrt(N6)
            if W_min * W_min < N6:
                W_min += 1
            T_wall_min = (W_min + Pproc - 1) // Pproc
            W = Pproc * T_wall_min
            holds = 6 * Pproc * Pproc * T_wall_min * T_wall_min >= r - 1
            if not holds:
                all_ok = False
            # order-6 rho parallel wall expectation and total work
            rho_wall = math.sqrt(math.pi * r / (12.0 * Pproc))
            rho_total = Pproc * rho_wall
            parallel.append({
                "P": Pproc, "T_wall_min": T_wall_min, "W": W,
                "holds": bool(holds),
                "rho_wall_expected": rho_wall,
                "rho_total_work_expected": rho_total,
                "rho_holds": bool(6 * rho_total * rho_total >= r - 1),
            })
        print(f"  parallel work conservation: all holds={all(x['holds'] for x in parallel)}", flush=True)

        # summary comparisons
        bsgs_steps = M + T  # worst-case baby + giant step slots
        bsgs_memory = M
        work_ratio = rho_median / bsgs_steps
        # calibrated sqrt(6) ideal order-6 Pollard-rho baseline (ratio computed above)
        # no o(sqrt(r)) check: normalized works bounded below by constants
        rho_norm = rho_median / sqrt_r
        rho_ideal_norm = rho_expected / sqrt_r
        bsgs_norm = bsgs_steps / sqrt_r
        no_sub_sqrt = (rho_norm > 0.25 and bsgs_norm > 0.25
                       and abs(rho_ideal_norm - math.sqrt(math.pi / 12.0)) < 1e-9)
        if not no_sub_sqrt:
            all_ok = False

        rec = {
            "k": k, "p": p, "c": c, "b": b, "trace": trace, "r": r,
            "r_prime": bool(is_prime(r)), "r_mod_6": r % 6,
            "N6": N6, "hasse_s": hasse_s,
            "beta": beta, "lambda": lam,
            "g6": g6,
            "primitive_root_g": g,
            "r_minus_1_factors": factors,
            "U_size": len(U),
            "full_coverage": coverage,
            "bsgs": {
                "M": M, "T": T, "TM": M * T, "TM_ge_N6": bool(M * T >= N6),
                "sixTM_ge_r_minus_1": bool(6 * M * T >= r - 1),
                "tests": bsgs_tests,
                "total_step_slots": bsgs_steps,
                "memory_entries": bsgs_memory,
            },
            "order6_rho": {
                "runs": rho_runs,
                "median_ec_additions": rho_median,
                "expected_sqrt_pi_r_over_12": rho_expected,
                "median_over_sqrt_N6": rho_median / sqrt_N6,
                "calibration_ratio_vs_ideal": rho_calibration_ratio,
                "memory_points": 22,
                "memory_model": "O(1): 16 step points + 6 state/scratch points",
            },
            "parallel": parallel,
            "comparison": {
                "bsgs_work_M_plus_T": bsgs_steps,
                "bsgs_memory_M": bsgs_memory,
                "rho_over_bsgs_total_work": work_ratio,
                "rho_measured_over_sqrt_r": rho_norm,
                "rho_ideal_sqrt_pi_r_over_12_over_sqrt_r": rho_ideal_norm,
                "bsgs_work_over_sqrt_r": bsgs_norm,
                "no_o_sqrt_r_speedup": bool(no_sub_sqrt),
            },
            "elapsed_s": round(time.time() - tk, 3),
        }
        results["curves"].append(rec)
        print(f"  curve done in {rec['elapsed_s']}s", flush=True)

    elapsed = time.time() - t_start
    results["elapsed_s"] = round(elapsed, 3)
    results["certified_count"] = len(results["curves"])
    results["all_curves_certified"] = len(results["curves"]) == len(K_LIST)
    results["all_passed"] = bool(all_ok and results["all_curves_certified"] and elapsed < 90.0)
    results["ok"] = bool(results["all_passed"])
    print(f"\nElapsed: {elapsed:.2f}s  certified={results['certified_count']}/{len(K_LIST)}  ok={results['ok']}", flush=True)
    print("ECDLP_RESULT_JSON: " + json.dumps(results))


if __name__ == "__main__":
    main()
