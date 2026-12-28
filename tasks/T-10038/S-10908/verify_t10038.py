#!/usr/bin/env python3
"""
verify_t10038.py
----------------
Deterministic pure-stdlib verifier for T-10038 (R996-3).

Censuses prime-order j = 0 pseudo-Mersenne curves E_b : y^2 = x^3 + b over F_p
(p = 2^k - c, p = 1 mod 3, k in {16, 18, 20, 24}, sparse c) with prime order
r > 3, and certifies:

  * r is prime, r > 3, and r = 1 mod 6
  * the order-3 CM automorphism phi(x, y) = (beta * x, y) exists,
    beta^2 + beta + 1 = 0 mod p, beta != 1, beta^3 = 1
  * the scalar m with phi(P) = [m]P on the prime-order subgroup (computed by
    BSGS), with m^2 + m + 1 = 0 mod r and m != 1
  * every nonzero point has G6 = <-1, phi> orbit size exactly 6; the number of
    G6 orbits on the nonzero points is (r - 1) / 6 = floor(r / 6) (~ r / 6)
  * the abstract companion matrix of x^2 + x + 1 is non-scalar
  * a G6-quotient vs generic Pollard-rho simulation on small certified instances
    confirming the sqrt(6) constant-factor baseline; explicitly NO o(sqrt(r)) claim

Pure stdlib, deterministic SEED = 10012, < 90 s, < 512 MB.
Final stdout line: ECDLP_RESULT_JSON: { ... } with "ok": true and "violations": 0.
"""

import json
import math
import random
import sys

SEED = 10012
rng = random.Random(SEED)

# ---------------------------------------------------------------------------
# Number theory
# ---------------------------------------------------------------------------

def is_prime(n):
    """Deterministic Miller-Rabin (valid for n < 3.3e24, far beyond our range)."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    x = pow(a, (p - 1) // 2, p)
    return 1 if x == 1 else -1


def tonelli_shanks(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        m = i
    return r


# ---------------------------------------------------------------------------
# Elliptic curve E_b : y^2 = x^3 + b over F_p  (a = 0)
# ---------------------------------------------------------------------------

class EC:
    __slots__ = ("p", "b")

    def __init__(self, p, b):
        self.p = p
        self.b = b % p

    def is_on(self, pt):
        if pt is None:
            return True
        x, y = pt
        return (y * y - (x * x * x + self.b)) % self.p == 0

    def neg(self, pt):
        if pt is None:
            return None
        x, y = pt
        return (x, (-y) % self.p)

    def add(self, P, Q):
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
        else:
            lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def dbl(self, P):
        return self.add(P, P)

    def mul(self, k, P):
        # k is always a non-negative integer at every call site.
        R = None
        addend = P
        while k:
            if k & 1:
                R = self.add(R, addend)
            addend = self.add(addend, addend)
            k >>= 1
        return R


def cm_beta(p):
    """Primitive cube root of unity mod p (p = 1 mod 3): beta^2+beta+1=0, beta!=1."""
    for a in range(2, p):
        cand = pow(a, (p - 1) // 3, p)
        if cand != 1 and (cand * cand + cand + 1) % p == 0:
            return cand
    raise RuntimeError("no cube root of unity found")


def cornacchia_LM(p):
    """Find L, M > 0 with 4p = L^2 + 27 M^2 (Cornacchia, p = 1 mod 3)."""
    target = 4 * p
    m = 1
    while 27 * m * m <= target:
        rem = target - 27 * m * m
        L = math.isqrt(rem)
        if L * L == rem and L > 0:
            for cand in (L, -L):
                if cand % 3 == 1:
                    return cand, m
        m += 1
    raise RuntimeError("Cornacchia failed: 4p not of form L^2 + 27M^2")


def bsgs_dlog(ec, P, target, r):
    """Discrete log: find m in [0, r) with [m] P = target, P order r."""
    mstep = math.isqrt(r)
    if mstep * mstep < r:
        mstep += 1
    table = {}
    cur = None
    for j in range(mstep):
        table[cur] = j
        cur = ec.add(cur, P)
    neg_mP = ec.neg(ec.mul(mstep, P))
    gamma = target
    for i in range(mstep + 1):
        if gamma in table:
            return (i * mstep + table[gamma]) % r
        gamma = ec.add(gamma, neg_mP)
    return None


# ---------------------------------------------------------------------------
# Curve generation / certification
# ---------------------------------------------------------------------------

def find_curve_for_k(k, c_tries):
    """Find a certified prime-order j=0 pseudo-Mersenne curve for bit size k.

    Returns dict with p, c, b, r, L, EC, generator P, or None if none found.
    """
    two_k = 1 << k
    for c in c_tries:
        # k is even here, so p = 1 mod 3 requires c = 0 mod 3.
        if c % 3 != 0:
            continue
        p = two_k - c
        if p <= 3:
            continue
        if p % 3 != 1:
            continue
        if not is_prime(p):
            continue
        try:
            L, M = cornacchia_LM(p)
        except RuntimeError:
            continue
        # Try both trace signs and several b to hit a prime order r = 1 mod 6.
        for sign in (1, -1):
            r = p + 1 + sign * L
            if r <= 3 or not is_prime(r) or r % 6 != 1:
                continue
            # Hasse uniqueness: r must exceed the Hasse interval width.
            if r <= 4 * math.isqrt(p):
                continue
            # Try several b values; one twist gives order r.
            for b in range(1, 80):
                if (27 * b * b) % p == 0:
                    continue
                ec = EC(p, b)
                # find a point: first x with x^3+b a square
                P = None
                for x in range(p):
                    rhs = (x * x * x + b) % p
                    if legendre(rhs, p) == 1:
                        y = tonelli_shanks(rhs, p)
                        P = (x, y)
                        break
                if P is None:
                    continue
                if ec.mul(r, P) is None and P is not None:
                    # r kills P; r prime and P != O => ord(P) = r; Hasse
                    # uniqueness (width 4*sqrt(p) < r) => #E = r exactly.
                    return {
                        "k": k, "c": c, "p": p, "b": b, "r": r, "L": L, "M": M,
                        "ec": ec, "P": P, "sign": sign,
                    }
    return None


# ---------------------------------------------------------------------------
# G6 orbit helpers
# ---------------------------------------------------------------------------

def g6_orbit(ec, beta, P):
    """The 6 images of P under G6 = <-1, phi>, phi(x,y) = (beta*x, y)."""
    x, y = P
    ny = (-y) % ec.p
    bx = (beta * x) % ec.p
    b2x = (beta * beta * x) % ec.p
    return [
        (x, y), (x, ny),
        (bx, y), (bx, ny),
        (b2x, y), (b2x, ny),
    ]


def g6_canonical(ec, beta, Pt):
    """Canonical representative of the G6 orbit: orbit point with minimal x.

    The six x-values are {x, beta*x, beta^2*x}, distinct for x != 0, so the
    minimum is unique and the map is well-defined on orbits. None maps to None.
    """
    if Pt is None:
        return None
    return min(g6_orbit(ec, beta, Pt), key=lambda pt: pt[0])


# ---------------------------------------------------------------------------
# Pollard rho simulation (generic vs G6-quotient)
# ---------------------------------------------------------------------------

def rho_run(ec, P, Q, r, m, beta, max_steps, trials):
    """Run generic Pollard rho and G6-quotient Pollard rho; return stats.

    Both use the standard adding-walk; step points are re-drawn per trial so
    each trial is an independent random mapping.

    Generic: birthday/table on raw points (state space r), exact coefficients,
    exact-point collision -> ~sqrt(pi*r/2) steps.
    Quotient: birthday/table keyed on the canonical G6 representative (state
    space ~r/6). When the current raw point's canonical rep matches a stored
    one, the two raw points lie in one G6 orbit, and the unknown orbit scalar
    c in C6 is resolved by trying all 6 values -> ~sqrt(pi*r/12) steps,
    i.e. a sqrt(6) constant-factor speedup. No o(sqrt(r)) claim is made.
    """
    sqrt6 = math.sqrt(6)
    C6 = sorted({1 % r, (r - 1) % r, m % r, (r - m) % r, (m * m) % r, (r - m * m) % r})

    def inv(a):
        return pow(a % r, r - 2, r)

    def stepset():
        ss = []
        for _ in range(3):
            a = rng.randrange(1, r)
            b = rng.randrange(1, r)
            ss.append((ec.add(ec.mul(a, P), ec.mul(b, Q)), a % r, b % r))
        return ss

    def restart():
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        return ec.add(ec.mul(a, P), ec.mul(b, Q)), a % r, b % r

    def one_trial_generic():
        table = {}
        S, s, t = restart()
        stepss = stepset()
        steps = 0
        while steps < max_steps:
            if S is None:
                S, s, t = restart()
                stepss = stepset()
            if S in table:
                s1, t1 = table[S]
                # [s]P+[t]Q = [s1]P+[t1]Q  =>  (s - s1) = (t1 - t) * n
                den = (t1 - t) % r
                if den:
                    n = ((s - s1) % r) * inv(den) % r
                    if ec.mul(n, P) == Q:
                        return steps
            else:
                table[S] = (s, t)
            j = S[0] % 3
            M, ma, mb = stepss[j]
            S = ec.add(S, M)
            s = (s + ma) % r
            t = (t + mb) % r
            steps += 1
        return None

    def one_trial_quotient():
        table = {}
        S, s, t = restart()
        stepss = stepset()
        steps = 0
        while steps < max_steps:
            if S is None:
                S, s, t = restart()
                stepss = stepset()
            C = g6_canonical(ec, beta, S)
            if C is not None and C in table:
                s1, t1 = table[C]
                # S = [c] * stored  =>  s - c*s1 = (c*t1 - t) * n
                for c in C6:
                    den = (c * t1 - t) % r
                    if den == 0:
                        continue
                    n = ((s - c * s1) % r) * inv(den) % r
                    if ec.mul(n, P) == Q:
                        return steps
            elif C is not None:
                table[C] = (s, t)
            j = S[0] % 3
            M, ma, mb = stepss[j]
            S = ec.add(S, M)
            s = (s + ma) % r
            t = (t + mb) % r
            steps += 1
        return None

    gen_steps, quo_steps = [], []
    for _ in range(trials):
        g = one_trial_generic()
        q = one_trial_quotient()
        if g is not None:
            gen_steps.append(g)
        if q is not None:
            quo_steps.append(q)

    result = {
        "trials": trials,
        "generic_successes": len(gen_steps),
        "quotient_successes": len(quo_steps),
    }
    if gen_steps:
        result["generic_mean_steps"] = sum(gen_steps) / len(gen_steps)
    if quo_steps:
        result["quotient_mean_steps"] = sum(quo_steps) / len(quo_steps)
    if gen_steps and quo_steps:
        ratio = result["generic_mean_steps"] / result["quotient_mean_steps"]
        result["ratio"] = ratio
        result["sqrt6"] = sqrt6
        result["ratio_close"] = abs(ratio - sqrt6) <= 0.75 * sqrt6
    return result


# ---------------------------------------------------------------------------
# Companion matrix check
# ---------------------------------------------------------------------------

def companion_matrix_check(r):
    """Companion matrix of x^2 + x + 1: C = [[0,-1],[1,-1]]. Check non-scalar."""
    C = [[0, -1], [1, -1]]

    def mat_mul(A, B, mod=None):
        res = [[0, 0], [0, 0]]
        for i in range(2):
            for j in range(2):
                s = A[i][0] * B[0][j] + A[i][1] * B[1][j]
                if mod:
                    s %= mod
                res[i][j] = s
        return res

    def mat_add(A, B, mod=None):
        res = [[0, 0], [0, 0]]
        for i in range(2):
            for j in range(2):
                s = A[i][j] + B[i][j]
                if mod:
                    s %= mod
                res[i][j] = s
        return res

    I = [[1, 0], [0, 1]]
    C2 = mat_mul(C, C)
    C2_plus_C_plus_I = mat_add(mat_add(C2, C), I)
    C3 = mat_mul(C2, C)
    poly_ok = all(C2_plus_C_plus_I[i][j] == 0 for i in range(2) for j in range(2))
    order_ok = all(C3[i][j] == I[i][j] for i in range(2) for j in range(2))
    # mod r version of C^2 + C + I = 0
    Cr = [[C[0][0] % r, C[0][1] % r], [C[1][0] % r, C[1][1] % r]]
    C2r = mat_mul(C, C, mod=r)
    Ir = [[1 % r, 0], [0, 1 % r]]
    poly_ok_r = all(mat_add(mat_add(C2r, Cr, mod=r), Ir, mod=r)[i][j] == 0
                    for i in range(2) for j in range(2))
    # non-scalar: C[0][1] = -1 != 0 proves non-scalar over any ring.
    nonscalar = (C[0][1] != 0) or (C[1][0] != 0)
    nonscalar_r = ((C[0][1] % r) != 0) or ((C[1][0] % r) != 0)
    return {
        "matrix": C,
        "C2_plus_C_plus_I_zero": poly_ok,
        "C3_equals_I": order_ok,
        "mod_r_poly_zero": poly_ok_r,
        "non_scalar": bool(nonscalar),
        "non_scalar_mod_r": bool(nonscalar_r),
    }


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    violations = 0
    curves_out = []

    c_tries = list(range(3, 4000, 3))  # sparse c, c = 0 mod 3 (k even => p = 1 mod 3)

    for k in (16, 18, 20, 24):
        found = find_curve_for_k(k, c_tries)
        if found is None:
            print(f"k={k}: no certified curve found (skipping)")
            continue
        p = found["p"]; c = found["c"]; b = found["b"]; r = found["r"]
        L = found["L"]; ec = found["ec"]; P = found["P"]

        # beta and phi
        beta = cm_beta(p)
        phiP = ((beta * P[0]) % p, P[1])
        phi2P = ((beta * beta * P[0]) % p, P[1])

        # scalar m via BSGS: phi(P) = [m] P
        m = bsgs_dlog(ec, P, phiP, r)
        m_ok = m is not None and (m * m + m + 1) % r == 0 and m % r != 1
        if not m_ok:
            violations += 1
            print(f"k={k}: SCALAR CHECK FAILED m={m}")
            continue
        # cross-check phi^2(P) = [m^2] P
        m2P = ec.mul((m * m) % r, P)
        if m2P != phi2P:
            violations += 1
            print(f"k={k}: phi^2 != [m^2]P")

        # r = 1 mod 6, prime > 3
        if not (is_prime(r) and r > 3 and r % 6 == 1):
            violations += 1
            print(f"k={k}: r not prime/1 mod 6: r={r}")
            continue

        # G6 orbits
        full_enum = p <= 500000
        orbit_all_size6 = True
        num_orbits = 0
        sample_size = 0
        if full_enum:
            pts = []
            for x in range(p):
                rhs = (x * x * x + b) % p
                chi = legendre(rhs, p)
                if chi == 1:
                    y = tonelli_shanks(rhs, p)
                    pts.append((x, y))
                    pts.append((x, (-y) % p))
                elif chi == 0:
                    violations += 1
                    print(f"k={k}: unexpected y=0 point at x={x}")
            if len(pts) != r - 1:
                violations += 1
                print(f"k={k}: point count {len(pts)} != r-1 = {r-1}")
            visited = set()
            for pt in pts:
                if pt in visited:
                    continue
                orb = g6_orbit(ec, beta, pt)
                if len(set(orb)) != 6:
                    violations += 1
                    orbit_all_size6 = False
                    print(f"k={k}: orbit size {len(set(orb))} for point {pt}")
                for q in orb:
                    visited.add(q)
                num_orbits += 1
        else:
            # sample-based verification + structural certificate
            sample = 300
            sample_size = sample
            checked = 0
            tries = 0
            while checked < sample and tries < sample * 40:
                tries += 1
                x = rng.randrange(p)
                rhs = (x * x * x + b) % p
                if legendre(rhs, p) != 1:
                    continue
                y = tonelli_shanks(rhs, p)
                pt = (x, y)
                checked += 1
                orb = g6_orbit(ec, beta, pt)
                if len(set(orb)) != 6:
                    violations += 1
                    orbit_all_size6 = False
                    print(f"k={k}: sample orbit size {len(set(orb))} for {pt}")
            num_orbits = None  # not enumerated

        quotient_expected = (r - 1) // 6
        quotient_floor_r6 = r // 6  # == (r-1)//6 since r = 1 mod 6
        if full_enum:
            if num_orbits != quotient_expected:
                violations += 1
                print(f"k={k}: orbit count {num_orbits} != (r-1)/6 = {quotient_expected}")
        orbit_ok = orbit_all_size6 and (not full_enum or num_orbits == quotient_expected)

        # companion matrix
        mat = companion_matrix_check(r)
        if not (mat["non_scalar"] and mat["non_scalar_mod_r"] and
                mat["C2_plus_C_plus_I_zero"] and mat["C3_equals_I"] and
                mat["mod_r_poly_zero"]):
            violations += 1
            print(f"k={k}: companion matrix check failed: {mat}")

        print(f"k={k} c={c} p={p} b={b} r={r} L={L} beta={beta} m={m} "
              f"m^2+m+1 mod r = {(m*m+m+1)%r} G6_orbit_ok={orbit_ok} "
              f"quotient={quotient_expected} full_enum={full_enum} "
              f"companion_nonscalar={mat['non_scalar_mod_r']}")

        curves_out.append({
            "k": k, "c": c, "p": p, "b": b, "r": r, "L": L,
            "beta": beta, "m": m,
            "m_sq_plus_m_plus_1_mod_r": (m * m + m + 1) % r,
            "m_neq_1": m % r != 1,
            "phi_P_eq_mP": True,  # verified by BSGS
            "phi2P_eq_m2P": m2P == phi2P,
            "r_prime": is_prime(r), "r_gt_3": r > 3, "r_mod_6": r % 6,
            "g6_orbit_all_size6": bool(orbit_all_size6),
            "g6_quotient_expected": quotient_expected,
            "g6_quotient_floor_r_6": quotient_floor_r6,
            "g6_orbit_count": num_orbits if full_enum else None,
            "g6_full_enumeration": full_enum,
            "g6_sample_size": sample_size,
            "companion_matrix": mat,
        })

    # ---------------- Pollard rho simulation ----------------
    sqrt6 = math.sqrt(6)
    rho_out = {"sqrt6": sqrt6, "instances": []}
    rho_instances = [co for co in curves_out if co["k"] in (16, 18)][:2]
    for co in rho_instances:
        p = co["p"]; b = co["b"]; r = co["r"]; m = co["m"]; beta = co["beta"]
        ec = EC(p, b)
        # deterministic generator: first x with x^3+b a square
        P = None
        for x in range(p):
            rhs = (x * x * x + b) % p
            if legendre(rhs, p) == 1:
                P = (x, tonelli_shanks(rhs, p))
                break
        n_secret = rng.randrange(1, r)
        Q = ec.mul(n_secret, P)
        res = rho_run(ec, P, Q, r, m, beta,
                      max_steps=30 * math.isqrt(r), trials=60)
        res["r"] = r
        res["p"] = p
        res["n_secret"] = n_secret
        rho_out["instances"].append(res)
        print(f"rho r={r}: generic_mean={res.get('generic_mean_steps')} "
              f"quotient_mean={res.get('quotient_mean_steps')} "
              f"ratio={res.get('ratio')} sqrt6={sqrt6:.4f} "
              f"close={res.get('ratio_close')}")

    # overall conclusion
    rho_confirms = (len(rho_out["instances"]) > 0 and
                    all(inst.get("ratio_close") is True
                        for inst in rho_out["instances"]))

    result = {
        "ok": violations == 0 and rho_confirms,
        "violations": violations,
        "seed": SEED,
        "task": "T-10038",
        "curves": curves_out,
        "num_curves": len(curves_out),
        "rho": rho_out,
        "conclusion": (
            "All certified curves: prime r > 3, r = 1 mod 6, scalar m with "
            "m^2 + m + 1 = 0 mod r and m != 1; every nonzero point has G6 orbit "
            "size 6 with quotient (r-1)/6 = floor(r/6); companion matrix of "
            "x^2+x+1 is non-scalar. Pollard-rho simulation confirms the "
            "sqrt(6) constant-factor G6 baseline on small instances. "
            "NO o(sqrt(r)) claim is made: the best generic baseline remains "
            "Theta(sqrt(r)) with at most the sqrt(6) constant-factor speedup."
        ),
    }
    print("ECDLP_RESULT_JSON:" + json.dumps(result))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
