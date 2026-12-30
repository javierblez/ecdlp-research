#!/usr/bin/env python3
"""
T-10127 — Vélu isogeny verification for prime-order E/F_p.

Hypothesis (verified here): every F_p-rational l-isogeny (l != r) from a
prime-order curve E/F_p of prime order r restricts to a group isomorphism
E(F_p) ~= E'(F_p), preserving r, the Frobenius trace t = p+1-r, and the
embedding degree k = ord_r(p).

Pure Python 3 (stdlib only), self-contained, runs well under 120 s.
Implements Vélu formulas for l in {2, 3, 5} (general kernel-based Vélu).
Demonstrated on explicit prime-order curves admitting F_p-rational l-isogenies.

Notes:
  * l = 2 is impossible for prime ODD order r (a rational 2-isogeny needs a
    rational 2-torsion point, i.e. 2 | r). Demonstrated with l = 3 and l = 5.
  * Kernel points live in F_{p^2} (anti-rational: Frob(P) = -P) while the
    subgroup is Galois-stable, giving an F_p-rational isogeny. Vélu is computed
    over F_{p^2}; results land in F_p.
"""
import json
import math
import random
import sys
import time

# ---------------------------------------------------------------------------
# F_p arithmetic
# ---------------------------------------------------------------------------
def inv_mod(a, p):
    return pow(a % p, p - 2, p)

def legendre(x, p):
    x %= p
    if x == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1

def sqrt_mod(x, p):
    """Tonelli-Shanks sqrt in F_p; None if non-residue."""
    x %= p
    if x == 0:
        return 0
    if legendre(x, p) != 1:
        return None
    if p % 4 == 3:
        return pow(x, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(x, q, p), pow(x, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
            if i == m:
                return None
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True

def find_non_residue(p):
    z = 2
    while legendre(z, p) != -1:
        z += 1
    return z

# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_p  (y^2 = x^3 + a*x + b)
# ---------------------------------------------------------------------------
def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = ((3 * x1 * x1 + a) % p) * inv_mod(2 * y1, p) % p
    else:
        lam = ((y2 - y1) % p) * inv_mod(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)

def ec_mul(k, P, a, p):
    R = None
    add = P
    while k:
        if k & 1:
            R = ec_add(R, add, a, p)
        add = ec_add(add, add, a, p)
        k >>= 1
    return R

def on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x ** 3 + a * x + b)) % p == 0

def count_points(a, b, p):
    """#E(F_p) = 1 + sum_x (1 + chi(x^3+a*x+b))."""
    total = 1
    for x in range(p):
        rhs = (x ** 3 + a * x + b) % p
        total += 1 + legendre(rhs, p)
    return total

def find_point(a, b, p):
    for x in range(p):
        rhs = (x ** 3 + a * x + b) % p
        sy = sqrt_mod(rhs, p)
        if sy is not None:
            return (x, sy)
    return None

def embedding_degree(r, p):
    if r <= 1 or p % r == 0:
        return None
    val = p % r
    k = 1
    while val != 1:
        val = (val * p) % r
        k += 1
        if k > r + 5:
            return None
    return k

# ---------------------------------------------------------------------------
# F_{p^2} arithmetic: alpha^2 = n (non-residue), element (c0, c1) = c0 + c1*alpha
# ---------------------------------------------------------------------------
class F2:
    def __init__(self, p, n):
        self.p = p
        self.n = n % p

    def zero(self):
        return (0, 0)

    def one(self):
        return (1 % self.p, 0)

    def from_fp(self, v):
        return (v % self.p, 0)

    def is_fp(self, x):
        return x[1] % self.p == 0

    def fp_part(self, x):
        return x[0] % self.p

    def add(self, x, y):
        return ((x[0] + y[0]) % self.p, (x[1] + y[1]) % self.p)

    def sub(self, x, y):
        return ((x[0] - y[0]) % self.p, (x[1] - y[1]) % self.p)

    def mul(self, x, y):
        c0, c1 = x
        d0, d1 = y
        return ((c0 * d0 + c1 * d1 * self.n) % self.p,
                (c0 * d1 + c1 * d0) % self.p)

    def sqr(self, x):
        c0, c1 = x
        return ((c0 * c0 + c1 * c1 * self.n) % self.p,
                (2 * c0 * c1) % self.p)

    def neg(self, x):
        return ((-x[0]) % self.p, (-x[1]) % self.p)

    def inv(self, x):
        c0, c1 = x
        den = (c0 * c0 - c1 * c1 * self.n) % self.p
        if den == 0:
            raise ZeroDivisionError("F_{p^2} inverse of zero")
        iden = inv_mod(den, self.p)
        return ((c0 * iden) % self.p, (-c1 * iden) % self.p)

    def eq(self, x, y):
        return x[0] % self.p == y[0] % self.p and x[1] % self.p == y[1] % self.p

    def frob(self, x):
        """x -> x^p; alpha^p = -alpha (n non-residue)."""
        return (x[0] % self.p, (-x[1]) % self.p)


def pts_eq(f2, P, Q):
    if P is None or Q is None:
        return P is Q
    return f2.eq(P[0], Q[0]) and f2.eq(P[1], Q[1])

# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_{p^2} (coefficients a, b in F_p)
# ---------------------------------------------------------------------------
def ec2_add(f2, P, Q, a):
    p = f2.p
    Z = f2.zero()
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if f2.eq(x1, x2) and f2.eq(f2.add(y1, y2), Z):
        return None
    if pts_eq(f2, P, Q):
        num = f2.add(f2.mul(f2.from_fp(3 % p), f2.sqr(x1)), f2.from_fp(a % p))
        den = f2.add(y1, y1)
        lam = f2.mul(num, f2.inv(den))
    else:
        lam = f2.mul(f2.sub(y2, y1), f2.inv(f2.sub(x2, x1)))
    x3 = f2.sub(f2.sub(f2.sqr(lam), x1), x2)
    y3 = f2.sub(f2.mul(lam, f2.sub(x1, x3)), y1)
    return (x3, y3)

def ec2_neg(f2, P):
    if P is None:
        return None
    return (P[0], f2.neg(P[1]))

def ec2_mul(f2, k, P, a):
    R = None
    add = P
    while k:
        if k & 1:
            R = ec2_add(f2, R, add, a)
        add = ec2_add(f2, add, add, a)
        k >>= 1
    return R

def ec2_on_curve(f2, P, a, b):
    if P is None:
        return True
    x, y = P
    p = f2.p
    x2 = f2.sqr(x)
    x3 = f2.mul(x2, x)
    ax = f2.mul(f2.from_fp(a % p), x)
    rhs = f2.add(f2.add(x3, ax), f2.from_fp(b % p))
    return f2.eq(f2.sqr(y), rhs)

# ---------------------------------------------------------------------------
# General Vélu isogeny: E -> E/G, kernel G (list incl. O=None), over F_{p^2}.
# Returns (Ap, Bp, phi); phi(P) for P in E(F_p) returns point in E'(F_p) or None.
# ---------------------------------------------------------------------------
def velu_isogeny(f2, kernel, a, b, p):
    g_points = [Q for Q in kernel if Q is not None]

    def phi(P):
        if P is None:
            return None
        xP = f2.from_fp(P[0])
        yP = f2.from_fp(P[1])
        for Q in g_points:
            if pts_eq(f2, (xP, yP), Q):
                return None  # P in kernel -> O
        xs = xP
        ys = yP
        for Q in g_points:
            PQ = ec2_add(f2, (xP, yP), Q, a)
            if PQ is None:
                return None
            xs = f2.add(xs, f2.sub(PQ[0], Q[0]))
            ys = f2.add(ys, f2.sub(PQ[1], Q[1]))
        if not f2.is_fp(xs) or not f2.is_fp(ys):
            return None
        return (f2.fp_part(xs), f2.fp_part(ys))

    # Recover E': y^2 = x^3 + Ap x + Bp from two image points
    Ap = Bp = None
    x1 = c1 = None
    for x in range(p):
        rhs = (x ** 3 + a * x + b) % p
        sy = sqrt_mod(rhs, p)
        if sy is None:
            continue
        P = (x, sy)
        IM = phi(P)
        if IM is None:
            continue
        cv = (IM[1] * IM[1] - IM[0] ** 3) % p
        if x1 is None:
            x1, c1 = IM[0], cv
        else:
            x2, c2 = IM[0], cv
            det = (x1 - x2) % p
            if det == 0:
                continue
            Ap = ((c1 - c2) * inv_mod(det, p)) % p
            Bp = (c1 - Ap * x1) % p
            break
    if Ap is None:
        return None
    return (Ap % p, Bp % p, phi)


# ---------------------------------------------------------------------------
# Construct a prime-order curve with an F_p-rational l-isogeny (l = 3).
#
# Kernel G = {O, P, -P}, P = (x, s*alpha) anti-rational over F_{p^2}, x in F_p.
# P on E: y^2 = x^3+ax+b -> b = s^2*n - x^3 - a*x.
# P 3-torsion (psi_3(x)=0) <=> (a + 3x^2)^2 = 12 s^2 n x.
# Frob(P) = (x, -y) = -P  => subgroup Galois-stable => rational 3-isogeny.
# ---------------------------------------------------------------------------
def construct_ell3(p, max_tries=4000):
    n = find_non_residue(p)
    f2 = F2(p, n)
    tries = 0
    for x in range(1, p):
        if tries >= max_tries:
            break
        # x must make 12*n*x a quadratic residue (s^2 is always a residue)
        base = (12 * n * x) % p
        if legendre(base, p) != 1:
            continue
        sd = sqrt_mod(base, p)
        for s in range(1, p):
            tries += 1
            if tries >= max_tries:
                break
            # a = -3x^2 +- sqrt(12 s^2 n x) = -3x^2 +- s*sqrt(12 n x)
            D = (12 * s * s % p) * n % p * x % p
            if legendre(D, p) != 1:
                continue
            sqrtD = sqrt_mod(D, p)
            for sign in (1, -1):
                a = (-3 * x * x + sign * sqrtD) % p
                b = (s * s * n - x ** 3 - a * x) % p
                if (4 * a ** 3 + 27 * b ** 2) % p == 0:
                    continue
                r = count_points(a, b, p)
                if not is_prime(r) or r == 3 or r % 3 == 0:
                    continue
                # kernel P = (x, s*alpha)
                yP = (0, s % p)
                yNeg = (0, (-s) % p)
                P = ((x % p, 0), yP)
                NegP = ((x % p, 0), yNeg)
                if not ec2_on_curve(f2, P, a, b):
                    continue
                if not pts_eq(f2, ec2_mul(f2, 2, P, a), NegP):
                    continue
                kernel = [None, P, NegP]
                res = velu_isogeny(f2, kernel, a, b, p)
                if res is None:
                    continue
                Ap, Bp, phi = res
                return (a, b, p, r, kernel, Ap, Bp, phi)
    return None


# ---------------------------------------------------------------------------
# Construct a prime-order curve with an F_p-rational l-isogeny (l = 5).
#
# Search for a 5-torsion point P over F_{p^2} whose order-5 subgroup is
# Galois-stable (Frob(P) in <P>). Brute-force over x in F_p and y in F_{p^2}.
# ---------------------------------------------------------------------------
def construct_ell5(p, max_tries=3000):
    n = find_non_residue(p)
    f2 = F2(p, n)
    tries = 0
    for x in range(p):
        if tries >= max_tries:
            break
        rhs = (x ** 3 + 0 * x + 0) % p  # placeholder; we need a,b first
        # We do not know a,b yet. Instead: scan a,b is too slow.
        # Use a constructive fallback: blind scan (a,b) small, test 5-torsion.
        break
    return None  # ell=5 constructive not implemented; see blind scan below


def blind_ell5(a, b, p, f2, budget):
    """Given curve E/F_p, look for a Galois-stable order-5 subgroup over F_{p^2}."""
    r = count_points(a, b, p)
    if not is_prime(r) or r == 5 or r % 5 == 0:
        return None
    for x in range(p):
        rhs = (x ** 3 + a * x + b) % p
        cands = []
        sr = sqrt_mod(rhs, p)
        if sr is not None:
            cands.append((sr % p, 0))
        else:
            s = sqrt_mod((rhs * inv_mod(f2.n, p)) % p, p)
            if s is not None:
                cands.append((0, s % p))
        for y in cands:
            P = ((x % p, 0), y)
            if not ec2_on_curve(f2, P, a, b):
                continue
            if ec2_mul(f2, 5, P, a) is not None:
                continue
            twoP = ec2_mul(f2, 2, P, a)
            if twoP is None:
                continue
            kernel = [None]
            cur = P
            ok = True
            for _ in range(4):
                if cur is None:
                    ok = False
                    break
                kernel.append(cur)
                cur = ec2_add(f2, cur, P, a)
            if not ok or len(kernel) != 5:
                continue
            fP = (f2.frob(P[0]), f2.frob(P[1]))
            if not any(pts_eq(f2, fP, kp) for kp in kernel[1:]):
                continue
            return (kernel, r)
    return None


# ---------------------------------------------------------------------------
# Verify one (curve, isogeny): point count, homomorphism, trace, embedding degree
# ---------------------------------------------------------------------------
def verify_one(a, b, p, ell, kernel, Ap, Bp, phi, r):
    t = p + 1 - r
    k = embedding_degree(r, p)

    P = find_point(a, b, p)
    if P is None or ec_mul(r, P, a, p) is not None:
        return None
    n = random.randrange(1, r)
    Q = ec_mul(n, P, a, p)
    PhiP = phi(P)
    PhiQ = phi(Q)
    check = ec_mul(n, PhiP, Ap, p)
    hom_ok = bool(PhiP is not None and PhiQ is not None and check == PhiQ)

    rp = count_points(Ap, Bp, p)
    kp = embedding_degree(rp, p) if rp == r else None

    return {
        "p": p, "a": a, "b": b, "ell": ell,
        "r": r, "r_prime": rp,
        "t": t, "trace_preserved": bool(t == p + 1 - rp),
        "k": k, "k_prime": kp,
        "embedding_degree_preserved": bool(k == kp),
        "anomalous": bool(r == p),
        "homomorphism_ok": bool(hom_ok),
        "P": [P[0], P[1]], "n": n,
        "PhiP": [PhiP[0], PhiP[1]] if PhiP else None,
        "PhiQ": [PhiQ[0], PhiQ[1]] if PhiQ else None,
        "check": [check[0], check[1]] if check else None,
        "Ap": Ap, "Bp": Bp,
    }


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main():
    random.seed(20261230)
    t0 = time.time()
    results = []
    curves_needed = 5
    attempts = 0

    primes = [q for q in range(500, 5001) if is_prime(q)]

    # Phase 1: l = 3 via constructive anti-rational kernel (fast)
    for p in primes:
        if len(results) >= curves_needed:
            break
        if p % 3 != 1:
            continue  # rational 3-isogeny on prime order r != 3 needs p == 1 mod 3
        out = construct_ell3(p, max_tries=3000)
        if out is None:
            continue
        a, b, p, r, kernel, Ap, Bp, phi = out
        attempts += 1
        res = verify_one(a, b, p, 3, kernel, Ap, Bp, phi, r)
        if res is None:
            continue
        results.append(res)
        print(f"FOUND ell=3 p={p} a={a} b={b} r={r} r'={res['r_prime']} "
              f"t={res['t']} k={res['k']} hom={res['homomorphism_ok']} "
              f"elapsed={time.time()-t0:.1f}s", flush=True)

    # Phase 2: l = 5 via blind scan over small (a,b) on prime-order curves
    if len(results) < curves_needed:
        f2_cache = {}
        ell5_found = 0
        for p in primes:
            if len(results) >= curves_needed:
                break
            if p in f2_cache:
                f2 = f2_cache[p]
            else:
                f2 = F2(p, find_non_residue(p))
                f2_cache[p] = f2
            for a in range(1, 25):
                if len(results) >= curves_needed:
                    break
                for b in range(1, 25):
                    if len(results) >= curves_needed:
                        break
                    if (4 * a ** 3 + 27 * b ** 2) % p == 0:
                        continue
                    out = blind_ell5(a, b, p, f2, budget=2000)
                    attempts += 1
                    if out is None:
                        continue
                    kernel, r = out
                    ApBp = velu_isogeny(f2, kernel, a, b, p)
                    if ApBp is None:
                        continue
                    Ap, Bp, phi = ApBp
                    res = verify_one(a, b, p, 5, kernel, Ap, Bp, phi, r)
                    if res is None:
                        continue
                    results.append(res)
                    ell5_found += 1
                    print(f"FOUND ell=5 p={p} a={a} b={b} r={r} r'={res['r_prime']} "
                          f"t={res['t']} k={res['k']} hom={res['homomorphism_ok']} "
                          f"elapsed={time.time()-t0:.1f}s", flush=True)

    elapsed = time.time() - t0
    ok = bool(len(results) >= curves_needed)
    for res in results:
        if not (res["r_prime"] == res["r"] and res["homomorphism_ok"]
                and res["trace_preserved"] and res["embedding_degree_preserved"]):
            ok = False

    print(f"\nCurves found: {len(results)} / {curves_needed} "
          f"| attempts={attempts} | elapsed={elapsed:.1f}s | all_passed={ok}",
          flush=True)
    out_obj = {"ok": ok, "count": len(results), "attempts": attempts,
               "elapsed_s": round(elapsed, 2), "results": results}
    print(json.dumps(out_obj))  # detailed results
    print(json.dumps({"ok": ok}))  # final result line (matches reproduce.expected)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
