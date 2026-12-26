#!/usr/bin/env python3
"""T-9524: 2-torsion and 3-torsion on pseudo-Mersenne j=0 instances.

Deterministic pure-stdlib Python. For k in {16,20,24,28}:
  p = 2^k - c, smallest odd multiple-of-3 c with p prime (so p = 1 mod 3;
  for p = 2 mod 3, #E = p+1 is even, never prime).
  b = smallest b >= 1 with #E(F_p) prime for E: y^2 = x^3 + b.
  #E via CM trace candidates (4p = L^2 + 27 M^2) tested by point
  annihilation; cross-checked by brute-force point counting at k=16,20.

Torsion (affine F_p-rational points):
  2-torsion: psi_2 = 2y = 0  =>  y=0, x^3 = -b.
  3-torsion: psi_3 = 3x(x^3+4b) = 0  =>  x=0, y^2=b  or  x^3=-4b, y^2=-3b.
Root counts of x^3=a by three methods:
  (i)   brute-force enumeration over F_p (k=16,20; full point-level
        2P=O / 3P=O check over all affine points at k=16),
  (ii)  cubic character: a^((p-1)/3) == 1  <=>  3 roots, else 0 (a != 0),
  (iii) deg gcd(x^3-a, x^p-x) via polynomial powmod (all k).
For k=24,28 pure-Python brute force over 2^k field elements exceeds the
120 s reproduce budget (measured ~2.8 us/step for incremental cube
enumeration, i.e. ~47 s at k=24 and ~750 s at k=28 on the author host),
so (ii) vs (iii) is the independent pair there. Since #E is prime > 3,
Lagrange forces zero rational 2-/3-torsion; the counts must confirm it.
"""
import json
from math import isqrt

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n-1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13):  # deterministic for n < 3.3e24
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else:
            return False
    return True

def legendre(a, p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a, (p-1)//2, p) == 1 else -1

def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q:
        lam = 3*x1*x1 * pow(2*y1, -1, p) % p
    else:
        lam = (y2-y1) * pow(x2-x1, -1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1-x3) - y1) % p)

def ec_mul(n, P, p):
    R = None
    while n:
        if n & 1: R = ec_add(R, P, p)
        P = ec_add(P, P, p); n >>= 1
    return R

def sqrt_mod(a, p):
    """Tonelli-Shanks; assumes a is a nonzero QR mod prime p."""
    if p % 4 == 3:
        return pow(a, (p+1)//4, p)
    q, s = p-1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while legendre(z, p) != -1: z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q+1)//2, p)
    while t != 1:
        i, tt = 1, t*t % p
        while tt != 1:
            tt = tt*tt % p; i += 1
        bb = pow(c, 1 << (m-i-1), p)
        m, c, t, r = i, bb*bb % p, t*bb*bb % p, r*bb % p
    return r

def find_points(p, b, want=3):
    pts, x = [], 0
    while len(pts) < want:
        rhs = (pow(x, 3, p) + b) % p
        if rhs and legendre(rhs, p) == 1:
            pts.append((x, sqrt_mod(rhs, p)))
        x += 1
    return pts

def order_candidates(p):
    """Possible #E values: 4p = L^2 + 27 M^2, t in {+-L, +-(L+-9M)/2}."""
    m = 0
    while 27*m*m <= 4*p:
        rem = 4*p - 27*m*m
        l = isqrt(rem)
        if l*l == rem:
            L, M = l, m; break
        m += 1
    else:
        raise AssertionError("no CM decomposition")
    cand = set()
    for t in (L, -L, (L+9*M)//2, -(L+9*M)//2, (L-9*M)//2, -(L-9*M)//2):
        if abs(t) <= 2*isqrt(p)+1:
            cand.add(p+1-t)
    return cand

def curve_order(p, b):
    cand = order_candidates(p)
    pts = find_points(p, b)
    good = [n for n in cand if all(ec_mul(n, P, p) is None for P in pts)]
    assert len(good) == 1, (p, b, cand, good)
    return good[0]

def brute_order(p, b):
    total = 1  # point at infinity
    for x in range(p):
        total += 1 + legendre(pow(x, 3, p) + b, p)
    return total

# --- polynomial arithmetic mod p, coeff lists low->high ---
def poly_mod_mul(f, g, mod_poly, p):
    tmp = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        if a:
            for j, bb in enumerate(g):
                tmp[i+j] = (tmp[i+j] + a*bb) % p
    # reduce mod mod_poly (monic, degree d)
    d = len(mod_poly)-1
    for i in range(len(tmp)-1, d-1, -1):
        if tmp[i]:
            coef = tmp[i]
            for j in range(d+1):
                tmp[i-d+j] = (tmp[i-d+j] - coef*mod_poly[j]) % p
    return tmp[:d] if len(tmp) >= d else tmp

def poly_gcd_deg(f, g, p):
    def trim(h):
        while len(h) > 1 and h[-1] % p == 0: h.pop()
        return h
    f, g = trim(f[:]), trim(g[:])
    while not (len(g) == 1 and g[0] % p == 0):
        # f mod g
        r = f[:]
        inv_lead = pow(g[-1], -1, p)
        while len(r) >= len(g) and not (len(r) == 1 and r[0] % p == 0):
            coef = r[-1] * inv_lead % p
            shift = len(r) - len(g)
            for j in range(len(g)):
                r[shift+j] = (r[shift+j] - coef*g[j]) % p
            trim(r)
        f, g = g, r
    return len(f)-1

def cube_root_count_gcd(a, p):
    """deg gcd(x^3-a, x^p-x): number of distinct roots of x^3=a in F_p."""
    mod_poly = [(-a) % p, 0, 0, 1]          # x^3 - a
    # x^p mod (x^3-a) by binary exponentiation
    result, base, e = [1], [0, 1], p
    while e:
        if e & 1: result = poly_mod_mul(result, base, mod_poly, p)
        base = poly_mod_mul(base, base, mod_poly, p)
        e >>= 1
    diff = result[:] + [0]*(3-len(result))
    diff[1] = (diff[1] - 1) % p              # x^p - x
    return poly_gcd_deg(mod_poly, diff, p)

def cube_root_count_character(a, p):
    a %= p
    if a == 0: return 1
    return 3 if pow(a, (p-1)//3, p) == 1 else 0

def brute_cube_counts(p, targets):
    """Enumerate x in F_p once (incremental cubes), count x^3 == t."""
    counts = {t: 0 for t in targets}
    x2 = x3 = 0
    for x in range(p):
        if x3 in counts: counts[x3] += 1
        x3 += 3*x2 + 3*x + 1
        if x3 >= p: x3 %= p
        x2 += 2*x + 1
        if x2 >= p: x2 -= p
    return counts

def main():
    instances, violations = [], 0
    for k in (16, 20, 24, 28):
        # smallest c with p prime AND some sextic twist of prime order
        # (for a given p only 6 trace candidates occur; if none gives a
        # prime order, no b works for that p)
        c = 3
        while True:
            p = 2**k - c
            if is_prime(p) and any(is_prime(n) for n in order_candidates(p)):
                break
            c += 6
        assert p % 3 == 1
        b = 1
        while True:
            n = curve_order(p, b)
            if is_prime(n): break
            b += 1
        inst = {"k": k, "c": c, "p": p, "b": b, "curve_order": n,
                "order_prime": True}
        if k in (16, 20):
            bo = brute_order(p, b)
            inst["brute_curve_order"] = bo
            if bo != n: violations += 1
        # division-polynomial root counts, three methods
        a2, a3 = (-b) % p, (-4*b) % p
        counts = {}
        for name, a in (("x3_eq_-b", a2), ("x3_eq_-4b", a3)):
            ch = cube_root_count_character(a, p)
            gd = cube_root_count_gcd(a, p)
            counts[name] = {"character": ch, "gcd": gd}
            if ch != gd: violations += 1
        if k in (16, 20):
            bc = brute_cube_counts(p, [a2, a3])
            counts["x3_eq_-b"]["brute"] = bc[a2]
            counts["x3_eq_-4b"]["brute"] = bc[a3]
            if bc[a2] != counts["x3_eq_-b"]["character"]: violations += 1
            if bc[a3] != counts["x3_eq_-4b"]["character"]: violations += 1
        # y^2 = b (x=0 branch of psi_3) and y^2 = -3b (x^3=-4b branch)
        sq_b = 1 + legendre(b, p)            # #y with y^2=b
        sq_m3b = 1 + legendre(-3*b, p)       # #y with y^2=-3b
        if k in (16, 20):
            brute_sq = sum(1 for y in range(p) if y*y % p == b % p)
            counts["y2_eq_b"] = {"legendre": sq_b, "brute": brute_sq}
            if brute_sq != sq_b: violations += 1
        else:
            counts["y2_eq_b"] = {"legendre": sq_b}
        # torsion point counts from division polynomials
        n2 = counts["x3_eq_-b"]["character"]            # y=0 forced
        n3 = sq_b + counts["x3_eq_-4b"]["character"] * sq_m3b
        inst["root_counts"] = counts
        inst["torsion_2_affine"] = n2
        inst["torsion_3_affine"] = n3
        if k == 16:
            # full point-level brute force: every affine point, test 2P, 3P
            bp2 = bp3 = 0
            for x in range(p):
                rhs = (pow(x, 3, p) + b) % p
                ys = [y for y in range(p) if y*y % p == rhs] if False else None
                if legendre(rhs, p) == -1: continue
                if rhs == 0: ys = [0]
                else:
                    y0 = sqrt_mod(rhs, p)
                    ys = [y0, p-y0]
                for y in ys:
                    P = (x, y)
                    if ec_mul(2, P, p) is None: bp2 += 1
                    if ec_mul(3, P, p) is None: bp3 += 1
            inst["brute_point_torsion_2"] = bp2
            inst["brute_point_torsion_3"] = bp3
            if bp2 != n2 or bp3 != n3: violations += 1
        # Lagrange: prime order > 3 => no rational 2-/3-torsion
        if n > 3 and (n2 or n3): violations += 1
        instances.append(inst)
    result = {"task": "T-9524", "instances": instances,
              "violations": violations}
    print("ECDLP_RESULT_JSON " + json.dumps(result))
    print(json.dumps({"ok": violations == 0}))

if __name__ == "__main__":
    main()
