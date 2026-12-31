#!/usr/bin/env python3
"""T-10584: Frobenius-orbit invariance of prime-division preimage polynomials.

Pure standard library, deterministic. For the 5 prime-order curves
E_p: y^2 = x^3 + x + b (p in {1009,2003,4001,8009,16001}, minimal b >= 1
with prime r = |E(F_p)| != p), l in {3,5,7}, Q_k = [k]P, k = 1..20
(P = lexicographically smallest affine point):

  F_{l,Q}(x) = phi_l(x) - x(Q) psi_l(x)^2,  G = F/(x - x([l^-1 mod r] Q))

phi_l / psi_l^2 is computed as the x-coordinate of [l] applied to the
generic point, via exact rational-function arithmetic in F_p(x) with the
y-coordinate carried as y * (rational function). Distinct-degree
factorization of G over F_p gives the irreducible-factor degree multiset,
compared against the Frobenius-orbit formula on E[l] \\ {O} from
lambda^2 - t_p lambda + p = 0 (mod l), t_p = p + 1 - r.
"""
import json
from collections import Counter

# ---------- polynomials over F_p (coeff lists, low degree first) ----------
def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a

def padd(a, b, p):
    n = max(len(a), len(b))
    return trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p
                 for i in range(n)])

def psub(a, b, p):
    n = max(len(a), len(b))
    return trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p
                 for i in range(n)])

def pmul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                out[i + j] = (out[i + j] + ca * cb) % p
    return trim(out)

def pscale(a, c, p):
    return trim([x * c % p for x in a])

def pdivmod(a, b, p):
    a = trim([x % p for x in a]); b = trim(b)
    assert b, "division by zero polynomial"
    q = [0] * max(0, len(a) - len(b) + 1)
    inv_lc = pow(b[-1], -1, p)
    while a and len(a) >= len(b):
        k = len(a) - len(b)
        c = a[-1] * inv_lc % p
        q[k] = c
        a = psub(a, [0] * k + pscale(b, c, p), p)
    return trim(q), a

def pgcd(a, b, p):
    while b:
        _, r = pdivmod(a, b, p)
        a, b = b, r
    if a:
        a = pscale(a, pow(a[-1], -1, p), p)
    return a

def pderiv(a, p):
    return trim([i * a[i] % p for i in range(1, len(a))])

def peval(a, x, p):
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % p
    return acc

def ppowmod(base, e, mod, p):
    result = [1]
    b = pdivmod(base, mod, p)[1]
    while e:
        if e & 1:
            result = pdivmod(pmul(result, b, p), mod, p)[1]
        b = pdivmod(pmul(b, b, p), mod, p)[1]
        e >>= 1
    return result

def ddf_degrees(g, p):
    """Irreducible-factor degree multiset of squarefree g over F_p."""
    degs = []
    rem = g
    xpoly = [0, 1]
    h = xpoly  # x^{p^d} mod rem, updated iteratively
    d = 1
    while rem and len(rem) - 1 >= 2 * d:
        h = ppowmod(h, p, rem, p)
        f = pgcd(rem, psub(h, xpoly, p), p)
        if len(f) > 1:
            degs += [d] * ((len(f) - 1) // d)
            rem = pdivmod(rem, f, p)[0]
            if rem:
                h = pdivmod(h, rem, p)[1]
        d += 1
    if rem and len(rem) > 1:
        degs.append(len(rem) - 1)
    return sorted(degs)

# ---------- rational functions in F_p(x): (num, den) coprime, den monic ----------
def rnorm(num, den, p):
    num, den = trim(num), trim(den)
    assert den
    if not num:
        return ([], [1])
    g = pgcd(num, den, p)
    if len(g) > 1:
        num = pdivmod(num, g, p)[0]
        den = pdivmod(den, g, p)[0]
    inv = pow(den[-1], -1, p)
    return (pscale(num, inv, p), pscale(den, inv, p))

def radd(A, B, p):
    return rnorm(padd(pmul(A[0], B[1], p), pmul(B[0], A[1], p), p),
                 pmul(A[1], B[1], p), p)

def rsub(A, B, p):
    return rnorm(psub(pmul(A[0], B[1], p), pmul(B[0], A[1], p), p),
                 pmul(A[1], B[1], p), p)

def rmul(A, B, p):
    return rnorm(pmul(A[0], B[0], p), pmul(A[1], B[1], p), p)

def rdiv(A, B, p):
    return rnorm(pmul(A[0], B[1], p), pmul(A[1], B[0], p), p)

def rconst(c, p):
    return (trim([c % p]), [1])

# ---------- generic point: (X, Y1) with point (X, y*Y1), X,Y1 in F_p(x) ----------
def ec_add(Pt, Qt, a, b, p):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    X1, Y1 = Pt; X2, Y2 = Qt
    rhs = [b, a, 0, 1]  # x^3 + a x + b = y^2
    if X1 == X2:
        # doubling (generic point, Y1 != 0 as rational function)
        m = rdiv(radd(rmul(rconst(3, p), rmul(X1, X1, p), p), rconst(a, p), p),
                 rmul(rconst(2, p), rmul((rhs, [1]), Y1, p), p), p)
    else:
        m = rdiv(rsub(Y2, Y1, p), rsub(X2, X1, p), p)
    # slope lambda = y*m; X3 = lambda^2 - X1 - X2 = rhs*m^2 - X1 - X2
    X3 = rsub(rsub(rmul((rhs, [1]), rmul(m, m, p), p), X1, p), X2, p)
    Y3 = rsub(rmul(m, rsub(X1, X3, p), p), Y1, p)
    return (X3, Y3)

def ec_mul_generic(n, a, b, p):
    R = None
    P = (([0, 1], [1]), ([1], [1]))  # generic point (x, y)
    while n:
        if n & 1:
            R = ec_add(R, P, a, b, p)
        P = ec_add(P, P, a, b, p)
        n >>= 1
    return R

# ---------- concrete curve arithmetic ----------
def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1 if i == 2 else 2
    return True

def legendre(v, p):
    v %= p
    if v == 0:
        return 0
    return 1 if pow(v, (p - 1) // 2, p) == 1 else -1

def count_points(p, a, b):
    return p + 1 + sum(legendre((x * x * x + a * x + b) % p, p) for x in range(p))

def ec_add_pt(Pt, Qt, a, p):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt; x2, y2 = Qt
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if Pt == Qt:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def ec_mul_pt(n, Pt, a, p):
    R = None
    while n:
        if n & 1:
            R = ec_add_pt(R, Pt, a, p)
        Pt = ec_add_pt(Pt, Pt, a, p)
        n >>= 1
    return R

def order_mod(v, l):
    v %= l
    d, acc = 1, v
    while acc != 1:
        acc = acc * v % l
        d += 1
        assert d <= l * l
    return d

def predicted_orbits(p, t, l):
    """Return (case, degree multiset or list of alternatives)."""
    disc = (t * t - 4 * p) % l
    leg = legendre(disc, l)
    if leg == 1:
        sq = next(s for s in range(l) if s * s % l == disc)
        inv2 = pow(2, -1, l)
        lam1 = (t + sq) * inv2 % l
        lam2 = (t - sq) * inv2 % l
        d1, d2 = order_mod(lam1, l), order_mod(lam2, l)
        import math
        lcm = d1 * d2 // math.gcd(d1, d2)
        degs = [d1] * ((l - 1) // d1) + [d2] * ((l - 1) // d2) \
            + [lcm] * ((l - 1) ** 2 // lcm)
        return ("elkies", sorted(degs), {"eigenvalues": [lam1, lam2],
                                         "orders": [d1, d2]})
    if leg == -1:
        # element s in F_l[s]/(s^2 - t s + p), multiplicative order
        def mul(u, v):
            # (u0+u1 s)(v0+v1 s), s^2 = t s - p
            return ((u[0] * v[0] - u[1] * v[1] * p) % l,
                    (u[0] * v[1] + u[1] * v[0] + u[1] * v[1] * t) % l)
        acc, d = (0, 1), 1
        while acc != (1, 0):
            acc = mul(acc, (0, 1))
            d += 1
            assert d <= l * l
        return ("atkin", sorted([d] * ((l * l - 1) // d)), {"order": d})
    lam = t * pow(2, -1, l) % l
    d = order_mod(lam, l)
    alt_scalar = sorted([d] * ((l * l - 1) // d))
    alt_jordan = sorted([d] * ((l - 1) // d) + [l * d] * ((l - 1) // d))
    return ("ramified", [alt_scalar, alt_jordan],
            {"eigenvalue": lam, "order": d})

def main():
    rows = []
    totals = Counter()
    for p in (1009, 2003, 4001, 8009, 16001):
        a = 1
        b = 1
        while True:
            if (4 * a ** 3 + 27 * b * b) % p != 0:
                r = count_points(p, a, b)
                if r != p and is_prime(r):
                    break
            b += 1
        t = p + 1 - r
        # lexicographically smallest affine point
        P = None
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            if legendre(rhs, p) >= 0:
                ys = [y for y in range(p) if y * y % p == rhs]
                P = (x, min(ys))
                break
        assert ec_mul_pt(r, P, a, p) is None
        for l in (3, 5, 7):
            assert r % l != 0
            Xl, _ = ec_mul_generic(l, a, b, p)
            phi, psi2 = Xl
            assert len(phi) - 1 == l * l, (p, l, len(phi) - 1)
            # psi_l^2 must be a polynomial square of degree l^2-1
            assert len(psi2) - 1 == l * l - 1
            case, predicted, extra = predicted_orbits(p, t, l)
            linv = pow(l, -1, r)
            multisets = []
            root_counts = []
            for k in range(1, 21):
                Q = ec_mul_pt(k, P, a, p)
                P0 = ec_mul_pt(linv, Q, a, p)
                assert ec_mul_pt(l, P0, a, p) == Q
                xk = P0[0]
                F = psub(phi, pscale(psi2, Q[0], p), p)
                assert len(F) - 1 == l * l
                assert peval(F, xk, p) == 0
                assert len(pgcd(F, pderiv(F, p), p)) == 1, "F not squarefree"
                G, rem = pdivmod(F, [(-xk) % p, 1], p)
                assert not rem and len(G) - 1 == l * l - 1
                degs = ddf_degrees(G, p)
                assert sum(degs) == l * l - 1
                # phi_l(x_k)/psi_l(x_k)^2 must equal x(Q_k)
                assert peval(phi, xk, p) == Q[0] * peval(psi2, xk, p) % p
                if k == 1:
                    # independent brute-force F_p-root count of G
                    brute = sum(1 for x in range(p) if peval(G, x, p) == 0)
                    assert brute == degs.count(1), (p, l, brute, degs)
                multisets.append(degs)
                root_counts.append(degs.count(1))
                totals["instances"] += 1
            invariant = all(m == multisets[0] for m in multisets)
            if case == "ramified":
                matches = multisets[0] in predicted
                which = ("scalar" if multisets[0] == predicted[0]
                         else "jordan" if multisets[0] == predicted[1]
                         else None)
            else:
                matches = multisets[0] == predicted
                which = None
            hyp_root = (l - 1) if (p + 1 + t) % l == 0 else 0
            rows.append({
                "p": p, "b": b, "r": r, "t_p": t, "P": list(P), "l": l,
                "case": case, "extra": extra,
                "degree_multiset": multisets[0],
                "invariant_over_k": invariant,
                "matches_orbit_formula": matches,
                "ramified_alternative": which,
                "fp_roots_of_G": root_counts[0],
                "fp_roots_all_k": sorted(set(root_counts)),
                "hypothesis_part4_roots": hyp_root,
                "part4_holds": root_counts[0] == hyp_root,
                "p_plus_1_plus_t_mod_l": (p + 1 + t) % l,
                "r_mod_l": r % l,
            })
            totals["pairs"] += 1
            totals["invariant_pairs"] += invariant
            totals["orbit_match_pairs"] += matches
            totals["part4_pairs"] += root_counts[0] == hyp_root
    out = {"rows": rows, "totals": dict(totals)}
    print(json.dumps(out, indent=1))
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, **totals}))

if __name__ == "__main__":
    main()
