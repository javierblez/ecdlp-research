#!/usr/bin/env python3
"""
T-10698 verification: corrected root count and Jordan-only ramified case for
division preimage quotients on prime-order E(F_p).

Math (per S-11598 / T-10584 record):
  E/F_p: y^2 = x^3 + x + b, prime order r = |E(F_p)| != p, odd prime l ∤ r.
  x([l]P) = phi_l(x)/psi_l(x)^2, deg phi_l = l^2, deg psi_l^2 = l^2 - 1.
  For nonzero Q in E(F_p): F_{l,Q}(x) = phi_l(x) - x(Q) psi_l(x)^2,
      G_{l,Q}(x) = F_{l,Q}(x) / (x - x_Q),  x_Q = x([l^{-1} mod r] Q),
      deg G = l^2 - 1.
  Roots of G are x(P0 + T), T in E[l] \\ {O}, P0 = [l^{-1} mod r] Q fixed by
  Frobenius. Frobenius orbit sizes of roots = orbit sizes of T under pi_p.

Selection (fixed in advance): scan primes p ascending from 101; for
E: y^2 = x^3 + x + b take minimal b >= 1 with r = |E(F_p)| prime, r != p;
first 20 curves. P = lexicographically smallest affine point.
Ramified pairs: odd prime divisors l of 4p - t_p^2 with l ∤ r, 3 <= l <= 7
(exact distinct-degree factorization feasibility cap). Q_k = [k]P, k = 1..10.

Hypothesis (ramified case, Delta_l = t_p^2 - 4p = 0 mod l): pi_p on E[l] is
never scalar; lambda = t_p/2 mod l (repeated eigenvalue), d = ord(lambda):
G has (l-1)/d factors of degree d and (l-1)/d factors of degree l*d, and
G has no F_p-roots (root count identically 0 since eigenvalue +1 would force
l | r, excluded).

Pure standard-library Python. Deterministic.
"""
import math
import sys

# ---------------------------------------------------------------- poly mod p


def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def pdeg(a):
    return len(a) - 1 if a else -1


def psub(a, b, p):
    n = max(len(a), len(b))
    r = [0] * n
    for i in range(len(a)):
        r[i] = (r[i] + a[i]) % p
    for i in range(len(b)):
        r[i] = (r[i] - b[i]) % p
    return ptrim(r)


def pmul(a, b, p):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    r[i + j] = (r[i + j] + ai * bj) % p
    return ptrim(r)


def psmul(a, s, p):
    return ptrim([(ai * s) % p for ai in a])


def pdivmod(a, b, p):
    a = ptrim(a[:])
    b = ptrim(b)
    if not b:
        raise ZeroDivisionError
    q = [0] * max(0, (len(a) - len(b) + 1))
    binv = pow(b[-1], p - 2, p)
    while a and len(a) >= len(b):
        s = len(a) - len(b)
        coeff = a[-1] * binv % p
        q[s] = coeff
        for i in range(len(b)):
            a[s + i] = (a[s + i] - coeff * b[i]) % p
        a = ptrim(a)
    return ptrim(q), a


def pgcd(a, b, p):
    a = ptrim(a[:])
    b = ptrim(b[:])
    while b:
        _, a = pdivmod(a, b, p)
        a, b = b, a
    if not a:
        return []
    inv = pow(a[-1], p - 2, p)
    return ptrim([(ai * inv) % p for ai in a])


def powmod_poly(base, e, modp, p):
    # base**e mod modp over F_p[x]
    result = [1]
    b = ptrim(base[:])
    while e:
        if e & 1:
            _, result = pdivmod(pmul(result, b, p), modp, p)
        e >>= 1
        if e:
            _, b = pdivmod(pmul(b, b, p), modp, p)
    return ptrim(result)


def pderiv(a, p):
    if len(a) <= 1:
        return []
    return ptrim([(i * a[i]) % p for i in range(1, len(a))])


def peval(a, x, p):
    r = 0
    for ai in reversed(a):
        r = (r * x + ai) % p
    return r


# ---------------------------------------------------------------- rational functions over F_p(x)
# value = N/D, D monic, gcd(N,D)=1;  x = ([0,1], [1])


def rtrim(n, d, p):
    g = pgcd(n, d, p)
    if not g:
        return [0], [1]
    ginv = pow(g[-1], p - 2, p)
    n = pdivmod(n, g, p)[0]
    d = pdivmod(d, g, p)[0]
    dinv = pow(d[-1], p - 2, p)
    n = psmul(n, dinv, p)
    d = psmul(d, dinv, p)
    return ptrim(n), ptrim(d)


def radd(v, w, p):
    n = pmul(v[0], w[1], p)
    d = pmul(v[1], w[1], p)
    n = psub(n, pmul(w[0], v[1], p), p) if False else psub(pmul(v[0], w[1], p), pmul(w[0], v[1], p), p)
    return rtrim(n, d, p)


def rsub(v, w, p):
    n = psub(pmul(v[0], w[1], p), pmul(w[0], v[1], p), p)
    d = pmul(v[1], w[1], p)
    return rtrim(n, d, p)


def rmul(v, w, p):
    return rtrim(pmul(v[0], w[0], p), pmul(v[1], w[1], p), p)


def rinv(v, p):
    return rtrim(v[1][:], v[0][:], p)


# ---------------------------------------------------------------- curve / points


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = t * t % p
        while tmp != 1:
            tmp = tmp * tmp % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = b * b % p
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i


def point_count(a, b, p):
    s = 0
    for x in range(p):
        s += legendre((x * x * x + a * x + b) % p, p)
    return p + 1 + s, -s  # r, t_p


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


def prime_divisors(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out.append(n)
    return out


def ec_add(P, Q, p, a, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        num = (3 * x1 * x1 + a) % p
        den = (2 * y1) % p
    else:
        num = (y2 - y1) % p
        den = (x2 - x1) % p
    lam = num * pow(den, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a, b):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p, a, b)
        Q = ec_add(Q, Q, p, a, b)
        k >>= 1
    return R


def lex_smallest_point(p, a, b):
    for x in range(p):
        fx = (x * x * x + a * x + b) % p
        y = tonelli_shanks(fx, p)
        if y is not None:
            return (x, min(y, p - y))
    return None


# ---------------------------------------------------------------- [l] on the generic point
# x([k]P) = A/B (rational function), y([k]P) = y * S.


def padd_poly(a, b, p):
    n = max(len(a), len(b))
    r = [0] * n
    for i in range(len(a)):
        r[i] = (r[i] + a[i]) % p
    for i in range(len(b)):
        r[i] = (r[i] + b[i]) % p
    return ptrim(r)


def _double_generic(xr, S, f, p):
    # doubling of R=(xr, y*S): m = (3 xr^2 + a) / (2 f S)
    xr2 = rmul(xr, xr, p)
    a = f[1]
    num = ptrim(padd_poly(psmul(xr2[0], 3, p), psmul(xr2[1], a, p), p))  # 3A^2 + a B^2
    den = xr2[1]
    twofS = rmul((psmul(f, 2, p), [1]), S, p)
    m = rmul((num, den), rinv(twofS, p), p)
    nu2 = rmul((f, [1]), rmul(m, m, p), p)
    x3 = rsub(nu2, rmul(([2], [1]), xr, p), p)
    S3 = rsub(rmul(m, rsub(xr, x3, p), p), S, p)
    return x3, S3


def _add_base_generic(xr, S, xbase, f, p):
    # R + base where base=(x, y*1): m = (1 - S)/(x - xr)
    oms = (psub(S[1], S[0], p), S[1][:])            # 1 - S = (Ds - Ns)/Ds
    x_minus_xr = (psub(pmul(xbase, xr[1], p), xr[0], p), xr[1])  # x - xr = num/den
    m = rmul(oms, rinv(x_minus_xr, p), p)
    nu2 = rmul((f, [1]), rmul(m, m, p), p)
    x3 = rsub(rsub(nu2, xr, p), (xbase, [1]), p)
    S3 = rsub(rmul(m, rsub(xr, x3, p), p), S, p)
    return x3, S3


def mul_by_l_generic(l, p, a, b):
    f = [b % p, 1, 0, 1]  # x^3 + x + b
    xbase = [0, 1]
    one = [1]
    assert l >= 3
    # [2]P by doubling of [1]P = (x, y*1)
    xr, S = _double_generic((xbase[:], one[:]), (one[:], one[:]), f, p)
    for _ in range(2, l):
        xr, S = _add_base_generic(xr, S, xbase, f, p)
    return xr


def ord_mod(a, m):
    a %= m
    if a == 0:
        return None
    r = 1
    x = a
    while x != 1:
        x = x * a % m
        r += 1
        if r > m:
            return None
    return r


# ---------------------------------------------------------------- main


def main():
    p_start = 101
    need_curves = 20
    need_pairs = 5
    l_cap = 7
    K = 10  # Q_k = [k]P, k = 1..K

    # ---- 1. deterministic census of prime-order curves
    ps = []
    n = p_start
    while len(ps) < 400:
        if is_prime(n):
            ps.append(n)
        n += 1
    curves = []
    pairs = []
    for p in ps:
        b = 1
        while b <= 10000:
            r, t = point_count(1, b, p)
            if is_prime(r) and r != p:
                break
            b += 1
        if b > 10000:
            continue
        curves.append((p, b, r, t))
        nval = 4 * p - t * t
        rams = [q for q in prime_divisors(nval) if q % 2 == 1 and q <= l_cap and r % q != 0]
        for l in rams:
            pairs.append((p, b, r, t, l))
        if len(curves) >= need_curves and len(pairs) >= need_pairs:
            break

    assert len(curves) >= need_curves, (len(curves),)
    assert len(pairs) >= need_pairs, (len(pairs),)
    curves = curves[:need_curves]
    print("Census: %d prime-order curves (p ascending from %d, E: y^2=x^3+x+b,"
          " minimal b>=1 with prime r=|E(F_p)| != p)" % (len(curves), p_start))
    print("Ramified (p,l) pairs (odd prime l | 4p - t_p^2, l ∤ r, l <= %d): %d"
          % (l_cap, len(pairs)))
    for c in curves:
        print("  curve p=%d b=%d r=%d t_p=%d" % c)
    print("  pairs:", pairs)

    P_cache = {}
    all_ok = True
    results = []

    for (p, b, r, t, l) in pairs:
        lam = t * pow(2, l - 2, l) % l  # lambda = t_p / 2 mod l (repeated eigenvalue)
        assert (lam * lam - p) % l == 0
        assert (t * t - 4 * p) % l == 0
        d = ord_mod(lam, l)
        exp_multiset = [d] * ((l - 1) // d) + [l * d] * ((l - 1) // d)
        print("\n=== pair p=%d b=%d r=%d t_p=%d l=%d  Delta=0 mod l  lambda=%d d=%d"
              % (p, b, r, t, l, lam, d))
        print("  expected Jordan multiset: %s" % exp_multiset)

        P = lex_smallest_point(p, 1, b)
        assert P is not None
        assert ec_mul(r, P, p, 1, b) is None
        # phi_l / psi_l^2 = x([l]P) as reduced rational function A_l / B_l
        A_l, B_l = mul_by_l_generic(l, p, 1, b)
        print("  deg A_l=%d deg B_l=%d (expect %d, %d)"
              % (pdeg(A_l), pdeg(B_l), l * l, l * l - 1))

        pair_ok = True
        for k in range(1, K + 1):
            Q = ec_mul(k, P, p, 1, b)
            assert Q is not None
            m = pow(l, -1, r)
            P0 = ec_mul(m, Q, p, 1, b)
            assert P0 is not None
            assert ec_mul(l, P0, p, 1, b) == Q, (p, l, k)
            xk = P0[0]
            xQ = Q[0]
            # F_{l,Q} = A_l - x(Q) * B_l  (scalar multiple of true phi_l - x(Q) psi_l^2);
            # its unique F_p-rational root is xk = x([l^-1 mod r] Q)
            F = psub(A_l, psmul(B_l, xQ, p), p)
            assert pdeg(F) == l * l, (p, l, k, pdeg(F))
            assert peval(F, xk, p) == 0
            assert pdeg(pgcd(F, pderiv(F, p), p)) == 0, (p, l, k)  # squarefree
            G, rem = pdivmod(F, [(-xk) % p, 1], p)
            assert not rem
            assert pdeg(G) == l * l - 1
            # F_p-root count (brute force) and gcd(G, x^p - x) == 1
            root_count = sum(1 for x in range(p) if peval(G, x, p) == 0)
            xp = powmod_poly([0, 1], p, G, p)
            g0 = pgcd(psub(xp, [0, 1], p), G, p)
            assert pdeg(g0) == 0, (p, l, k, pdeg(g0))

            # Exact distinct-degree factorization of G over F_p.
            # At stage d, gcd(x^(p^d) - x, remaining) is the product of the
            # remaining irreducible factors of degree exactly d.
            remaining = G[:]
            w = [0, 1]
            degrees = []
            stage = 1
            while pdeg(remaining) > 0 and stage <= l * l:
                w = powmod_poly(w, p, remaining, p)
                g = pgcd(psub(w, [0, 1], p), remaining, p)
                if pdeg(g) > 0:
                    assert pdeg(g) % stage == 0, (p, l, k, stage, pdeg(g))
                    degrees.extend([stage] * (pdeg(g) // stage))
                    remaining, _ = pdivmod(remaining, g, p)
                stage += 1
            assert pdeg(remaining) <= 0, (p, l, k, pdeg(remaining))  # unit left: fully factored by degree
            degrees.sort()
            expected = sorted([d] * ((l - 1) // d) + [l * d] * ((l - 1) // d))
            jordan = degrees == expected
            scalar = degrees == [d] * ((l * l - 1) // d)
            ok = (root_count == 0 and jordan and not scalar)
            pair_ok = pair_ok and ok
            results.append(dict(p=p, b=b, r=r, t=t, l=l, d=d, k=k,
                                root_count=root_count, degrees=degrees,
                                expected=expected, jordan=jordan, scalar=scalar,
                                ok=ok))
            print("  k=%2d roots=%d factor degrees=%s  expected=%s  Jordan=%s  scalar=%s  ok=%s"
                  % (k, root_count, degrees, expected, jordan, scalar, ok))
        all_ok = all_ok and pair_ok
        print("  pair result: %s (all k=1..%d)" % ("PASS" if pair_ok else "FAIL", K))

    print("\n===== SUMMARY =====")
    print("curves:", len(curves), "ramified pairs:", len(pairs), "instances:",
          len(results))
    print("all Jordan (non-scalar), root count 0, invariant across k:",
          all_ok and all(r["ok"] for r in results))
    failures = [r for r in results if not r["ok"]]
    print("failures:", len(failures))
    for f in failures[:10]:
        print("  ", f)
    print("{\"ok\": %s}" % ("true" if all_ok and all(r["ok"] for r in results)
                            else "false"))


if __name__ == "__main__":
    main()
