#!/usr/bin/env python3
"""T-0629: degree of S_4 in u = x^3 coordinates on j = 0 curves y^2 = x^3 + b.
S_3^(6)(u1,u2,u3) is the exact 175-term G_6-invariant polynomial, obtained as the 4-fold sign-twist
product of the y-form S_y = (y1y2+y2y3+y3y1-3b)^3 - 27 prod(y_i^2-b), with y_i^2 = u_i + b.
S_4^(6)(u1..u4) = Res_{uR}( S_3^(6)(u1,u2,uR), S_3^(6)(u3,u4,uR) ).
Total / per-variable degrees are read off by evaluating the numeric resultant on random lines and
interpolating over F_p (exact over F_p, correct with overwhelming probability). Stdlib only."""
import json, random, sys

rng = random.Random(629)


def pmul(A, B, p=None):
    C = {}
    for m1, c1 in A.items():
        for m2, c2 in B.items():
            m = tuple(x + y for x, y in zip(m1, m2))
            C[m] = C.get(m, 0) + c1 * c2
            if p: C[m] %= p
    return {m: c for m, c in C.items() if c}


def padd(A, B, s=1):
    C = dict(A)
    for m, c in B.items():
        C[m] = C.get(m, 0) + s * c
    return {m: c for m, c in C.items() if c}


def build_s3u():
    """Z-polynomial in (u1,u2,u3,b): returns dict {(e_u1,e_u2,e_u3,e_b): coeff}."""
    one = {(0, 0, 0, 0): 1}
    def v(i):
        e = [0] * 4; e[i] = 1; return {tuple(e): 1}
    y = [v(0), v(1), v(2)]; b = v(3)
    def pw(A, n):
        R = one
        for _ in range(n): R = pmul(R, A)
        return R
    e2 = padd(padd(pmul(y[0], y[1]), pmul(y[1], y[2])), pmul(y[2], y[0]))
    T1 = pw(padd(e2, {m: 3 * c for m, c in b.items()}, -1), 3)
    f = lambda a: padd(pmul(a, a), b, -1)
    T2 = {m: 27 * c for m, c in pmul(pmul(f(y[0]), f(y[1])), f(y[2])).items()}
    S = padd(T1, T2, -1)  # in y1,y2,y3,b
    P = one
    for s1 in (1, -1):
        for s2 in (1, -1):
            P = pmul(P, {(m[0], m[1], m[2], m[3]): c * s1 ** m[0] * s2 ** m[1] for m, c in S.items()})
    out = {}
    for m, c in P.items():
        assert all(e % 2 == 0 for e in m[:3])
        term = {(0, 0, 0, m[3]): c}
        for i in range(3):
            base = padd(v(i), b)
            for _ in range(m[i] // 2): term = pmul(term, base)
        out = padd(out, term)
    return out


def specialise(S, bval, p):
    return {m[:3]: c * pow(bval, m[3], p) % p for m, c in S.items() if c * pow(bval, m[3], p) % p} if False else _spec(S, bval, p)


def _spec(S, bval, p):
    out = {}
    for m, c in S.items():
        k = m[:3]
        out[k] = (out.get(k, 0) + c * pow(bval, m[3], p)) % p
    return {k: c for k, c in out.items() if c}


def coeffs_in_last(S3, u1, u2, p, d=6):
    """coefficients (low->high, formal degree d) of S3(u1,u2,uR) in uR."""
    c = [0] * (d + 1)
    for (a, b_, e), co in S3.items():
        c[e] = (c[e] + co * pow(u1, a, p) * pow(u2, b_, p)) % p
    return c


def det_mod(M, p):
    n = len(M); M = [r[:] for r in M]; det = 1
    for i in range(n):
        piv = next((r for r in range(i, n) if M[r][i] % p), None)
        if piv is None: return 0
        if piv != i: M[i], M[piv] = M[piv], M[i]; det = -det
        det = det * M[i][i] % p
        inv = pow(M[i][i], -1, p)
        for r in range(i + 1, n):
            f = M[r][i] * inv % p
            if f:
                for k in range(i, n): M[r][k] = (M[r][k] - f * M[i][k]) % p
    return det % p


def resultant(f, g, p):
    """Sylvester resultant of coefficient lists (low->high) with formal degrees len-1."""
    m, n = len(f) - 1, len(g) - 1
    N = m + n
    rows = []
    fr = f[::-1]; gr = g[::-1]
    for i in range(n): rows.append([0] * i + fr + [0] * (N - m - 1 - i))
    for i in range(m): rows.append([0] * i + gr + [0] * (N - n - 1 - i))
    return det_mod(rows, p)


def S4(S3, u, p):
    f = coeffs_in_last(S3, u[0], u[1], p); g = coeffs_in_last(S3, u[2], u[3], p)
    return resultant(f, g, p)


def interp_degree(vals, ts, p):
    """degree of the unique polynomial through (ts, vals) (Newton divided differences)."""
    n = len(ts); coef = list(vals)
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) * pow(ts[i] - ts[i - j], -1, p) % p
    deg = max((i for i in range(n) if coef[i]), default=-1)
    return deg, deg < n - 1


def line_degree(S3, p, direction_mask, npts):
    a = [rng.randrange(p) for _ in range(4)]
    c = [rng.randrange(1, p) if mk else 0 for mk in direction_mask]
    ts = rng.sample(range(p), npts)
    vals = [S4(S3, [(a[i] + c[i] * t) % p for i in range(4)], p) for t in ts]
    return interp_degree(vals, ts, p)


def cubic_unity(p):
    return next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)


def curve_pts(p, b):
    pts = []
    for x in range(p):
        v = (x ** 3 + b) % p
        y = pow(v, (p + 1) // 4, p) if p % 4 == 3 else None
        if y is None:
            for yy in range(p):
                if yy * yy % p == v: y = yy; break
        if y is not None and y * y % p == v: pts.append((x, y))
    return pts


def eadd(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    if P[0] == Q[0]:
        if (P[1] + Q[1]) % p == 0: return None
        l = 3 * P[0] * P[0] * pow(2 * P[1], -1, p) % p
    else:
        l = (Q[1] - P[1]) * pow(Q[0] - P[0], -1, p) % p
    x3 = (l * l - P[0] - Q[0]) % p
    return (x3, (l * (P[0] - x3) - P[1]) % p)


def main():
    S3z = build_s3u()
    assert len(S3z) == 175
    primes = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127]
    cfgs = [(1009, 5), (1009, 11), (1201, 3), (3001, 2), (4003, 13), (2503, 7)]
    cfgs = [(p, b) for p, b in cfgs if p % 3 == 1 and all(p % q for q in range(2, int(p ** .5) + 1))]
    cfgs = cfgs[:6]
    rows = []
    for p, b in cfgs:
        S3 = _spec(S3z, b, p)
        tot, ok1 = line_degree(S3, p, [1, 1, 1, 1], 150)
        pv = []
        for i in range(4):
            mk = [0] * 4; mk[i] = 1
            d, ok = line_degree(S3, p, mk, 60); pv.append(d)
        pts = curve_pts(p, b)
        nz = 0; tested = 0
        while tested < 120:
            P1, P2, P3 = (rng.choice(pts) for _ in range(3))
            P4 = eadd(eadd(P1, P2, p), P3, p)
            if P4 is None: continue
            u = [P1[0] ** 3 % p, P2[0] ** 3 % p, P3[0] ** 3 % p, P4[0] ** 3 % p]  # -P4 has the same u
            tested += 1
            if S4(S3, u, p) != 0: nz += 1
        rnd_nz = sum(1 for _ in range(60) if S4(S3, [rng.randrange(p) for _ in range(4)], p) != 0)
        rows.append({"p": p, "b": b, "s3u_terms": len(S3), "s4_total_deg": tot, "s4_var_degs": pv,
                     "relations_tested": tested, "relations_nonvanishing": nz, "random_nonvanishing_of_60": rnd_nz,
                     "deg_resolved": ok1})
        print(json.dumps(rows[-1]), file=sys.stderr, flush=True)
    summary = {"curves": len(rows), "total_degs": sorted({r["s4_total_deg"] for r in rows}),
               "var_degs": sorted({tuple(r["s4_var_degs"]) for r in rows}),
               "norm_bound_total_deg": 108, "norm_bound_var_deg": 36,
               "all_relations_vanish": all(r["relations_nonvanishing"] == 0 for r in rows)}
    print(json.dumps(summary))
    print(json.dumps({"ok": bool(summary["all_relations_vanish"] and len(rows) >= 5 and all(r["deg_resolved"] for r in rows))}))


if __name__ == "__main__":
    main()
