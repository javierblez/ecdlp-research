#!/usr/bin/env python3
"""Pure-stdlib verifier for the T-3370 Semaev S5 scalar-resultant checks.

Checks on 20 deterministic 5-tuples of affine points summing to O on the
short-Weierstrass curve y^2 = x^3 + x + 1 over F_1019:
  1. S5(a,b,x0,x1,x2,x3,x4) = Res_T(S4(x0,x1,x2,T), S3(x3,x4,T)) = 0 mod p.
  2. The proven adjacent/block swaps (01), (12), (34), and derived (02)
     leave the scalar S5 evaluation unchanged.
"""

from __future__ import annotations

import json
import random
import time

P = 1019
A = 1
B = 1


def inv(x: int) -> int:
    return pow(x % P, P - 2, P)


def point_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2 and (y1 + y2) % P == 0:
        return None
    if p1 == p2:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + A) * inv(2 * y1) % P
    else:
        lam = (y2 - y1) * inv(x2 - x1) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def point_neg(p):
    if p is None:
        return None
    return (p[0], (-p[1]) % P)


def on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def poly_trim(f):
    f = [c % P for c in f]
    while f and f[-1] == 0:
        f.pop()
    return f


def poly_add(f, g):
    n = max(len(f), len(g))
    out = [0] * n
    for i in range(n):
        out[i] = ((f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0)) % P
    return poly_trim(out)


def poly_sub(f, g):
    n = max(len(f), len(g))
    out = [0] * n
    for i in range(n):
        out[i] = ((f[i] if i < len(f) else 0) - (g[i] if i < len(g) else 0)) % P
    return poly_trim(out)


def poly_mul(f, g):
    if not f or not g:
        return []
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i + j] = (out[i + j] + a * b) % P
    return poly_trim(out)


def poly_scale(f, c):
    return poly_trim([(c * x) % P for x in f])


def det_mod(mat):
    n = len(mat)
    if n == 0:
        return 1
    m = [[x % P for x in row] for row in mat]
    det = 1
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if m[r][col] % P != 0:
                pivot = r
                break
        if pivot is None:
            return 0
        if pivot != col:
            m[col], m[pivot] = m[pivot], m[col]
            det = (-det) % P
        pv = m[col][col] % P
        det = det * pv % P
        inv_pv = inv(pv)
        for r in range(col + 1, n):
            if m[r][col] % P == 0:
                continue
            factor = m[r][col] * inv_pv % P
            for c in range(col, n):
                m[r][c] = (m[r][c] - factor * m[col][c]) % P
    return det % P


def resultant(f, g):
    f = poly_trim(f)
    g = poly_trim(g)
    if not f or not g:
        return 0
    m = len(f) - 1
    n = len(g) - 1
    if m == 0 and n == 0:
        return 1
    if m == 0:
        return pow(f[0], n, P)
    if n == 0:
        return pow(g[0], m, P)
    size = m + n
    mat = [[0] * size for _ in range(size)]
    # n rows of shifted f (descending coefficients)
    for i in range(n):
        for j in range(m + 1):
            mat[i][i + j] = f[m - j]
    # m rows of shifted g
    for i in range(m):
        for j in range(n + 1):
            mat[n + i][i + j] = g[n - j]
    # Determinant of this row convention equals (-1)^(m*n) times the standard
    # resultant when rows are reversed; normalize by the sign explicitly.
    val = det_mod(mat)
    if (m * n) % 2 == 1:
        val = (-val) % P
    return val


def pairA(u, v):
    return (u - v) * (u - v) % P


def pairB(b, u, v):
    return (-2 * ((u + v) * (u * v + A) + 2 * b)) % P


def pairC(a, b, u, v):
    return (((u * v - a) ** 2) - 4 * b * (u + v)) % P


def s3_poly(x0, x1):
    # coefficients ascending in T for S3(x0,x1,T)
    return [pairC(A, B, x0, x1), pairB(B, x0, x1), pairA(x0, x1)]


def s4_poly(x0, x1, x2):
    # S4(x0,x1,x2,T) as a polynomial in T, degree <= 4, ascending coeffs.
    A1 = pairA(x0, x1)
    B1 = pairB(B, x0, x1)
    C1 = pairC(A, B, x0, x1)
    # second S3 block S3(x2,T,aux) coefficient blocks as polynomials in T:
    # pairA x2 T = (x2 - T)^2
    A2 = [x2 * x2 % P, (-2 * x2) % P, 1]
    # pairB 0? general a=A: -2*((x2+T)*(x2*T+a)+2b)
    B2 = [(-2 * (x2 * A + 2 * B)) % P,
          (-2 * (x2 * x2 + A)) % P,
          (-2 * x2) % P]
    # pairC: (x2*T-a)^2 -4b*(x2+T)
    C2 = [(A * A - 4 * B * x2) % P,
          (-2 * A * x2 - 4 * B) % P,
          x2 * x2 % P]
    D1 = poly_sub(poly_scale(C2, A1), poly_scale(A2, C1))
    D2 = poly_sub(poly_scale(B2, A1), poly_scale(A2, B1))
    D3 = poly_sub(poly_scale(C2, B1), poly_scale(B2, C1))
    return poly_sub(poly_mul(D1, D1), poly_mul(D2, D3))


def s5eval(x0, x1, x2, x3, x4):
    f = s4_poly(x0, x1, x2)
    g = s3_poly(x3, x4)
    return resultant(f, g)


def main() -> None:
    t0 = time.time()
    pts = []
    for x in range(P):
        rhs = (x * x * x + A * x + B) % P
        y = pow(rhs, (P + 1) // 4, P)
        if y * y % P == rhs:
            pts.append((x, y))
            if y != 0:
                pts.append((x, (-y) % P))
    assert len(pts) > 100
    rng = random.Random(20261221)
    tuples = []
    while len(tuples) < 20:
        chosen = [rng.choice(pts) for _ in range(4)]
        p5 = point_neg(point_add(point_add(chosen[0], chosen[1]),
                                 point_add(chosen[2], chosen[3])))
        if p5 is None or not on_curve(p5):
            continue
        chosen.append(p5)
        if any(not on_curve(pt) for pt in chosen):
            continue
        if point_add(point_add(chosen[0], chosen[1]),
                     point_add(point_add(chosen[2], chosen[3]), chosen[4])) is not None:
            continue
        xs = [pt[0] for pt in chosen]
        if len(set(xs)) != 5 or xs[3] == xs[4]:
            continue
        tuples.append(tuple(xs))

    vanishing = 0
    swaps_ok = 0
    for xs in tuples:
        x0, x1, x2, x3, x4 = xs
        val = s5eval(x0, x1, x2, x3, x4)
        if val == 0:
            vanishing += 1
        ok = True
        ok &= (s5eval(x1, x0, x2, x3, x4) == val)
        ok &= (s5eval(x0, x2, x1, x3, x4) == val)
        ok &= (s5eval(x0, x1, x2, x4, x3) == val)
        ok &= (s5eval(x2, x1, x0, x3, x4) == val)
        if ok:
            swaps_ok += 1

    assert vanishing == 20
    assert swaps_ok == 20
    assert time.time() - t0 < 10.0
    result = {
        "ok": True,
        "tuples": len(tuples),
        "vanishing": vanishing,
        "block_swaps": swaps_ok,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
