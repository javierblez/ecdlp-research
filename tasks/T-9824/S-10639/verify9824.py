#!/usr/bin/env python3
"""T-9824: L=16 vs L=32 branches in negation-quotiented Pollard rho.

Exact stated protocol: curves E_i: y^2=x^3+x+b_i, 40 seeded trials per
(i, L), r-adding walk h(x)=x mod L, canonicalization can(x,y)=(x,min(y,p-y)),
doubling escape on fruitless 2-cycle / O-sum, stop at first x-repeat with
non-trivial relation, recover and verify d. Start coefficients u0,v0 sampled
in {1..r-1} (range unspecified in task). Pure stdlib, deterministic.
"""
import json
import math
import random

CURVES = [(4001, 27, 4019), (8009, 77, 7919), (12007, 28, 12043), (16001, 26, 15859)]


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1 if i == 2 else 2
    return True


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
        lam = (3 * x1 * x1 + 1) * pow(2 * y1, -1, p) % p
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


def can(P, p):
    """Return (canonical point, sign) with can = sign * P."""
    if P is None:
        return None, 1
    x, y = P
    if y > p - y:
        return (x, p - y), -1
    return P, 1


def run_curve(i, p, b, r, L):
    # verify order by Legendre count
    cnt = 1
    for x in range(p):
        rhs = (x**3 + x + b) % p
        cnt += 1 + (0 if rhs == 0 else (1 if pow(rhs, (p - 1) // 2, p) == 1 else -1))
    assert cnt == r and is_prime(r), (i, cnt, r)
    # generator: smallest x0>=0, 0<y0<p/2
    G = None
    for x in range(p):
        rhs = (x**3 + x + b) % p
        y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else None
        if y is None:
            for yy in range(1, p // 2 + 1):
                if yy * yy % p == rhs:
                    y = yy
                    break
            else:
                continue
        if y * y % p != rhs or y == 0:
            continue
        y = min(y, p - y)
        G = (x, y)
        break
    assert G is not None and mul(r, G, p) is None
    rng = random.Random(202650 + 10 * i + L)
    Ts, escs, verified = [], [], 0
    for _ in range(40):
        d = rng.randint(2, r - 2)
        Q = mul(d, G, p)
        branches = []
        for _j in range(L):
            aj = rng.randint(1, r - 1)
            bj = rng.randint(1, r - 1)
            branches.append((add(mul(aj, G, p), mul(bj, Q, p), p), aj, bj))
        u0 = rng.randint(1, r - 1)
        v0 = rng.randint(1, r - 1)
        X, s = can(add(mul(u0, G, p), mul(v0, Q, p), p), p)
        u, v = s * u0 % r, s * v0 % r
        seen = {X[0]: (X, u, v)}
        prev_x = None
        escapes = 0
        T = None
        for k in range(100000):
            Rj, aj, bj = branches[X[0] % L]
            Yraw = add(X, Rj, p)
            Y, sy = can(Yraw, p)
            if Yraw is None or (prev_x is not None and Y[0] == prev_x):
                escapes += 1
                Xn, sn = can(add(X, X, p), p)
                un, vn = sn * 2 * u % r, sn * 2 * v % r
            else:
                Xn = Y
                un, vn = sy * (u + aj) % r, sy * (v + bj) % r
            prev_x = X[0]
            X, u, v = Xn, un, vn
            # trivial repeat (same coefficients mod r): fruitless cycle,
            # doubling-escape and continue (protocol stops only at a
            # non-trivial collision)
            while X[0] in seen:
                Xs, us, vs = seen[X[0]]
                if X == Xs:
                    A, B = (u - us) % r, (v - vs) % r
                else:
                    A, B = (u + us) % r, (v + vs) % r
                assert (A + B * d) % r == 0, (i, L, A, B)
                if B != 0:
                    assert (-A * pow(B, -1, r)) % r == d
                    verified += 1
                    T = k + 1
                    break
                escapes += 1
                prev_x = X[0]
                X, sn = can(add(X, X, p), p)
                u, v = sn * 2 * u % r, sn * 2 * v % r
            if T is not None:
                break
            seen[X[0]] = (X, u, v)
        assert T is not None
        Ts.append(T)
        escs.append(escapes)
    return {"p": p, "b": b, "r": r, "generator": list(G),
            "mean_T": sum(Ts) / len(Ts), "mean_escapes": sum(escs) / len(escs),
            "ideal": math.sqrt(math.pi * r / 4), "verified_d": verified,
            "trials": len(Ts)}


def main():
    rows = []
    wins = 0
    for i, (p, b, r) in enumerate(CURVES, start=1):
        r16 = run_curve(i, p, b, r, 16)
        r32 = run_curve(i, p, b, r, 32)
        red = (r16["mean_T"] - r32["mean_T"]) / r16["mean_T"]
        wins += 1 if red > 0.05 else 0
        rows.append({"i": i, "L16": r16, "L32": r32, "relative_reduction": red})
    out = {"ok": all(x["L16"]["verified_d"] == 40 and x["L32"]["verified_d"] == 40 for x in rows),
           "rows": rows, "curves_over_5pct": wins,
           "hypothesis_supported": wins >= 3}
    print(json.dumps(out))


if __name__ == "__main__":
    main()
