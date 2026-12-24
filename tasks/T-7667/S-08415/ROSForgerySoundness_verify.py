#!/usr/bin/env python3
"""Pure-stdlib verifier for ROS linear-combination forgery soundness on small curves."""
import json


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    while k > 0:
        if k & 1:
            R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a)
        k >>= 1
    return R


def ec_order(P, p, a, bound=500):
    cur = None
    for k in range(1, bound + 1):
        cur = ec_add(cur, P, p, a)
        if cur is None:
            return k
    return None


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def find_prime_order_curve(p, a, b):
    if (4 * a * a * a + 27 * b * b) % p == 0:
        return None
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if y * y % p == rhs:
                pts.append((x, y))
    for P in pts:
        r = ec_order(P, p, a)
        if r is not None and r >= 3 and is_prime(r):
            return P, r
    return None


def main():
    violations = 0
    curves_checked = 0
    cases_checked = 0
    trials_checked = 0
    specs = []
    for p in [7, 11, 13, 17, 19]:
        found = None
        for a in range(p):
            for b in range(p):
                got = find_prime_order_curve(p, a, b)
                if got is not None:
                    found = (p, a, b, got[0], got[1])
                    break
            if found is not None:
                break
        if found is not None:
            specs.append(found)
    for ci, (p, a, b, P, r) in enumerate(specs):
        curves_checked += 1
        state = 12345 + 97 * ci
        for ell in [1, 2, 3, 4]:
            for trial in range(4):
                def nxt(mod):
                    nonlocal state
                    state = (1103515245 * state + 12345) & ((1 << 31) - 1)
                    return state % mod
                x = 1 + nxt(r - 1)
                Q = ec_mul(x, P, p, a)
                c0 = [nxt(r) for _ in range(ell)]
                c1 = []
                for i in range(ell):
                    d = 1 + nxt(r - 1)
                    c1.append((c0[i] + d) % r)
                bits = [nxt(2) == 1 for _ in range(ell)]
                R = []
                s = []
                for i in range(ell):
                    ri = nxt(r)
                    Ri = ec_mul(ri, P, p, a)
                    ci = c1[i] if bits[i] else c0[i]
                    si = (ri + ci * x) % r
                    R.append(Ri)
                    s.append(si)
                rho = [pow((c1[i] - c0[i]) % r, -1, r) * pow(2, i, r) % r for i in range(ell)]
                cStar = (
                    sum((pow(2, i, r) if bits[i] else 0) for i in range(ell))
                    + sum(rho[i] * c0[i] for i in range(ell))
                ) % r
                sStar = sum(rho[i] * s[i] for i in range(ell)) % r
                lhs = ec_mul(sStar, P, p, a)
                rhs = None
                for i in range(ell):
                    rhs = ec_add(rhs, ec_mul(rho[i], R[i], p, a), p, a)
                rhs = ec_add(rhs, ec_mul(cStar, Q, p, a), p, a)
                cases_checked += 1
                trials_checked += ell
                if lhs != rhs:
                    violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "curves_checked": curves_checked,
        "cases_checked": cases_checked,
        "transcript_checks": trials_checked,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
