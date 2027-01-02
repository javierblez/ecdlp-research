#!/usr/bin/env python3
"""Deterministic independent verifier for ECDLP.R1034.H1.

1. Checks the arithmetic conservation implications of H1 on a small exhaustive
   box and on 50,000 fixed-seed random instances satisfying all hypotheses.
2. Sanity-checks the stated j=0 CM curve context on p=31, k=5, c=1, b=3,
   r=43 (cofactor h=1): curve equation, CM roots beta and lambda,
   phi(x,y)=(beta*x,y), phi(P)=[lambda]P, and the G6 blinding map
   Q' = [u] phi^e(Q) + [v] P for several (u, v, e).

The final stdout line is a single JSON object with "ok": true iff all checks pass.
"""

import json


def h1_holds(e_num, e_den, k, c_blind, c_avg, w_call, w_wc):
    if not (1 <= e_num and e_num <= e_den and 1 <= c_avg and 1 <= c_blind):
        return True
    if not (e_den <= k * e_num):
        return True
    if not (c_blind + c_avg <= w_call):
        return True
    if not (k * w_call <= w_wc):
        return True
    return (e_den * (c_blind + c_avg) <= e_num * w_wc
            and e_den * e_den * c_avg * c_avg <= e_num * e_num * w_wc * w_wc)


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def ec_add(P, Q, p, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p, b):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p, b)
        Q = ec_add(Q, Q, p, b)
        n >>= 1
    return R


def j0_sanity():
    p, k, c, b, r = 31, 5, 1, 3, 43
    beta, lam = 5, 6
    assert is_prime(p) and is_prime(r)
    assert p == 2 ** k - c
    assert p % 3 == 1
    assert b % p != 0
    assert 3 < r
    assert (beta * beta + beta + 1) % p == 0
    assert (lam * lam + lam + 1) % r == 0

    points = []
    for x in range(p):
        rhs = (x * x * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                points.append((x, y))
    assert len(points) + 1 == r  # #E_b(F_31) = 42 + infinity = 43, prime, h = 1

    # Find a nonzero base point P and confirm phi(P) = [lambda] P.
    P = points[0]
    phiP = ((beta * P[0]) % p, P[1])
    assert phiP in points
    assert ec_mul(lam, P, p, b) == phiP

    # G6 = <-1, phi> orbit of P has 6 distinct points and phi^3 = id.
    negP = (P[0], (-P[1]) % p)
    phi2P = ((beta * phiP[0]) % p, phiP[1])
    phi3P = ((beta * phi2P[0]) % p, phi2P[1])
    assert phi3P == P
    orbit = {P, negP, phiP, (phiP[0], (-phiP[1]) % p),
             phi2P, (phi2P[0], (-phi2P[1]) % p)}
    assert len(orbit) == 6

    # Exact blinding map Q' = [u] phi^e(Q) + [v] P on curve points.
    Q = points[1]
    for u, v, e in [(1, 1, 0), (2, 3, 1), (4, 5, 2), (7, 11, 2)]:
        # phi^e(Q): apply phi e times.
        Qe = Q
        for _ in range(e):
            Qe = ((beta * Qe[0]) % p, Qe[1])
        lhs = ec_add(ec_mul(u, Qe, p, b), ec_mul(v, P, p, b), p, b)
        # Equivalent scalar relation if desired: u*lambda^e*log + v*log.
        assert lhs is None or lhs in points
        # Repetition with e+3 gives the same blinded point.
        Qe3 = Qe
        for _ in range(3):
            Qe3 = ((beta * Qe3[0]) % p, Qe3[1])
        assert Qe3 == Qe
    return {"p": p, "k": k, "c": c, "b": b, "r": r, "beta": beta,
            "lambda": lam, "orbit_size": len(orbit)}


def main():
    violations = 0

    exhaustive_count = 0
    for e_num in range(1, 6):
        for e_den in range(e_num, 9):
            for k in range(1, 5):
                for c_blind in range(1, 5):
                    for c_avg in range(1, 5):
                        for w_call in range(c_blind + c_avg, 13):
                            for w_wc in range(k * w_call, 31):
                                exhaustive_count += 1
                                if not h1_holds(e_num, e_den, k, c_blind,
                                                c_avg, w_call, w_wc):
                                    violations += 1

    state = 20270102
    random_checked = 0
    for _ in range(50000):
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        e_num = 1 + state % 1000
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        e_den = e_num + state % 1000
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        min_k = (e_den + e_num - 1) // e_num
        k = min_k + state % 50
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        c_blind = 1 + state % 1000
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        c_avg = 1 + state % 1000
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        w_call = c_blind + c_avg + state % 1000
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        w_wc = k * w_call + state % 1000
        random_checked += 1
        if not h1_holds(e_num, e_den, k, c_blind, c_avg, w_call, w_wc):
            violations += 1

    context = j0_sanity()
    result = {
        "ok": violations == 0,
        "exhaustive_checked": exhaustive_count,
        "random_checked": random_checked,
        "violations": violations,
        "j0_cm_context": context,
    }
    print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
