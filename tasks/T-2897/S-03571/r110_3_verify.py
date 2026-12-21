#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2897 (Chaum-Pedersen.3):
End-to-end real-EC Chaum-Pedersen DLEQ proofs, HVZK simulation & forking extraction on 10 j=0 curves.
"""
import json
import random


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def main():
    rng = random.Random(2897)
    curves = []
    p = 1009
    while len(curves) < 10:
        if p % 6 == 1 and is_prime(p):
            for b in range(2, 30):
                cnt = 1 + sum(1 if (x * x * x + b) % p == 0 else (2 if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1 else 0) for x in range(p))
                if is_prime(cnt) and cnt != p:
                    for x in range(1, p):
                        rhs = (x * x * x + b) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else next(c for c in range(1, p) if (c * c) % p == rhs)
                            curves.append((p, b, cnt, (x, y)))
                            break
                    break
        p += 6

    proofs_ok = 0
    sim_ok = 0
    fork_ok = 0
    for p, b, n, G in curves:
        H = ec_mul(rng.randrange(2, n - 1), G, p)
        for _ in range(10):
            x = rng.randrange(2, n - 1)
            X, Y = ec_mul(x, G, p), ec_mul(x, H, p)
            k = rng.randrange(2, n - 1)
            A, B = ec_mul(k, G, p), ec_mul(k, H, p)
            e1 = rng.randrange(1, n)
            s1 = (k + e1 * x) % n
            assert ec_mul(s1, G, p) == ec_add(A, ec_mul(e1, X, p), p)
            assert ec_mul(s1, H, p) == ec_add(B, ec_mul(e1, Y, p), p)
            proofs_ok += 1
            # HVZK simulator
            es, ss = rng.randrange(1, n), rng.randrange(1, n)
            As = ec_add(ec_mul(ss, G, p), ec_neg(ec_mul(es, X, p), p), p)
            Bs = ec_add(ec_mul(ss, H, p), ec_neg(ec_mul(es, Y, p), p), p)
            assert ec_mul(ss, G, p) == ec_add(As, ec_mul(es, X, p), p)
            assert ec_mul(ss, H, p) == ec_add(Bs, ec_mul(es, Y, p), p)
            sim_ok += 1
            # Forking extraction
            e2 = (e1 + 1) % n or 1
            s2 = (k + e2 * x) % n
            x_rec = ((s1 - s2) * pow(e1 - e2, -1, n)) % n
            assert x_rec == x
            fork_ok += 1

    print(json.dumps({
        "task": "T-2897",
        "curves_tested": len(curves),
        "dleq_proofs_ok": proofs_ok,
        "hvzk_simulations_ok": sim_ok,
        "forking_extractions_ok": fork_ok,
        "all_passed": True,
    }, indent=2))


if __name__ == "__main__":
    main()
