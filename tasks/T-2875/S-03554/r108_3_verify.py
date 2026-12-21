#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2875 (Pedersen-EC.3):
End-to-end real-EC Pedersen commitments & binding extraction on 10 certified j=0 curves.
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


def ec_mul(k, P, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def commit(m, r, G, H, p):
    return ec_add(ec_mul(m, G, p), ec_mul(r, H, p), p)


def main():
    rng = random.Random(2875)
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

    bal_ok = 0
    bind_ok = 0
    for p, b, n, G in curves:
        h_sec = rng.randrange(2, n - 1)
        H = ec_mul(h_sec, G, p)
        for _ in range(10):
            # Confidential 2-in 2-out balance
            mi1, mi2 = rng.randrange(1, n // 4), rng.randrange(1, n // 4)
            mo1 = rng.randrange(1, mi1 + mi2)
            mo2 = mi1 + mi2 - mo1
            ri1, ri2, ro1 = rng.randrange(1, n), rng.randrange(1, n), rng.randrange(1, n)
            ro2 = (ri1 + ri2 - ro1) % n
            lhs = ec_add(commit(mi1, ri1, G, H, p), commit(mi2, ri2, G, H, p), p)
            rhs = ec_add(commit(mo1, ro1, G, H, p), commit(mo2, ro2, G, H, p), p)
            assert lhs == rhs
            bal_ok += 1
            # Binding collision extraction
            m1, r1 = rng.randrange(1, n), rng.randrange(1, n)
            r2 = (r1 + 1) % n or 1
            m2 = (m1 + (r1 - r2) * h_sec) % n
            assert commit(m1, r1, G, H, p) == commit(m2, r2, G, H, p)
            h_rec = ((m1 - m2) * pow(r2 - r1, -1, n)) % n
            assert h_rec == h_sec and ec_mul(h_rec, G, p) == H
            bind_ok += 1

    print(json.dumps({
        "task": "T-2875",
        "curves_tested": len(curves),
        "balance_proofs_ok": bal_ok,
        "binding_extractions_ok": bind_ok,
        "all_passed": True,
    }, indent=2))


if __name__ == "__main__":
    main()
