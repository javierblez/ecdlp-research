#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2863 (BIP32-HD.3):
End-to-end real-EC BIP-32 xpub derivation & non-hardened parent-key recovery on 10 j=0 curves.
"""
import hashlib
import hmac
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


def main():
    rng = random.Random(2863)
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

    xpub_ok = 0
    leak_ok = 0
    for p, b, n, G in curves:
        for idx in range(10):
            d_par = rng.randrange(2, n - 1)
            Q_par = ec_mul(d_par, G, p)
            cc = rng.randbytes(32)
            ser = Q_par[0].to_bytes(4, "big") + (Q_par[1] & 1).to_bytes(1, "big")
            tweak = int.from_bytes(hmac.new(cc, ser + idx.to_bytes(4, "big"), hashlib.sha512).digest()[:32], "big") % n
            if tweak == 0:
                tweak = 1
            d_child = (d_par + tweak) % n
            if d_child == 0:
                continue
            Q_child_priv = ec_mul(d_child, G, p)
            Q_child_xpub = ec_add(Q_par, ec_mul(tweak, G, p), p)
            assert Q_child_priv == Q_child_xpub
            xpub_ok += 1
            # Non-hardened parent recovery
            d_par_rec = (d_child - tweak) % n
            assert d_par_rec == d_par and ec_mul(d_par_rec, G, p) == Q_par
            leak_ok += 1

    print(json.dumps({
        "task": "T-2863",
        "curves_tested": len(curves),
        "xpub_derivations_ok": xpub_ok,
        "parent_recoveries_ok": leak_ok,
        "all_passed": True,
    }, indent=2))


if __name__ == "__main__":
    main()
