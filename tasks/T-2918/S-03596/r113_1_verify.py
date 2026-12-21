#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R113.1 (BIP-341 Taproot key-path tweaking)."""
import hashlib
import json
import math
import random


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
    rng = random.Random(1131)
    p = 1009
    for b in range(2, 30):
        cnt = 1 + sum(1 if (x * x * x + b) % p == 0 else (2 if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1 else 0) for x in range(p))
        if all(cnt % d != 0 for d in range(2, math.isqrt(cnt) + 1)):
            r = cnt
            G = next((x, next(c for c in range(1, p) if (c * c) % p == (x * x * x + b) % p)) for x in range(1, p) if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1)
            break

    for i in range(100):
        d = rng.randrange(2, r - 1)
        P = ec_mul(d, G, p)
        t = int.from_bytes(hashlib.sha256(f"TapTweak:{P[0]}:{i}".encode()).digest(), "big") % r
        if (d + t) % r == 0:
            continue
        Q_pub = ec_add(P, ec_mul(t, G, p), p)
        Q_priv = ec_mul((d + t) % r, G, p)
        assert Q_pub == Q_priv
    print(json.dumps({"step": "R113.1", "p": p, "r": r, "trials": 100, "all_taproot_tweaks_ok": True}, indent=2))


if __name__ == "__main__":
    main()
