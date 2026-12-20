#!/usr/bin/env python3
"""Generate matched j=0 curves for the T-1891 arithmetic benchmark."""
import hashlib
import json
import math
from pathlib import Path

MASK64 = (1 << 64) - 1

def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        s += 1
        d //= 2
    # Deterministic for every unsigned 64-bit integer.
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def tonelli(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    c = pow(z, q, p)
    x = pow(n, (q + 1) // 2, p)
    t = pow(n, q, p)
    m = s
    while t != 1:
        i, u = 1, t * t % p
        while u != 1:
            u = u * u % p
            i += 1
            if i == m:
                raise ValueError("Tonelli failure")
        b = pow(c, 1 << (m - i - 1), p)
        x = x * b % p
        t = t * b * b % p
        c = b * b % p
        m = i
    return x

def add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    X, Y = Q
    if x == X:
        if (y + Y) % p == 0:
            return None
        slope = 3 * x * x * pow(2 * y, p - 2, p) % p
    else:
        slope = (Y - y) * pow((X - x) % p, p - 2, p) % p
    z = (slope * slope - x - X) % p
    return z, (slope * (x - z) - y) % p

def mul(n, P, p):
    R = None
    while n:
        if n & 1:
            R = add(R, P, p)
        P = add(P, P, p)
        n //= 2
    return R

def order_candidates(p):
    root = tonelli(p - 3, p)
    if root is None:
        return []
    a, b = 2 * p, root if root % 2 == 0 else p - root
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    if b == 0 or rem <= 0 or rem % 3:
        return []
    v = math.isqrt(rem // 3)
    if 3 * v * v != rem:
        return []
    t = b
    values = [p + 1 - t, p + 1 + t]
    for sv in (-1, 1):
        num = t + sv * 3 * v
        if num % 2 == 0:
            values.extend((p + 1 - num // 2, p + 1 + num // 2))
    return sorted(set(values))

def curve_for_prime(p, bits):
    candidates = [r for r in order_candidates(p)
                  if r.bit_length() == bits and r % 3 == 1 and is_prime(r)]
    if not candidates:
        return None
    beta = next((pow(g, (p - 1) // 3, p) for g in range(2, 100)
                 if pow(g, (p - 1) // 3, p) != 1), None)
    if beta is None:
        return None
    for b in range(1, 60):
        P = None
        for x in range(1, 200):
            y = tonelli((x * x * x + b) % p, p)
            if y not in (None, 0):
                P = (x, y)
                break
        if P is None:
            continue
        for r in candidates:
            if mul(r, P, p) is not None:
                continue
            target = (beta * P[0] % p, P[1])
            for g in range(2, 100):
                base = pow(g, (r - 1) // 3, r)
                if base == 1:
                    continue
                for lam in (base, base * base % r):
                    if lam != 1 and mul(lam, P, p) == target:
                        return {"p": p, "b": b, "r": r, "Px": P[0], "Py": P[1],
                                "beta": beta, "lam": lam}
    return None

def generate(bits, kind):
    top = 1 << bits
    if kind == "pm":
        candidates = (top - c for c in range(3, 30000, 6))
    else:
        start = top - top // 7
        start -= (start - 1) % 6
        candidates = range(start, top // 2, -6)
    tested = 0
    for p in candidates:
        if not is_prime(p):
            continue
        tested += 1
        curve = curve_for_prime(p, bits)
        if curve is None:
            continue
        seed = int.from_bytes(hashlib.sha256(
            f"T-1891|{bits}|{kind}|v1".encode()).digest()[:8], "big")
        c = top - p
        return {"id": f"{kind}{bits}", "bits": bits, "kind": kind,
                "c": c, "seed": seed, "prime_candidates_tested": tested, **curve}
    raise RuntimeError((bits, kind, "no curve"))

def main():
    rows = [generate(bits, kind) for bits in (32, 44, 52) for kind in ("pm", "general")]
    doc = {"schema": "t1891-config-v1", "curves": rows}
    Path("t1891/config.json").write_text(json.dumps(doc, indent=2) + "\n")
    columns = ["id", "bits", "kind", "p", "c", "b", "r", "Px", "Py", "beta", "lam", "seed"]
    with Path("t1891/config.tsv").open("w") as out:
        out.write(" ".join(columns) + "\n")
        for row in rows:
            out.write(" ".join(str(row[k]) for k in columns) + "\n")
    for row in rows:
        print(row["id"], "p=", row["p"], "c=", row["c"], "r=", row["r"],
              "tested=", row["prime_candidates_tested"])

if __name__ == "__main__":
    main()
