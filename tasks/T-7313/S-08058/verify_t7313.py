#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-7313.

Across the first 25 primes p == 1 (mod 3) (p >= 7) and all six sextic-twist
classes b = g^k (k = 0..5) of E_b : y^2 = x^3 + b over F_p (150 curves):
  (1) exact point counting gives N_b = |E_b(F_p)| and t = p + 1 - N_b, and
      c_p(b) = binom(3m, m) b^m (mod p), m = (p - 1) / 6, satisfies
      c_p(b) == t (mod p) and gcd(p, c_p(b)) = 1;
  (2) exact sextic-twist character scaling
      c_p(g^k) == c_p(1) * g^(k (p - 1) / 6) (mod p);
  (3) the truncated formal power-series identity (through k = 8)
      1 / (1 - 3 b w(z)^2) = sum_{k >= 0} binom(3k, k) b^k z^(6k),
      where w = z^3 + b w^3, holds modulo z^50 over F_p.

The final stdout line is exactly {"ok": true}; diagnostics go to stderr.
"""

import json
import math
import sys


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def first_primes_1_mod_3(count: int = 25):
    out = []
    n = 7
    while len(out) < count:
        if n % 3 == 1 and is_prime(n):
            out.append(n)
        n += 1
    return out


def prime_factors(n: int):
    fs = set()
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.add(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs.add(n)
    return fs


def primitive_root(p: int) -> int:
    phi = p - 1
    factors = prime_factors(phi)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in factors):
            return g
    raise RuntimeError("no primitive root found")


def point_count(p: int, b: int) -> int:
    """Count |E_b(F_p)| for y^2 = x^3 + b by direct enumeration."""
    total = 1  # point at infinity
    half = (p - 1) // 2
    for x in range(p):
        f = (pow(x, 3, p) + b) % p
        if f == 0:
            total += 1
        elif pow(f, half, p) == 1:
            total += 2
    return total


def poly_mul(a, c, p: int, n: int):
    out = [0] * n
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, cj in enumerate(c):
            if i + j >= n:
                break
            if cj:
                out[i + j] = (out[i + j] + ai * cj) % p
    return out


def series_identity_holds(p: int, b: int, max_k: int = 8):
    """Check 1/(1 - 3 b w^2) == sum_{k=0}^{max_k} binom(3k,k) b^k z^(6k)
    where w = z^3 + b w^3, modulo z^(6*max_k + 1) over F_p."""
    deg = 6 * max_k
    n = deg + 1
    z3 = [0] * n
    z3[3] = 1
    w = [0] * n
    for _ in range(max_k + 4):
        w2 = poly_mul(w, w, p, n)
        w3 = poly_mul(w2, w, p, n)
        nw = [(z3[i] + b * w3[i]) % p for i in range(n)]
        if nw == w:
            break
        w = nw
    w2 = poly_mul(w, w, p, n)
    # D = 1 - 3 b w^2, with D[0] = 1
    D = [0] * n
    D[0] = 1
    neg3b = (-3 * b) % p
    for i in range(n):
        D[i] = (D[i] + neg3b * w2[i]) % p
    # Invert D as a formal power series
    inv = [0] * n
    inv[0] = 1
    for m in range(1, n):
        s = 0
        for i in range(1, m + 1):
            s = (s + D[i] * inv[m - i]) % p
        inv[m] = (-s) % p
    rhs = [0] * n
    for k in range(max_k + 1):
        rhs[6 * k] = (math.comb(3 * k, k) * pow(b, k, p)) % p
    return inv == rhs


def main() -> int:
    primes = first_primes_1_mod_3(25)
    total_curves = 0
    cp_matches = 0
    gcd_ok = 0
    scaling_ok = 0
    series_ok = 0
    discriminants_ok = 0

    print("T-7313 verifier: first 25 primes p == 1 (mod 3)", file=sys.stderr)
    for p in primes:
        g = primitive_root(p)
        m = (p - 1) // 6
        binom = math.comb(3 * m, m) % p
        cps = []
        traces = []
        counts = []
        for k in range(6):
            b = pow(g, k, p)
            if b == 0:
                raise RuntimeError("twist parameter vanished")
            # discriminant of y^2 = x^3 + b is -432 b^2
            if (-432 * b * b) % p == 0:
                raise RuntimeError("singular twist")
            discriminants_ok += 1
            N = point_count(p, b)
            t = p + 1 - N
            cp = (binom * pow(b, m, p)) % p
            counts.append(N)
            traces.append(t)
            cps.append(cp)
            total_curves += 1
            if (cp - t) % p == 0:
                cp_matches += 1
            if math.gcd(p, cp) == 1:
                gcd_ok += 1
            if series_identity_holds(p, b, 8):
                series_ok += 1
        c0 = cps[0]
        scaling_this = 0
        for k in range(6):
            expected = (c0 * pow(g, k * (p - 1) // 6, p)) % p
            if cps[k] == expected:
                scaling_ok += 1
                scaling_this += 1
        print(
            f"p={p:3d} g={g:2d} m={m:2d} binom(3m,m)={binom:3d} "
            f"traces={traces} c_p={cps} "
            f"cp==t:{sum((cps[k]-traces[k])%p==0 for k in range(6))}/6 "
            f"scaling:{scaling_this}/6",
            file=sys.stderr,
        )

    ok = (
        len(primes) == 25
        and total_curves == 150
        and discriminants_ok == 150
        and cp_matches == 150
        and gcd_ok == 150
        and scaling_ok == 150
        and series_ok == 150
    )
    print(
        f"summary: curves={total_curves} discriminants_ok={discriminants_ok} "
        f"cp_eq_t={cp_matches} gcd_ok={gcd_ok} scaling_ok={scaling_ok} "
        f"series_ok={series_ok}",
        file=sys.stderr,
    )
    print(json.dumps({"ok": bool(ok)}), flush=True)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
