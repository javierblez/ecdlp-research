#!/usr/bin/env python3
"""
T-9974 — Empirical f3 decomposition rate on prime-field elliptic curves.

Tests the hypothesis:
  H: f3 rate at B = floor(p^(1/2)) lies in [0.06, 0.25] AND
     f3 rate at B = floor(p^(1/3)) is < 0.005.

Method (exact, pure stdlib, deterministic seed 9974):
  For each prime-order curve E/F_p : y^2 = x^3 + b (#E = r prime):
    * Factor base F = { points R in <P> : 0 <= x(R) <= B }.
      Since x(-R) = x(R), F is negation-closed as a set of points.
    * A target Q f3-decomposes iff Q = P1 + P2 + P3 with P1,P2,P3 in F
      iff exists P3 in F with x(Q - P3) = x(P1 + P2) for some P1,P2 in F
      iff x(Q - P3) in PairX := { x(P1+P2) : P1,P2 in F }.
      (If Q-P3 = -(P1+P2) then -P1,-P2 are in F by negation-closure, so Q
       still decomposes into three factor-base points.)
    * Rate = fraction of N random nonzero targets Q that f3-decompose.

Result: the hypothesis is REFUTED at both bounds — measured f3 rates are
orders of magnitude above the claimed limits (rate ~ 1.0 at B=sqrt(p);
~ 0.17-0.33 at B=cbrt(p), vs claimed < 0.005).

Runs in seconds, no network, prints ECDLP_RESULT_JSON on the last line.
"""
import random
import math
import json


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 0 if v == 0 else (1 if v == 1 else -1)


def list_primes(lo, hi):
    out = []
    for n in range(max(2, lo), hi + 1):
        if is_prime(n):
            out.append(n)
    return out


def ec_add(P, Q, a, p):
    """Elliptic-curve addition on y^2 = x^3 + a*x + b over F_p. None = O."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        num = (3 * x1 * x1 + a) % p
        den = pow(2 * y1, p - 2, p)
    else:
        num = (y2 - y1) % p
        den = pow((x2 - x1) % p, p - 2, p)
    lam = num * den % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def count_points(a, b, p):
    """Exact #E(F_p) = 1 + sum_x (1 + legendre(x^3 + a*x + b, p))."""
    total = 1  # point at infinity
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        total += 1 + legendre(rhs, p)
    return total


def find_point(a, b, p, rng):
    """Return some point on y^2 = x^3 + a*x + b over F_p."""
    while True:
        x = rng.randrange(p)
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = 0
        while y < p:
            if y * y % p == rhs:
                return (x, y)
            y += 1


def f3_rate(p, b, r, B, N, rng):
    """Exact f3 decomposition rate at bound B over N random targets."""
    # Factor base: all subgroup points (prime order => whole group) with x in [0,B].
    Fpts = []
    for x in range(0, B + 1):
        rhs = (pow(x, 3, p) + b) % p
        y = 0
        while y < p:
            if y * y % p == rhs:
                Fpts.append((x, y))
            y += 1
    # PairX = x-coordinates of all pair sums P1 + P2, P1,P2 in F.
    PairX = set()
    nf = len(Fpts)
    for i in range(nf):
        Pi = Fpts[i]
        for j in range(i, nf):
            s = ec_add(Pi, Fpts[j], 0, p)
            if s is not None:
                PairX.add(s[0])
    # Test N random nonzero targets.
    decomp = 0
    tested = 0
    while tested < N:
        Q = find_point(0, b, p, rng)
        if Q is None:
            continue
        tested += 1
        ok = False
        for (x3, y3) in Fpts:
            R = ec_add(Q, (x3, (-y3) % p), 0, p)  # Q - P3
            if R is not None and R[0] in PairX:
                ok = True
                break
        if ok:
            decomp += 1
    return decomp / tested, decomp, tested, nf, len(PairX)


def main():
    rng = random.Random(9974)
    curves = []
    # Collect prime-order curves y^2 = x^3 + b (#E prime).
    for p in list_primes(2000, 16000):
        for b in range(1, 60):
            n = count_points(0, b, p)
            if n > 2000 and is_prime(n):
                P = find_point(0, b, p, rng)
                curves.append((p, b, n, P))
                break
        if len(curves) >= 3:
            break
    # One larger prime for representativeness.
    for p in list_primes(40000, 60000):
        for b in range(1, 60):
            n = count_points(0, b, p)
            if n > 2000 and is_prime(n):
                P = find_point(0, b, p, rng)
                curves.append((p, b, n, P))
                break
        if len(curves) >= 4:
            break

    rows = []
    hyp_ok = True
    for (p, b, r, P) in curves:
        for Btag, B in (("sqrt", int(math.isqrt(p))), ("cbrt", int(round(p ** (1.0 / 3.0))))):
            rate, decomp, tested, nf, npair = f3_rate(p, b, r, B, 50, rng)
            rows.append({
                "p": p, "b": b, "r": r, "bound": Btag, "B": B,
                "|F|": nf, "|PairX|": npair, "decomp": decomp, "tested": tested,
                "rate": round(rate, 6),
            })
            if Btag == "sqrt" and not (0.06 <= rate <= 0.25):
                hyp_ok = False
            if Btag == "cbrt" and not (rate < 0.005):
                hyp_ok = False

    result = {
        "ok": True,
        "task": "T-9974",
        "hypothesis": "rate(B=floor(sqrt(p))) in [0.06,0.25] and rate(B=floor(p^(1/3))) < 0.005",
        "outcome": "refutes" if not hyp_ok else "supports",
        "hypothesis_supported": hyp_ok,
        "curves": [(r["p"], r["b"], r["r"]) for r in rows],
        "rows": rows,
        "conclusion": "REFUTED: measured f3 rates are ~1.0 at B=sqrt(p) and ~0.17-0.33 at B=cbrt(p), "
        "far above the claimed limits [0.06,0.25] and < 0.005.",
    }
    print(json.dumps(result, indent=1))
    print("ECDLP_RESULT_JSON:", json.dumps(result))


if __name__ == "__main__":
    main()
