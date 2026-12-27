"""Independent finite-field check for T-9717 (R981 Step 3).

Verifies, with pure stdlib arithmetic written from scratch:
  1. diagonal specialization  semaev3(b,x,x,X) = -4*(x^3+b)*X + x*(x^3-8*b)
     exhaustively over F_p (primes p <= 61, all b, x, X);
  2. doubling-root equivalence  semaev3(b,x,x,X) = 0  <=>  X = dblX(x,y)
     for every on-curve point (x,y), y != 0, on y^2 = x^3 + b over F_p
     (odd primes p <= 61, all b, all X);
  3. full-diagonal collapse  semaev3(b,x,x,x) = -3*x*(x^3+4*b), and for
     p != 3 the root characterization semaev3(b,x,x,x) = 0 iff
     x = 0 or x^3 + 4*b = 0 (the 3-torsion x-coordinates);
  4. the same three identities on constructed on-curve points over two
     synthetic large prime fields (32-bit and 64-bit), deterministic LCG.

Prints exactly one JSON object as the last (only) stdout line.
"""
import json


def primes_upto(n):
    sieve = [True] * (n + 1)
    out = []
    for i in range(2, n + 1):
        if sieve[i]:
            out.append(i)
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return out


def semaev3(b, x1, x2, x3, p):
    return ((x1 * x2 + x2 * x3 + x3 * x1) ** 2
            - 4 * (x1 + x2 + x3) * (x1 * x2 * x3 + b)) % p


def dbl_x(x, y, p):
    slope = 3 * x * x * pow(2 * y, -1, p) % p
    return (slope * slope - 2 * x) % p


def main():
    diag_cases = 0
    root_cases = 0
    torsion_cases = 0
    large_cases = 0
    violations = 0

    for p in primes_upto(61):
        for b in range(p):
            # on-curve points for this (p, b), grouped by x
            ys_by_x = {}
            for x in range(p):
                rhs = (x ** 3 + b) % p
                ys = [y for y in range(p) if y * y % p == rhs]
                if ys:
                    ys_by_x[x] = ys
            for x in range(p):
                # (3) full-diagonal collapse + root characterization
                lhs = semaev3(b, x, x, x, p)
                rhs = (-3 * x * (x ** 3 + 4 * b)) % p
                torsion_cases += 1
                if lhs != rhs:
                    violations += 1
                if p != 3:
                    is_root = lhs == 0
                    expect_root = (x == 0) or ((x ** 3 + 4 * b) % p == 0)
                    if is_root != expect_root:
                        violations += 1
                for X in range(p):
                    # (1) diagonal specialization
                    lhs = semaev3(b, x, x, X, p)
                    rhs = (-4 * (x ** 3 + b) * X + x * (x ** 3 - 8 * b)) % p
                    diag_cases += 1
                    if lhs != rhs:
                        violations += 1
                # (2) doubling-root equivalence, odd p, y != 0
                if p != 2 and x in ys_by_x:
                    for y in ys_by_x[x]:
                        if y == 0:
                            continue
                        dx = dbl_x(x, y, p)
                        for X in range(p):
                            root_cases += 1
                            if (semaev3(b, x, x, X, p) == 0) != (X == dx):
                                violations += 1

    # (4) synthetic large prime fields, constructed on-curve points:
    # pick x, y by a fixed LCG, then set b = y^2 - x^3 so (x, y) is on
    # y^2 = x^3 + b by construction.  No real curve, key, or wallet.
    for p in (4294967291, 18446744069414584321):  # 32-bit and 64-bit primes
        state = 0x2545F4914F6CDD1D % p
        for _ in range(2000):
            state = (state * 6364136223846793005 + 1442695040888963407) % p
            x = state
            state = (state * 6364136223846793005 + 1442695040888963407) % p
            y = state if state != 0 else 1
            b = (y * y - x ** 3) % p
            dx = dbl_x(x, y, p)
            large_cases += 1
            if semaev3(b, x, x, dx, p) != 0:
                violations += 1
            if semaev3(b, x, x, (dx + 1) % p, p) == 0:
                violations += 1
            if semaev3(b, x, x, x, p) != (-3 * x * (x ** 3 + 4 * b)) % p:
                violations += 1
            X = (x + 12345) % p
            if semaev3(b, x, x, X, p) != (-4 * (x ** 3 + b) * X
                                           + x * (x ** 3 - 8 * b)) % p:
                violations += 1

    print(json.dumps({
        "ok": violations == 0,
        "task": "T-9717",
        "diag_cases": diag_cases,
        "root_cases": root_cases,
        "torsion_cases": torsion_cases,
        "large_cases": large_cases,
        "violations": violations,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
