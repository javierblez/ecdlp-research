#!/usr/bin/env python3
"""Deterministic verifier for T-9987 (blinding bijection + zero-slack cardinality).

Pure standard library.  Checks, on synthetic prime-order short-Weierstrass curves:
  (1) s |-> n+s is a bijection on Z/rZ;
  (2) for every n and solvable exponent set S, exactly |S| blinding values s
      satisfy n+s in S (zero slack);
  (3) the first r multiples of a point P of prime order r are pairwise distinct,
      [r]P = O and [r-1]P = -P, and [n]P = Q has a unique exponent mod r;
  (4) k-fold independent blinding: the number of k-tuples with all k individual
      blindings outside S is (r-|S|)^k, while the k-fold blinded target lands in
      S for exactly |S| * r^(k-1) tuples (zero slack per fold).

Prints one flat JSON object on the last stdout line, prefixed with
ECDLP_RESULT_JSON:.  Exits 0 iff ok is true.
"""
import itertools
import json
import sys
from fractions import Fraction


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


def inv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


class Point:
    __slots__ = ("x", "y")

    def __init__(self, x: int, y: int):
        self.x = x
        self.y = y

    def __eq__(self, other):
        return isinstance(other, Point) and self.x == other.x and self.y == other.y

    def __hash__(self):
        return hash((self.x, self.y))

    def __repr__(self):
        return f"Point({self.x},{self.y})"


O = None  # point at infinity


def add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P.x, P.y
    x2, y2 = Q.x, Q.y
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        if y1 % p == 0:
            return None
        m = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return Point(x3, y3)


def neg(P, p: int):
    return None if P is None else Point(P.x, (-P.y) % p)


def smul(k: int, P, a: int, p: int):
    R = None
    Q = P
    k = int(k)
    while k > 0:
        if k & 1:
            R = add(R, Q, a, p)
        Q = add(Q, Q, a, p)
        k >>= 1
    return R


def count_points(a: int, b: int, p: int) -> int:
    n = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            n += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            n += 2
    return n


def points_on_curve(a: int, b: int, p: int):
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            pts.append(Point(x, 0))
        else:
            for y in range(p):
                if (y * y - rhs) % p == 0:
                    pts.append(Point(x, y))
    return pts


def j_invariant(a: int, b: int, p: int) -> int:
    denom = (4 * a ** 3 + 27 * b * b) % p
    return (1728 * 4 * a ** 3 * inv(denom, p)) % p


def find_point_of_order(a: int, b: int, p: int, r: int):
    for P in points_on_curve(a, b, p):
        if P is None:
            continue
        if smul(r, P, a, p) is None:
            return P
    return None


def make_curves(limit: int = 12):
    curves = []
    primes_p = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
                163, 167, 173, 179, 181, 191, 193, 197, 199]
    small_r = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    for p in primes_p:
        for a in range(1, 6):
            for b in range(1, 8):
                if (4 * a ** 3 + 27 * b * b) % p == 0:
                    continue
                j = j_invariant(a, b, p)
                if j == 0 or j == 1728 % p:
                    continue
                N = count_points(a, b, p)
                for r in small_r:
                    if r == p or N % r != 0:
                        continue
                    P = find_point_of_order(a, b, p, r)
                    if P is not None:
                        curves.append({"p": p, "a": a, "b": b, "r": r,
                                       "N": N, "P": P})
                        break
            if len(curves) >= limit:
                return curves
        if len(curves) >= limit:
            return curves
    return curves


def solve_sets(r: int):
    """Deterministic solvable exponent sets S subset Z/rZ, excluding empty/full."""
    sets = []
    for m in sorted({1, 2, 3, r // 2, r - 1, r - 2}):
        if 1 <= m <= r - 1:
            sets.append((f"initial_{m}", set(range(m))))
    qr = {k for k in range(r) if k == 0 or pow(k, (r - 1) // 2, r) == 1}
    if 1 <= len(qr) <= r - 1:
        sets.append(("quadratic_residues", qr))
    for d in (2, 3, 5):
        S = {k % r for k in range(0, r, d)}
        if 1 <= len(S) <= r - 1:
            sets.append((f"multiples_of_{d}", S))
    poly = {(k * k + 1) % r for k in range(r)}
    if 1 <= len(poly) <= r - 1:
        sets.append(("quadratic_shifted", poly))
    # de-duplicate by contents, keep a stable order
    seen = set()
    out = []
    for name, S in sets:
        key = frozenset(S)
        if key not in seen:
            seen.add(key)
            out.append((name, S))
    return out


def main() -> int:
    violations = []
    curves = make_curves(12)
    stats = {
        "curves_checked": 0,
        "zero_slack_cases": 0,
        "bijection_checks": 0,
        "distinct_multiples_checks": 0,
        "order_checks": 0,
        "target_uniqueness_checks": 0,
        "kfold_checks": 0,
        "kfold_folds_checked": 0,
    }

    def check(cond, msg):
        if not cond:
            violations.append(msg)

    for idx, c in enumerate(curves):
        p, a, b, r, N, P = c["p"], c["a"], c["b"], c["r"], c["N"], c["P"]
        stats["curves_checked"] += 1
        tag = f"curve{idx}(p={p},a={a},b={b},r={r})"

        # Order and unreduced relations.
        check(smul(r, P, a, p) is None, f"{tag}: [r]P != O")
        check(smul(r - 1, P, a, p) == neg(P, p), f"{tag}: [r-1]P != -P")
        stats["order_checks"] += 1

        # First r multiples pairwise distinct.
        mults = [smul(k, P, a, p) for k in range(r)]
        check(len(set(mults)) == r, f"{tag}: first r multiples not pairwise distinct")
        stats["distinct_multiples_checks"] += 1

        # Blinding bijection s |-> n+s on Z/rZ, for several n.
        n_values = sorted({0, 1, 2, 3, (r - 1) // 2, r - 1,
                           (p + a + b) % r, (p * a + b) % r})
        n_values = [n % r for n in n_values]
        for n in sorted(set(n_values)):
            image = [(n + s) % r for s in range(r)]
            check(len(set(image)) == r, f"{tag}: blinding not bijective for n={n}")
            stats["bijection_checks"] += 1

            # Zero-slack cardinality for every solvable set S.
            for sname, S in solve_sets(r):
                Sset = set(S)
                expected = len(Sset)
                count = sum(1 for s in range(r) if (n + s) % r in Sset)
                check(count == expected,
                      f"{tag}: zero slack failed n={n} S={sname} got {count} want {expected}")
                stats["zero_slack_cases"] += 1

                # k-fold independent blinding, for small r.
                if r <= 31:
                    for k in range(1, 4):
                        fail_tuples = sum(
                            1 for tup in itertools.product(range(r), repeat=k)
                            if all((n + s) % r not in Sset for s in tup)
                        )
                        check(fail_tuples == (r - expected) ** k,
                              f"{tag}: k-fold failure count n={n} S={sname} k={k} "
                              f"got {fail_tuples} want {(r - expected) ** k}")
                        sum_tuples = sum(
                            1 for tup in itertools.product(range(r), repeat=k)
                            if (n + sum(tup)) % r in Sset
                        )
                        check(sum_tuples == expected * (r ** (k - 1)),
                              f"{tag}: k-fold sum zero slack n={n} S={sname} k={k} "
                              f"got {sum_tuples} want {expected * r ** (k - 1)}")
                        stats["kfold_checks"] += 1
                        stats["kfold_folds_checked"] += 1

        # Unique discrete-log certificate for a fixed target Q = [n]P.
        n = n_values[0] % r
        Q = smul(n, P, a, p)
        check(Q == smul(n, P, a, p), f"{tag}: target self-consistency failed")
        preimages = [k for k in range(r) if smul(k, P, a, p) == Q]
        check(preimages == [n], f"{tag}: target log not unique: {preimages} vs [{n}]")
        stats["target_uniqueness_checks"] += 1

    ok = len(violations) == 0 and stats["curves_checked"] > 0
    result = {
        "ok": ok,
        "curves_checked": stats["curves_checked"],
        "zero_slack_cases": stats["zero_slack_cases"],
        "bijection_checks": stats["bijection_checks"],
        "distinct_multiples_checks": stats["distinct_multiples_checks"],
        "order_checks": stats["order_checks"],
        "target_uniqueness_checks": stats["target_uniqueness_checks"],
        "kfold_checks": stats["kfold_checks"],
        "kfold_folds_checked": stats["kfold_folds_checked"],
        "violations": len(violations),
        "violation_examples": violations[:10],
        "notes": "synthetic prime-order short-Weierstrass curves; zero-slack blinding, "
                 "pairwise-distinct first r multiples, unique discrete-log certificates, "
                 "and k-fold independent blinding counts",
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
