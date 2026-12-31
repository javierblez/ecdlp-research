#!/usr/bin/env python3
"""Independent verifier for ECDLP.R1115.H1.

Statement: forall L1, L2, r, W in N, L1 * L2 >= r and W >= L1 + L2
  imply W * W >= 4 * r.

Method: deterministic brute-force counterexample search over small natural
numbers (pure stdlib), plus a tiny 2-sum meet-in-the-middle accounting
demonstration on a synthetic small prime-order curve. Prints a compact JSON
result object on the final stdout line.
"""

from __future__ import annotations

import json


def brute_force(max_val: int = 25):
    """Check the implication for all L1, L2, r, W in [0, max_val]."""
    checked = 0
    relevant = 0
    violations = []
    for L1 in range(max_val + 1):
        for L2 in range(max_val + 1):
            for r in range(max_val + 1):
                if L1 * L2 < r:
                    continue
                for W in range(L1 + L2, max_val + 1):
                    checked += 1
                    if L1 * L2 >= r and W >= L1 + L2:
                        relevant += 1
                        if W * W < 4 * r:
                            violations.append((L1, L2, r, W, W * W, 4 * r))
    return checked, relevant, violations


def ec_demo():
    """Tiny 2-sum MITM accounting demo on a synthetic prime-order curve.

    Finds a small prime-order subgroup <P> of E/F_p, picks Q = [n]P, and
    exhibits list-size accounting: covering requires L1 * L2 >= r and the
    work floor W^2 >= 4r applies to any W >= L1 + L2.
    """

    def on_curve(p, a, b, x):
        return (x * x * x + a * x + b) % p

    def sqroots_mod_p(y, p):
        return [x for x in range(p) if x * x % p == y % p]

    def point_order(p, a, b, P):
        # brute-force multiples until O (represented as None)
        acc = None
        for n in range(1, p + 2):
            if acc is None:
                acc = P
            else:
                acc = ec_add(p, a, b, acc, P)
            if acc is None:
                return n
        return None

    def ec_add(p, a, b, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2 and (y1 + y2) % p == 0:
            return None
        if P == Q:
            m = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
        else:
            m = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (m * m - x1 - x2) % p
        y3 = (m * (x1 - x3) - y1) % p
        return x3, y3

    def ec_mul(p, a, b, P, n):
        R = None
        acc = P
        while n:
            if n & 1:
                R = ec_add(p, a, b, R, acc)
            acc = ec_add(p, a, b, acc, acc)
            n >>= 1
        return R

    found = None
    for p in (17, 19, 23, 29, 31, 43, 61):
        for a in range(3):
            for b in range(1, 4):
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                pts = []
                for x in range(p):
                    rhs = on_curve(p, a, b, x)
                    for y in sqroots_mod_p(rhs, p):
                        pts.append((x, y))
                N = len(pts) + 1  # +1 for the point at infinity
                # prime subgroup order: look for a point of prime order r
                for P in pts:
                    r = point_order(p, a, b, P)
                    if r is not None and r > 4 and is_prime(r):
                        found = (p, a, b, P, r, N)
                        break
                if found:
                    break
            if found:
                break
        if found:
            break

    p, a, b, P, r, N = found
    n = 3 % r
    Q = ec_mul(p, a, b, P, n)
    # List sizes with L1 * L2 >= r; R2 indices spaced by L1 so that the pair
    # sums i + j cover every residue mod r (genuine covering of the subgroup).
    L1 = 1
    while L1 * L1 < r:
        L1 += 1
    L2 = -(-r // L1)  # ceil(r / L1)
    assert L1 * L2 >= r
    W = L1 + L2
    R1_idx = list(range(L1))
    R2_idx = [j * L1 for j in range(L2)]  # i + j*L1 covers [0, L1*L2) ⊇ Z/rZ
    sums = {(i + j) % r for i in R1_idx for j in R2_idx}
    covering = len(sums) == r
    # 2-sum collision: [i]P + [j]P + [n]P = O  <=>  i + j + n == 0 mod r
    target = (-n) % r
    hit = next(
        ((i, j) for i in R1_idx for j in R2_idx if (i + j) % r == target), None
    )
    assert hit is not None and covering
    # Verify the exhibited collision directly with the EC group law.
    i, j = hit
    Ri = ec_mul(p, a, b, P, i)
    Rj = ec_mul(p, a, b, P, j)
    collision_verified = (
        ec_add(p, a, b, ec_add(p, a, b, Ri, Rj), Q) is None
    )
    assert collision_verified
    return {
        "curve": f"y^2 = x^3 + {a}x + {b} over F_{p}",
        "subgroup_order_r": r,
        "n": n,
        "Q_is_nP": Q is not None,
        "L1": L1,
        "L2": L2,
        "L1_times_L2_ge_r": L1 * L2 >= r,
        "W": W,
        "W_square": W * W,
        "4r": 4 * r,
        "floor_holds": W * W >= 4 * r,
        "pair_sums_cover_subgroup": covering,
        "collision_found": hit is not None,
        "collision": hit,
        "collision_verified_by_group_law": collision_verified,
    }


def is_prime(x: int) -> bool:
    if x < 2:
        return False
    d = 2
    while d * d <= x:
        if x % d == 0:
            return False
        d += 1
    return True


def main() -> None:
    checked, relevant, violations = brute_force(25)
    demo = ec_demo()
    ok = relevant > 0 and not violations and demo["floor_holds"]
    result = {
        "ok": ok,
        "theorem": "ECDLP.R1115.H1",
        "statement": "L1 * L2 >= r and W >= L1 + L2 imply W * W >= 4 * r",
        "method": "deterministic brute-force counterexample search over small naturals "
        + "(pure stdlib) plus synthetic 2-sum MITM curve demo",
        "cases_checked": checked,
        "relevant_cases": relevant,
        "violations": violations[:5],
        "curve_demo": demo,
        "conclusion": "no counterexample found; the quadratic work floor W^2 >= 4r holds",
    }
    print(json.dumps(result))


if __name__ == "__main__":
    main()
