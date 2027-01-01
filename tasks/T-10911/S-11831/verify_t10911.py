#!/usr/bin/env python3
"""Deterministic verifier for T-10911 (ECDLP.R1124.H1).

1. Exhaustive/boundary grid checks of both conservation statements.
2. A concrete Pohlig-Hellman factor-split discrete log on a small
   synthetic prime-field curve (p = 1009): factor the order of an
   explicit point, solve each prime-power factor subproblem by BSGS,
   recombine by CRT, and verify Q == [n]P exactly.

Pure stdlib. Final stdout line is ECDLP_RESULT_JSON: {...}.
"""
import json
import math


def grid_checks():
    rows = 0
    violations = 0
    tight = 0
    for W_A in range(0, 31):
        for W_B in range(0, 31):
            for A in {0, 1, W_A * W_A}:
                if A > W_A * W_A:
                    continue
                for B in {0, 1, W_B * W_B}:
                    if B > W_B * W_B:
                        continue
                    for extra in (0, 1, 3):
                        W_PH = W_A + W_B + extra
                        N = A * B
                        rows += 1
                        ok = (A + B <= W_PH ** 2 and B <= W_PH ** 2
                              and 4 * N <= W_PH ** 4)
                        violations += (not ok)
                        tight += (4 * N == W_PH ** 4)
    lift_rows = 0
    lift_violations = 0
    for e in range(1, 16):
        for W_step in range(0, 31):
            for q in {0, 1, W_step * W_step}:
                if q > W_step * W_step:
                    continue
                for extra in (0, 1, 5):
                    W_lift = e * W_step + extra
                    lift_rows += 1
                    ok = (e * e * q <= W_lift ** 2
                          and q <= W_lift ** 2)
                    lift_violations += (not ok)
    return {
        "factor_split_rows": rows,
        "factor_split_violations": violations,
        "factor_split_tight_4N_eq_WPH4": tight,
        "lift_rows": lift_rows,
        "lift_violations": lift_violations,
    }


# --- small synthetic curve arithmetic (affine, p prime > 3) ---
P_FIELD = 1009
A_COEF = 1
B_COEF = 1


def add(Pt, Qt):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2 and (y1 + y2) % P_FIELD == 0:
        return None
    if Pt == Qt:
        lam = (3 * x1 * x1 + A_COEF) * pow(2 * y1, -1, P_FIELD) % P_FIELD
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P_FIELD) % P_FIELD
    x3 = (lam * lam - x1 - x2) % P_FIELD
    y3 = (lam * (x1 - x3) - y1) % P_FIELD
    return (x3, y3)


def mul(k, Pt):
    R = None
    while k:
        if k & 1:
            R = add(R, Pt)
        Pt = add(Pt, Pt)
        k >>= 1
    return R


def factorize(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def bsgs(G, H, order):
    """Solve H = [x]G with 0 <= x < order; return (x, baby+giant steps)."""
    m = math.isqrt(order) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = add(cur, G)
    factor = mul(m, G)
    neg_factor = None if factor is None else (factor[0], (-factor[1]) % P_FIELD)
    cur = H
    for i in range(m + 1):
        if cur in table:
            x = (i * m + table[cur]) % order
            if mul(x, G) == H:
                return x, m + i
        cur = add(cur, neg_factor)
    raise AssertionError("BSGS failed")


def crt(residues, moduli):
    x, M = 0, 1
    for r, m in zip(residues, moduli):
        t = ((r - x) * pow(M, -1, m)) % m
        x += M * t
        M *= m
    return x % M


def ph_example():
    # Count points and find a point of maximal order by reduction.
    squares = {}
    for y in range(P_FIELD):
        squares.setdefault(y * y % P_FIELD, []).append(y)
    points = []
    for x in range(P_FIELD):
        rhs = (x ** 3 + A_COEF * x + B_COEF) % P_FIELD
        for y in squares.get(rhs, []):
            points.append((x, y))
    group_order = len(points) + 1
    fac = factorize(group_order)

    def point_order(Pt):
        ord_ = group_order
        for prime in fac:
            while ord_ % prime == 0 and mul(ord_ // prime, Pt) is None:
                ord_ //= prime
        return ord_

    best, best_ord = None, 0
    for Pt in points:
        o = point_order(Pt)
        if o > best_ord:
            best, best_ord = Pt, o
    order_fac = factorize(best_ord)
    n_true = 12345 % best_ord
    Q = mul(n_true, best)

    residues, moduli, factor_rows = [], [], []
    total_steps = 0
    for prime, exp in sorted(order_fac.items()):
        pe = prime ** exp
        cofactor = best_ord // pe
        G = mul(cofactor, best)   # order exactly pe
        H = mul(cofactor, Q)
        x, steps = bsgs(G, H, pe)
        assert mul(x, G) == H
        assert x == n_true % pe
        residues.append(x)
        moduli.append(pe)
        total_steps += steps
        factor_rows.append({
            "prime": prime, "exponent": exp, "prime_power": pe,
            "residue": x, "bsgs_steps": steps,
            "sqrt_prime_power_ceil": math.isqrt(pe) + 1,
        })
    n_found = crt(residues, moduli)
    assert n_found == n_true
    assert mul(n_found, best) == Q
    return {
        "p": P_FIELD, "a": A_COEF, "b": B_COEF,
        "group_order": group_order,
        "group_order_factorization": {str(k): v for k, v in fac.items()},
        "P": list(best), "order_P": best_ord,
        "order_P_factorization": {str(k): v for k, v in order_fac.items()},
        "n_true": n_true, "Q": list(Q), "n_recovered_crt": n_found,
        "factor_rows": factor_rows,
        "ph_total_bsgs_steps": total_steps,
        "direct_bsgs_steps_approx": math.isqrt(best_ord) + 1,
        "verified_Q_eq_nP": mul(n_found, best) == Q,
    }


def main():
    grid = grid_checks()
    ph = ph_example()
    ok = (grid["factor_split_violations"] == 0
          and grid["lift_violations"] == 0
          and ph["verified_Q_eq_nP"]
          and ph["n_recovered_crt"] == ph["n_true"])
    out = {"grid": grid, "pohlig_hellman_example": ph}
    print(json.dumps(out, indent=1, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": ok,
        "factor_split_rows": grid["factor_split_rows"],
        "lift_rows": grid["lift_rows"],
        "violations": grid["factor_split_violations"] + grid["lift_violations"],
        "order_P": ph["order_P"],
        "n_recovered": ph["n_recovered_crt"],
        "ph_total_bsgs_steps": ph["ph_total_bsgs_steps"],
    }, sort_keys=True))


if __name__ == "__main__":
    main()
