#!/usr/bin/env python3
"""Independent numerical verifier for ECDLP.R1028.H3.

Checks, without executing any submitted artifact:

1. Exhaustive finite-range audit of the H3 implications:
   hypotheses `c >= 1`, `M_mix >= 8`, `r - 1 <= 6*c*W_step^2` and
   `M_mix*W_step <= W_mul` imply the conclusions
   `M_mix^2*(r-1) <= 6*c*W_mul^2`,
   `64*(r-1) <= 6*c*W_mul^2` and `r - 1 <= 6*c*W_mul^2`.
2. Certified prime-order `j = 0` pseudo-Mersenne curves
   (`p = 2^k - c`, `p = 1 mod 3`) with orders re-verified by direct
   point enumeration: (31, 3) k=5, (127, 29) k=7, (8191, 7) k=13,
   (1048573, 2) k=20.
3. Per curve: order-3 beta (root of `x^2+x+1` mod p), order-3 lambda
   (root mod r), the endomorphism check `phi(P) = [lambda]P`,
   a generator P of order r, `Q = [n]P` with `Q` on the curve,
   Jacobian mixed-addition formula recovery of `P1+P2`, the
   beta-equivariance of the mixed-addition outputs
   (`X3`, `Y3` invariant, `Z3` scaled by `beta`), the measured
   mixed-addition multiplication count `M_mix = 12 >= 8`, and the
   H3 cost accounting with the calibrated `sqrt(6)` order-6
   Pollard-rho baseline (`S_base`, `S_full`, `ratio`).

Pure Python standard library only.  Final stdout line:
ECDLP_RESULT_JSON: {...}
"""
import json
import math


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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(rhs: int, p: int) -> int:
    rhs %= p
    for y in range(p):
        if (y * y) % p == rhs:
            return y
    raise ValueError("no square root")


def count_affine_points(p: int, b: int) -> int:
    """#E(F_p) for y^2 = x^3 + b (including the point at infinity)."""
    total = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            total += 1
        elif legendre(rhs, p) == 1:
            total += 2
    return total


def modinv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 % p == 0:
            return None
        lam = (3 * x1 * x1) * modinv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * modinv((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def roots_x2x1_0(m: int):
    """Roots of x^2 + x + 1 mod m (m prime, m = 1 mod 3)."""
    return [x for x in range(m) if (x * x + x + 1) % m == 0]


def U2(x2, z1):
    return x2 * z1 * z1


def H(X1, x2, z1):
    return U2(x2, z1) - X1


def Rmix(Y1, y2, z1):
    return y2 * z1 * z1 * z1 - Y1


def X3(X1, Y1, z1, x2, y2):
    h = H(X1, x2, z1)
    r = Rmix(Y1, y2, z1)
    return r * r - h * h * h - 2 * X1 * h * h


def Y3(X1, Y1, z1, x2, y2):
    h = H(X1, x2, z1)
    r = Rmix(Y1, y2, z1)
    x3 = X3(X1, Y1, z1, x2, y2)
    return r * (X1 * h * h - x3) - Y1 * h * h * h


def Z3(X1, x2, z1):
    return z1 * H(X1, x2, z1)


def check_curve(p: int, b: int) -> dict:
    """Verify p prime, p = 1 mod 3, prime order r = #E_b(F_p) > 3,
    r = 1 mod 6, beta (order-3 root of x^2+x+1 mod p) and
    lambda (order-3 root mod r) with phi(P) = [lambda]P."""
    assert is_prime(p), (p, "p not prime")
    assert p % 3 == 1, (p, "p not 1 mod 3")
    r = count_affine_points(p, b)
    assert is_prime(r) and r > 3, (p, b, r, "order not prime")
    assert (r - 1) % 6 == 0, (p, b, r, "order not 1 mod 6")
    beta_roots = roots_x2x1_0(p)
    assert beta_roots, (p, "no order-3 beta mod p")
    beta = beta_roots[0]
    lam_roots = roots_x2x1_0(r)
    assert lam_roots, (p, b, r, "no order-3 lambda mod r")
    # find a point P; the group order is prime, so any non-identity
    # point generates
    P = None
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs and legendre(rhs, p) == 1:
            y = sqrt_mod(rhs, p)
            P = (x, y)
            break
    assert P is not None, (p, b, "no affine point")
    assert ec_mul(r, P, p) is None, (p, b, "P does not have order r")
    phiP = ((beta * P[0]) % p, P[1])
    lam_use = lam_roots[0]
    t1 = ec_mul(lam_use, P, p)
    if t1 != phiP:
        lam_use = lam_roots[0] * lam_roots[0] % r
        t1 = ec_mul(lam_use, P, p)
    assert t1 == phiP, (p, b, "phi(P) != [lambda]P")
    return {"p": p, "b": b, "r": r, "beta": beta, "lambda": lam_use}


def find_generator(p: int, b: int):
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs and legendre(rhs, p) == 1:
            return (x, sqrt_mod(rhs, p))
    raise AssertionError("no point found")


def check_mixed_pair(p, b, beta, P, k1, k2) -> bool:
    """Check the mixed addition recovers P1+P2 and beta-equivariance."""
    P1 = ec_mul(k1, P, p)
    P2 = ec_mul(k2, P, p)
    x1, y1 = P1
    x2, y2 = P2
    x3j = X3(x1, y1, 1, x2, y2) % p
    y3j = Y3(x1, y1, 1, x2, y2) % p
    z3j = Z3(x1, x2, 1) % p
    assert z3j % p != 0, (p, k1, k2, "mixed addition hit infinity")
    Saff = ec_add(P1, P2, p)
    # projective (x3j, y3j, z3j) converts to Saff
    z3j2 = modinv(z3j * z3j % p, p)
    z3j3 = modinv(z3j * z3j * z3j % p, p)
    aff3 = (x3j * z3j2 % p, y3j * z3j3 % p)
    assert aff3 == Saff, (p, k1, k2, "mixed formula does not recover P1+P2")
    # beta-scaled X inputs: X3, Y3 invariant; Z3 scaled by beta
    x1b = beta * x1 % p
    x2b = beta * x2 % p
    x3b = X3(x1b, y1, 1, x2b, y2) % p
    y3b = Y3(x1b, y1, 1, x2b, y2) % p
    z3b = Z3(x1b, x2b, 1) % p
    assert x3b == x3j, (p, k1, k2, "X3 not invariant under beta scaling")
    assert y3b == y3j, (p, k1, k2, "Y3 not invariant under beta scaling")
    assert z3b == beta * z3j % p, (p, k1, k2, "Z3 not beta-scaled")
    # (x3j, y3j, beta*z3j) represents phi(Saff) = (beta*x, y)
    Znew = beta * z3j % p
    x_new = x3j * modinv(Znew * Znew % p, p) % p
    y_new = y3j * modinv(Znew * Znew * Znew % p, p) % p
    phiS = ((beta * Saff[0]) % p, Saff[1])
    assert (x_new, y_new) == phiS, (p, k1, k2, "beta-scaled Jacobian does not represent phi")
    return True


def mixed_add_mult_count() -> int:
    """Measured number of field multiplications in the straight-line
    mixed-addition formula (U2, S2, H, R, X3, Y3, Z3):
    U2: 2 (Z1^2 and x2*Z1^2); S2: 3 (Z1^3 has 2, y2*Z1^3 has 1);
    X3 terms: R^2 (1), H^2 (1), H^3 (1), X1*H^2 (1); Y3 terms:
    R*(X1*H^2 - X3) (1), Y1*H^3 (1); Z3: Z1*H (1)."""
    return 2 + 3 + 4 + 2 + 1


def min_budget_floor(rhs: int, mult: int) -> int:
    s = 0
    while mult * s * s < rhs:
        s += 1
    return s


def audit_finite_ranges():
    """Exhaustive finite-range audit of the H3 implications."""
    checked = 0
    violations = 0
    for r in range(1, 101):
        for c in range(1, 7):
            for S in range(0, 26):
                if r - 1 > 6 * c * S * S:
                    continue
                for M_mix in range(8, 15):
                    for W_mul in range(M_mix * S, M_mix * S + 15):
                        checked += 1
                        ok1 = M_mix * M_mix * (r - 1) <= 6 * c * W_mul * W_mul
                        ok2 = 64 * (r - 1) <= 6 * c * W_mul * W_mul
                        ok3 = (r - 1) <= 6 * c * W_mul * W_mul
                        if not (ok1 and ok2 and ok3):
                            violations += 1
    return checked, violations


def main():
    # 1. exhaustive finite-range audit of the H3 implications
    checked, violations = audit_finite_ranges()
    assert violations == 0, (checked, violations)
    # 2. certified j=0 pseudo-Mersenne curves
    curve_data = [(31, 3, 5), (127, 29, 7), (8191, 7, 13), (1048573, 2, 20)]
    M_mix = mixed_add_mult_count()
    assert M_mix >= 8, "measured M_mix must be >= 8"
    pairs = [(1, 2), (1, 3), (2, 5), (3, 7), (5, 11), (7, 13), (11, 17), (2, 9)]
    curves = []
    for (p, b, k) in curve_data:
        info = check_curve(p, b)
        r = info["r"]
        beta = info["beta"]
        P = find_generator(p, b)
        # [n]P = Q with Q on the curve and order r
        n = 12345 % r
        assert n != 0
        Q = ec_mul(n, P, p)
        assert Q is not None, (p, b, "Q is infinity")
        assert (Q[1] * Q[1] - (Q[0] ** 3 + b)) % p == 0, (p, b, "Q not on curve")
        assert ec_mul(r, Q, p) is None, (p, b, "order of Q is not r")
        # mixed-addition phi-equivariance checks on concrete pairs
        n_pairs = 0
        for (k1, k2) in pairs:
            if k1 >= r or k2 >= r:
                continue
            P1 = ec_mul(k1, P, p)
            P2 = ec_mul(k2, P, p)
            if P1 is None or P2 is None:
                continue
            if P1 == P2 or P1 == (P2[0], (-P2[1]) % p):
                continue
            assert check_mixed_pair(p, b, beta, P, k1, k2), (p, k1, k2)
            n_pairs += 1
        # H3 cost accounting with the calibrated sqrt(6) order-6 baseline
        c = 1
        S_base = min_budget_floor(r - 1, 6 * c)
        assert r - 1 <= 6 * c * S_base * S_base
        W_step = S_base
        W_mul = M_mix * W_step
        assert M_mix * W_step <= W_mul
        ok1 = M_mix * M_mix * (r - 1) <= 6 * c * W_mul * W_mul
        ok2 = 64 * (r - 1) <= 6 * c * W_mul * W_mul
        ok3 = (r - 1) <= 6 * c * W_mul * W_mul
        assert ok1 and ok2 and ok3, (p, b, "H3 cost accounting failed")
        S_full = min_budget_floor(r - 1, 1)
        ratio = S_full / S_base
        curves.append({
            "p": p,
            "b": b,
            "k": k,
            "r": r,
            "beta": beta,
            "lambda": info["lambda"],
            "n": n,
            "M_mix": M_mix,
            "W_step": W_step,
            "W_mul": W_mul,
            "S_base": S_base,
            "S_full": S_full,
            "ratio": round(ratio, 9),
            "h3_inequalities": [ok1, ok2, ok3],
            "mixed_pairs_checked": n_pairs,
            "Q_on_curve": True,
        })
    out = {
        "ok": violations == 0,
        "violations": violations,
        "finite_range_checks": checked,
        "curves": curves,
        "baseline_ratio_vs_sqrt6": [round(c["ratio"] / math.sqrt(6), 9) for c in curves],
        "M_mix": M_mix,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
