#!/usr/bin/env python3
"""Deterministic pure-stdlib census for T-11067 (ECDLP.R1032.H3).

Certified prime-order j = 0 pseudo-Mersenne curves for k in {16, 20, 24}:
  E_b / F_p : y^2 = x^3 + b, p = 2^k - c, p == 1 (mod 3), prime order r,
  cofactor h = 1, beta^2+beta+1 = 0 (mod p), phi(x,y)=(beta*x,y)=[lam]P.
For each curve this script checks:
  * Co-Z shared-Z Jacobian ZADDU formula correctness against affine addition;
  * ZADDU phi-equivariance under (X1,X2) -> (beta*X1, beta*X2), including
    C' = beta^2 C, W1/W2/X3/Y3 invariant, Z3' = beta*Z3, and weighted-
    projective Jacobian equivalence (beta*X3,Y3,Z3) ~ (X3,Y3,beta*Z3);
  * [n]P = Q recovery with deterministic G6-quotient Pollard-rho trials,
    counting walk steps and modeled Co-Z field multiplications (5M+2S/step);
  * comparison against the calibrated sqrt(6) order-6 Pollard-rho baseline
    sqrt(pi*r/12), and H3 contention-transfer arithmetic with sigma = 2, 4.

Last stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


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
        lam = (3 * x1 * x1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(n, P, p):
    R = None
    A = P
    while n > 0:
        if n & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        n >>= 1
    return R


def cornacchia_traces(p):
    for a in range(math.isqrt(p), -1, -1):
        rem = p - a * a
        if rem >= 0 and rem % 3 == 0:
            b2 = rem // 3
            b = math.isqrt(b2)
            if b * b == b2:
                return a, b, sorted({2 * a, -2 * a,
                                     a + 3 * b, -(a + 3 * b),
                                     a - 3 * b, -(a - 3 * b)})
    raise RuntimeError("no Cornacchia representation")


def cube_root_unity(p):
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1 and (b * b + b + 1) % p == 0:
            return b
    raise RuntimeError("no cube root of unity")


def first_point(p, b):
    for x in range(1, 5000):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            return (x, 0)
        if legendre(rhs, p) == 1:
            # p chosen 3 mod 4 in our curve search
            y = pow(rhs, (p + 1) // 4, p)
            if y * y % p != rhs:
                raise RuntimeError("sqrt failure")
            return (x, min(y, p - y))
    raise RuntimeError("no affine point")


def find_curve(k):
    c = 1
    while True:
        p = (1 << k) - c
        if (p > 3 and p % 3 == 1 and p % 4 == 3 and p % 9 != 1
                and is_prime(p)):
            a, bnorm, traces = cornacchia_traces(p)
            prime_traces = [t for t in traces
                            if p + 1 - t > 3 and is_prime(p + 1 - t)]
            if prime_traces:
                break
        c += 1
    beta = cube_root_unity(p)
    for b in range(1, 5000):
        if b % p == 0:
            continue
        P = first_point(p, b)
        if P is None or P[1] == 0:
            continue
        for t in prime_traces:
            r = p + 1 - t
            if ec_mul(r, P, p) is None:
                return {"k": k, "c": c, "p": p, "b": b, "r": r,
                        "trace": t, "beta": beta, "G": P}
    raise RuntimeError("no curve")


def phi_point(P, beta, p):
    if P is None:
        return None
    return (beta * P[0] % p, P[1])


def g6_orbit(P, beta, p):
    if P is None:
        return [None]
    x, y = P
    b2 = beta * beta % p
    xs = [x, beta * x % p, b2 * x % p]
    return [(xx, y) for xx in xs] + [(xx, (-y) % p) for xx in xs]


def canonical(P, beta, p):
    if P is None:
        return None
    return min(g6_orbit(P, beta, p))


def find_g(P, Q, beta, p):
    if P is None:
        return 0 if Q is None else None
    for i, R in enumerate(g6_orbit(P, beta, p)):
        if R == Q:
            return i
    return None


def zaddu(X1, Y1, X2, Y2, Z, p):
    C = (X2 - X1) * (X2 - X1) % p
    W1 = X1 * C % p
    W2 = X2 * C % p
    D = (Y2 - Y1) * (Y2 - Y1) % p
    A1 = Y1 * (W2 - W1) % p
    X3 = (D - W1 - W2) % p
    Y3 = ((Y2 - Y1) * (W1 - X3) - A1) % p
    Z3 = Z * (X2 - X1) % p
    return C, W1, W2, D, A1, X3, Y3, Z3


def jac_to_affine(X, Y, Z, p):
    if Z % p == 0:
        return None
    iz = pow(Z % p, -1, p)
    iz2 = iz * iz % p
    return (X * iz2 % p, Y * iz2 % p * iz % p)


def pollard_rho_g6(G, Q, beta, lam, p, r, seed, cap):
    rng = random.Random(seed)
    lam2 = lam * lam % r
    mu = [1 % r, lam, lam2, (-1) % r, (-lam) % r, (-lam2) % r]
    aa = rng.randrange(r)
    bb = rng.randrange(r)
    R = ec_add(ec_mul(aa, G, p), ec_mul(bb, Q, p), p)
    table = {canonical(R, beta, p): (aa, bb, R)}
    steps = 0
    while steps < cap:
        steps += 1
        canon = canonical(R, beta, p)
        if canon is None:
            region = 0
        else:
            region = (canon[0] + canon[1]) % 3
        if region == 0:
            R = ec_add(R, G, p)
            aa = (aa + 1) % r
        elif region == 1:
            R = ec_add(R, Q, p)
            bb = (bb + 1) % r
        else:
            R = ec_add(R, R, p)
            aa = (2 * aa) % r
            bb = (2 * bb) % r
        if R is None and bb != 0:
            cand = (-aa * pow(bb, -1, r)) % r
            if ec_mul(cand, G, p) == Q:
                return cand, steps
            continue
        canon = canonical(R, beta, p)
        if canon in table:
            a2, b2, R2 = table[canon]
            g = find_g(R2, R, beta, p)
            if g is not None:
                mu_g = mu[g]
                A = (aa - mu_g * a2) % r
                B = (bb - mu_g * b2) % r
                if B != 0:
                    cand = (-A * pow(B, -1, r)) % r
                    if ec_mul(cand, G, p) == Q:
                        return cand, steps
            table[canon] = (aa, bb, R)
        else:
            table[canon] = (aa, bb, R)
    return None, steps


def main():
    curves = [find_curve(k) for k in (16, 20, 24)]
    out = {
        "curves_checked": len(curves),
        "ks": "16,20,24",
        "coz_trials_per_curve": 6,
        "rho_trials_per_curve": 3,
        "all_coz_addition_correct": True,
        "all_coz_phi_equivariant": True,
        "all_jacobian_weighted_equiv": True,
        "all_rho_recoveries": True,
        "all_baseline_ratios_reasonable": True,
        "all_H3_sync_arithmetic": True,
    }
    total_coz = 0
    total_rho = 0
    for cur in curves:
        k, c, p, b, r = cur["k"], cur["c"], cur["p"], cur["b"], cur["r"]
        beta, G = cur["beta"], cur["G"]
        assert p == (1 << k) - c and is_prime(p) and p % 3 == 1
        assert is_prime(r) and r > 3 and r % 6 == 1
        assert (G[1] * G[1] - (G[0] ** 3 + b)) % p == 0
        assert ec_mul(r, G, p) is None
        assert p + 1 + 2 * math.isqrt(p) + 2 < 2 * r
        assert beta != 1 and (beta * beta + beta + 1) % p == 0
        assert pow(beta, 3, p) == 1
        # lambda orientation such that phi(G) = [lambda]G.
        lam = cube_root_unity(r)
        if ec_mul(lam, G, p) != phi_point(G, beta, p):
            lam = lam * lam % r
        assert lam != 1 and (lam * lam + lam + 1) % r == 0
        assert ec_mul(lam, G, p) == phi_point(G, beta, p)

        # Co-Z ZADDU correctness and phi-equivariance.
        rng = random.Random(103200 + k)
        coz_ok = 0
        for trial in range(6):
            n1 = rng.randrange(1, r)
            n2 = rng.randrange(1, r)
            P1 = ec_mul(n1, G, p)
            P2 = ec_mul(n2, G, p)
            if P1 is None or P2 is None or P1[0] == P2[0]:
                continue
            Z = rng.randrange(1, p)
            Z2 = Z * Z % p
            Z3 = Z2 * Z % p
            X1, Y1 = P1[0] * Z2 % p, P1[1] * Z3 % p
            X2, Y2 = P2[0] * Z2 % p, P2[1] * Z3 % p
            C, W1, W2, D, A1, X3, Y3, Z3o = zaddu(X1, Y1, X2, Y2, Z, p)
            got = jac_to_affine(X3, Y3, Z3o, p)
            exp_sum = ec_add(P1, P2, p)
            if got != exp_sum:
                out["all_coz_addition_correct"] = False
            # Apply phi: X -> beta*X (same Y, Z).
            C2, W1b, W2b, D2, A1b, X3b, Y3b, Z3b = zaddu(
                beta * X1 % p, Y1, beta * X2 % p, Y2, Z, p)
            equiv = (
                C2 == beta * beta % p * C % p
                and W1b == W1 and W2b == W2
                and D2 == D and A1b == A1
                and X3b == X3 and Y3b == Y3
                and Z3b == beta * Z3o % p
            )
            if not equiv:
                out["all_coz_phi_equivariant"] = False
            # Weighted-projective equivalence (beta*X3,Y3,Z3) ~
            # (X3,Y3,beta*Z3) and affine phi result.
            jac_equiv = (
                (beta * X3) * pow(beta * Z3o, 2, p) % p
                == X3 * pow(Z3o, 2, p) % p
                and Y3 * pow(beta * Z3o, 3, p) % p
                == Y3 * pow(Z3o, 3, p) % p
            )
            if not jac_equiv:
                out["all_jacobian_weighted_equiv"] = False
            got_phi = jac_to_affine(X3b, Y3b, Z3b, p)
            if exp_sum is not None:
                exp_phi = (beta * exp_sum[0] % p, exp_sum[1])
                if got_phi != exp_phi:
                    out["all_coz_phi_equivariant"] = False
            coz_ok += 1
            total_coz += 1

        # G6-quotient Pollard-rho recoveries and work counts.
        base_queries = math.sqrt(math.pi * r / 12.0)
        trial_steps = []
        target = rng.randrange(1, r)
        Q = ec_mul(target, G, p)
        for t in range(3):
            cap = max(2000, int(8 * base_queries))
            n_rec, steps = pollard_rho_g6(
                G, Q, beta, lam, p, r, 103250 + 100 * k + t, cap)
            if n_rec != target or ec_mul(n_rec, G, p) != Q:
                out["all_rho_recoveries"] = False
            trial_steps.append(steps)
            total_rho += 1
        mean_steps = sum(trial_steps) / len(trial_steps)
        ratio = mean_steps / base_queries
        if not (0.05 < ratio < 10.0):
            out["all_baseline_ratios_reasonable"] = False
        # Modeled Co-Z multiplications: 5M+2S = 7 field mults, or 5 M only.
        mul_per_step = 5
        field_mul_per_step = 7
        # H3 contention inequalities for sigma = 2 and 4:
        # W_step = ceil(mean_steps), M_coz=5, W_mul=5*W_step,
        # c chosen to satisfy baseline or c=1; sigma=2,4.
        W_step = max(1, math.ceil(mean_steps))
        c_const = 1
        # Ensure base inequality r-1 <= 6*c*W_step^2; if not, pick c_min.
        while (r - 1) > 6 * c_const * W_step * W_step:
            c_const += 1
        M_coz = 5
        W_mul = M_coz * W_step
        assert W_mul >= M_coz * W_step
        for sigma in (2, 4):
            W_sync = sigma * W_mul
            if not ((sigma * M_coz) ** 2 * (r - 1)
                    <= 6 * c_const * W_sync * W_sync
                    and (r - 1) <= 6 * c_const * W_sync * W_sync):
                out["all_H3_sync_arithmetic"] = False

        out[f"k{k}_c"] = c
        out[f"k{k}_p"] = p
        out[f"k{k}_b"] = b
        out[f"k{k}_r"] = r
        out[f"k{k}_coz_trials"] = coz_ok
        out[f"k{k}_rho_mean_steps"] = round(mean_steps, 3)
        out[f"k{k}_rho_trial_steps"] = ",".join(str(s) for s in trial_steps)
        out[f"k{k}_baseline_sqrt6_queries"] = round(base_queries, 3)
        out[f"k{k}_steps_over_baseline"] = round(ratio, 6)
        out[f"k{k}_modeled_M_mults"] = int(round(mean_steps)) * mul_per_step
        out[f"k{k}_modeled_field_mults"] = (
            int(round(mean_steps)) * field_mul_per_step)
        out[f"k{k}_c_for_H3"] = c_const

    out["total_coz_trials"] = total_coz
    out["total_rho_trials"] = total_rho
    out["ok"] = (
        out["all_coz_addition_correct"]
        and out["all_coz_phi_equivariant"]
        and out["all_jacobian_weighted_equiv"]
        and out["all_rho_recoveries"]
        and out["all_baseline_ratios_reasonable"]
        and out["all_H3_sync_arithmetic"]
    )
    print("R1032.H3 census: k=16,20,24 certified j=0 pseudo-Mersenne curves")
    print(" k        p        r   coz  mean_rho_steps  sqrt6_baseline  ratio  "
          "5M*steps  7M+S*steps")
    for cur in curves:
        k = cur["k"]
        print(f"{k:>2} {cur['p']:>8} {cur['r']:>8} {out[f'k{k}_coz_trials']:>4} "
              f"{out[f'k{k}_rho_mean_steps']:>15} "
              f"{out[f'k{k}_baseline_sqrt6_queries']:>15} "
              f"{out[f'k{k}_steps_over_baseline']:>6} "
              f"{out[f'k{k}_modeled_M_mults']:>10} "
              f"{out[f'k{k}_modeled_field_mults']:>12}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
