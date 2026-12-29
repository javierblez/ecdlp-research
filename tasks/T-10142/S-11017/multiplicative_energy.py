#!/usr/bin/env python3
"""
Self-contained pure-stdlib verification for T-10142.

For each explicit prime-order curve E: y^2 = x^3 + ax + b over F_p we compute

  X* = {x in F_p^* : x != 0 and x^3 + ax + b is a square or zero},
  E^×(X*) = # {(x1,x2,x3,x4) in (X*)^4 : x1 x2 == x3 x4 mod p}
          = sum_u r(u)^2,  r(u) = # {(x1,x2) in (X*)^2 : x1 x2 == u},

and compare with the random-subset leading term |X*|^4/(p-1).

The script also verifies, for every nontrivial multiplicative character chi of
F_p^*, that |S_chi| = |sum_{x in X*} chi(x)| is O(sqrt(p)) (reported as
max_chi |S_chi| / sqrt(p)), and cross-checks the exact pair-counting energy
against the character-sum identity
  E^×(X*) = (1/(p-1)) sum_chi |S_chi|^4.
Only the Python standard library is used.  Runtime is well under 120 s.
"""
import cmath
import json
import math
import sys
import time
from collections import defaultdict
from fractions import Fraction

CURVES = [
    # p, a, b, certified prime order r (verified below), j-invariant type
    (211, 0, 2, 199),
    (307, 1, 6, 331),
    (499, 0, 11, 457),
    (701, 1, 12, 733),
    (1009, 0, 11, 967),
    (1549, 1, 3, 1579),
    (2003, 1, 20, 2083),
    (2503, 0, 3, 2551),
    (2857, 1, 1, 2767),
    (2953, 0, 13, 2917),
]


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 2 == 0:
        return False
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


def primitive_root(p):
    if p == 2:
        return 1
    fac = []
    n = p - 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            fac.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        fac.append(n)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g
    raise RuntimeError("no primitive root")


def discrete_logs(p, g):
    lg = [0] * p
    x = 1
    for k in range(p - 1):
        lg[x] = k
        x = x * g % p
    return lg


def curve_data(p, a, b, r_cert):
    """Return (X, N, discriminant_ok)."""
    X = []
    N = 1  # point at infinity
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        if f == 0:
            N += 1
            if x != 0:
                X.append(x)
        elif legendre(f, p) == 1:
            N += 2
            if x != 0:
                X.append(x)
    disc_ok = (4 * a ** 3 + 27 * b * b) % p != 0
    return X, N, disc_ok


def energy_and_char_sums(p, a, b, X):
    """Exact pair-counting energy and all multiplicative character sums."""
    # r(u) = #{(x1,x2) in X^2 : x1*x2 == u mod p}
    r = defaultdict(int)
    for x1 in X:
        for x2 in X:
            r[(x1 * x2) % p] += 1
    E_pair = sum(v * v for v in r.values())

    n = len(X)
    g = primitive_root(p)
    lg = discrete_logs(p, g)
    S = [0j] * (p - 1)
    two_pi_over_m = 2.0 * math.pi / (p - 1)
    for x in X:
        u = cmath.exp(1j * two_pi_over_m * lg[x])
        c = 1.0 + 0.0j
        for k in range(p - 1):
            S[k] += c
            c *= u

    # Character-sum identity (all characters k = 0, ..., p-2).
    E_char = sum(abs(S[k]) ** 4 for k in range(p - 1)) / (p - 1)
    max_ratio = max(abs(S[k]) / math.sqrt(p) for k in range(1, p - 1))
    return E_pair, E_char, max_ratio


def main():
    t0 = time.perf_counter()
    results = []
    all_ok = True
    max_ratio_overall = 0.0
    max_residual_overall = 0.0

    for idx, (p, a, b, r_cert) in enumerate(CURVES, start=1):
        X, N, disc_ok = curve_data(p, a, b, r_cert)
        r = N
        r_prime = is_prime(r)
        order_ok = (r == r_cert and r_prime and disc_ok and r != p)
        n = len(X)
        E_pair, E_char, max_ratio = energy_and_char_sums(p, a, b, X)
        leading_frac = Fraction(n ** 4, p - 1)
        leading = float(leading_frac)
        residual_frac = abs(Fraction(E_pair) - leading_frac)
        residual = float(residual_frac) / (p * p)
        ratio = E_pair / leading
        id_diff = abs(E_pair - E_char)
        id_rel = id_diff / max(1.0, abs(E_pair))

        # j = 0 invariance under x -> beta x, beta^3 = 1, beta != 1.
        j0_invariant = None
        beta = None
        if a == 0:
            j0_invariant = True
            if p % 3 == 1:
                g = primitive_root(p)
                beta = pow(g, (p - 1) // 3, p)
                j0_invariant = (beta * beta + beta + 1) % p == 0 and beta != 1
                Xset = set(X)
                j0_invariant = j0_invariant and all(((beta * x) % p) in Xset for x in X)
            else:
                j0_invariant = False  # no nontrivial cube root in F_p

        ok = order_ok and r_prime and disc_ok and id_diff < 1e-6 * max(1.0, E_pair)
        all_ok = all_ok and ok
        max_ratio_overall = max(max_ratio_overall, max_ratio)
        max_residual_overall = max(max_residual_overall, residual)

        results.append({
            "id": f"E{idx}",
            "p": p,
            "a": a,
            "b": b,
            "j": 0 if a == 0 else 1,
            "r": r,
            "r_certified": r_cert,
            "r_prime": r_prime,
            "order_ok": order_ok,
            "n_X": n,
            "E_times": E_pair,
            "leading": leading,
            "leading_fraction": f"{n**4}/({p-1})",
            "ratio": ratio,
            "residual_over_p2": residual,
            "max_abs_char_over_sqrt_p": max_ratio,
            "character_identity_E": E_char,
            "character_identity_abs_diff": id_diff,
            "character_identity_rel_diff": id_rel,
            "j0_invariance_ok": j0_invariant,
            "beta_cube_root": beta,
        })
        print(f"E{idx}: p={p} a={a} b={b} r={r} |X*|={n} "
              f"E={E_pair} leading={leading:.6g} ratio={ratio:.9f} "
              f"residual/p^2={residual:.6g} max|S|/sqrt(p)={max_ratio:.4f}")

    elapsed = time.perf_counter() - t0
    out = {
        "ok": bool(all_ok),
        "num_curves": len(results),
        "num_j0": sum(1 for x in results if x["j"] == 0),
        "num_jne0": sum(1 for x in results if x["j"] != 0),
        "all_prime_order": all(x["r_prime"] for x in results),
        "all_orders_match": all(x["order_ok"] for x in results),
        "max_char_ratio_overall": max_ratio_overall,
        "max_residual_over_p2_overall": max_residual_overall,
        "runtime_seconds": elapsed,
        "curves": results,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
