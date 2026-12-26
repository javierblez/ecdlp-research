#!/usr/bin/env python3
"""
verify_t9570.py - Empirical test of Deuring Hasse-invariant congruence
H(E) = a_p (mod p) and Cartier-operator point-level constancy on prime-order E/F_p.

Task T-9570 (hypothesis, direction D-08). Pure Python standard library,
deterministic, < 60 s.

Protocol:
  1. Search primes p in [1009, 2003] for certified prime-order curves:
     - >= 8 ordinary prime-order curves: 4 general (j notin {0,1728})
       and 4 j = 0 with p == 1 (mod 3).
     - >= 2 supersingular controls: y^2 = x^3 + b (a == 0), p == 2 (mod 3)
       (a_p = 0, H(E) = 0).
  2. Compute H(E) = [x^(p-1)] (x^3 + a x + b)^((p-1)/2) mod p in O(p)
     modular ops via the multinomial (Deuring) summation, verify
     H(E) == a_p = p + 1 - #E(F_p) (mod p) with 0 violations.
  3. On each ordinary prime-order curve, confirm
     f(x(kP))^((p-1)/2) == 1 mod p for all k in [1, r-1].
  4. Report Pearson rho and z-score = rho*sqrt(r-1) between truncated
     Cartier partial sums C_d(x(kP)) and k for d in {8,16,32}.

Prints a compact JSON object on the final stdout line prefixed with
ECDLP_RESULT_JSON:.
"""

import json
import math
import sys
import time

P_LO, P_HI = 1009, 2003
DS = (8, 16, 32)
GENERAL_QUOTA = 4
J0_QUOTA = 4
SUP_QUOTA = 2
BOUND = 12          # search (a,b) in [-BOUND, BOUND]
MAX_PRIME_SCAN = 200


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    i = 5
    w = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += w
        w = 6 - w
    return True


def primes_in(lo, hi):
    return [n for n in range(lo, hi + 1) if is_prime(n)]


def build_chi_table(p):
    """chi[v] = legendre(v, p) for v in 0..p-1."""
    chi = [0] * p
    exp = (p - 1) // 2
    for v in range(1, p):
        r = pow(v, exp, p)
        chi[v] = -1 if r == p - 1 else 1
    return chi


def count_points_fast(a, b, p, chi):
    s = 0
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        s += chi[f]
    return p + 1 + s


def j_invariant(a, b, p):
    num = (4 * pow(a, 3, p)) % p
    den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    if den == 0:
        return None
    return num * pow(den, p - 2, p) % p


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        bvar = c
        for _ in range(m - i - 1):
            bvar = (bvar * bvar) % p
        r = (r * bvar) % p
        c = (bvar * bvar) % p
        t = (t * c) % p
        m = i


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) % p) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    kk = k
    while kk:
        if kk & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        kk >>= 1
    return R


def find_generator(a, b, p, r, chi):
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        if chi[f] != 1:
            continue
        y = mod_sqrt(f, p)
        P = (x, y)
        if ec_mul(r, P, a, p) is None:
            return P
    return None


def hasse_invariant(a, b, p):
    """H(E) = [x^(p-1)] (x^3 + a x + b)^((p-1)/2) mod p.

    In (x^3)^i (a x)^j b^k with i+j+k=m, degree = 3i + j = 2m = p-1.
    Solving with i+j+k=m gives j = 2m - 3i, k = 2i - m,
    so i ranges over [ceil(m/2), floor(2m/3)].
    """
    m = (p - 1) // 2
    fact = [1] * (m + 1)
    for t in range(1, m + 1):
        fact[t] = fact[t - 1] * t % p
    H = 0
    imin = (m + 1) // 2  # ceil(m/2)
    imax = (2 * m) // 3  # floor(2m/3)
    for i in range(imin, imax + 1):
        j = 2 * m - 3 * i
        k = 2 * i - m
        if j < 0 or k < 0:
            continue
        mult = fact[m]
        mult = mult * pow(fact[i], p - 2, p) % p
        mult = mult * pow(fact[j], p - 2, p) % p
        mult = mult * pow(fact[k], p - 2, p) % p
        term = mult * pow(a, j, p) % p * pow(b, k, p) % p
        H = (H + term) % p
    return H


def cartier_coeffs(a, b, p, max_d):
    m = (p - 1) // 2
    poly = [0] * (max_d + 1)
    poly[0] = 1
    f = [b % p, a % p, 0, 1]
    for _ in range(m):
        new = [0] * (max_d + 1)
        for deg in range(max_d + 1):
            v = poly[deg]
            if v == 0:
                continue
            for fd in range(4):
                if f[fd] == 0:
                    continue
                nd = deg + fd
                if nd <= max_d:
                    new[nd] = (new[nd] + v * f[fd]) % p
        poly = new
    return poly


def pearson(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    if sxx == 0 or syy == 0:
        return 0.0
    return sxy / math.sqrt(sxx * syy)


def search_curves():
    quotas = {"general": GENERAL_QUOTA, "j0": J0_QUOTA, "sup": SUP_QUOTA}
    found = {"general": [], "j0": [], "sup": []}
    primes = primes_in(P_LO, P_HI)

    for p in primes:
        if all(len(found[c]) >= quotas[c] for c in quotas):
            break
        p_mod3 = p % 3
        chi = build_chi_table(p)

        # Supersingular controls: y^2 = x^3 + b (a == 0), p == 2 mod 3, a_p == 0
        if p_mod3 == 2:
            for b in range(1, BOUND + 1):
                if len(found["sup"]) >= SUP_QUOTA:
                    break
                if (27 * pow(b, 2, p)) % p == 0:
                    continue
                r = count_points_fast(0, b, p, chi)
                a_p = (p + 1 - r) % p
                if a_p == 0:
                    found["sup"].append(
                        {"p": p, "a": 0, "b": b, "r": r, "j": 0,
                         "a_p": a_p, "P": None}
                    )

        # Ordinary prime-order curves: a in [-BOUND,BOUND], b in [1,BOUND]
        for a in range(-BOUND, BOUND + 1):
            if all(len(found[c]) >= quotas[c] for c in quotas):
                break
            for b in range(1, BOUND + 1):
                if all(len(found[c]) >= quotas[c] for c in quotas):
                    break
                if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                    continue
                r = count_points_fast(a, b, p, chi)
                j = j_invariant(a, b, p)
                if j is None:
                    continue
                a_p = (p + 1 - r) % p

                if not (is_prime(r) and r >= 3):
                    continue

                P = find_generator(a, b, p, r, chi)
                if P is None:
                    continue

                if j == 0 and p_mod3 == 1 and len(found["j0"]) < J0_QUOTA:
                    found["j0"].append(
                        {"p": p, "a": a, "b": b, "r": r, "j": j, "P": P,
                         "a_p": a_p}
                    )
                    continue
                if j not in (0, 1728) and len(found["general"]) < GENERAL_QUOTA:
                    found["general"].append(
                        {"p": p, "a": a, "b": b, "r": r, "j": j, "P": P,
                         "a_p": a_p}
                    )
                    continue

    return found


def verify_curve(curve, kind):
    p = curve["p"]
    a = curve["a"]
    b = curve["b"]
    r = curve["r"]
    P = curve["P"]
    a_p = curve["a_p"]

    H = hasse_invariant(a, b, p)
    hass_ok = (H % p) == (a_p % p)
    if kind == "sup":
        hass_ok = hass_ok and H == 0

    gen_ok = P is not None and ec_mul(r, P, a, p) is None

    exp = (p - 1) // 2
    euler_ok = True
    bad_k = None
    xs = []
    if kind != "sup":
        for k in range(1, r):
            kP = ec_mul(k, P, a, p)
            xk = kP[0]
            xs.append(xk)
            val = pow((xk * xk * xk + a * xk + b) % p, exp, p)
            if val != 1:
                euler_ok = False
                bad_k = k
                break

    corr = {}
    if kind != "sup":
        max_d = max(DS)
        coeffs = cartier_coeffs(a, b, p, max_d)
        for d in DS:
            X = []
            Y = []
            for k in range(1, r):
                xk = xs[k - 1]
                s = 0
                xpwr = 1
                for m in range(d + 1):
                    s = (s + coeffs[m] * xpwr) % p
                    xpwr = (xpwr * xk) % p
                X.append(s)
                Y.append(k)
            rho = pearson(X, Y)
            z = rho * math.sqrt(r - 1)
            corr[d] = {
                "rho": rho,
                "z": z,
                "abs_rho_lt_bound": abs(rho) < 3 / math.sqrt(r),
            }

    return {
        "p": p, "a": a, "b": b, "r": r, "j": curve["j"], "kind": kind,
        "a_p": a_p, "H": H, "hasse_ok": hass_ok,
        "generator_ok": gen_ok, "euler_ok": euler_ok, "bad_k": bad_k,
        "corr": corr,
    }


def main():
    t0 = time.time()
    found = search_curves()
    ordinary = found["general"] + found["j0"]
    results = []
    all_hasse = True
    all_euler = True
    for kind, curves in (("general", found["general"]),
                         ("j0", found["j0"]), ("sup", found["sup"])):
        for c in curves:
            res = verify_curve(c, kind)
            results.append(res)
            if not res["hasse_ok"]:
                all_hasse = False
            if kind != "sup" and not res["euler_ok"]:
                all_euler = False

    n_ordinary = len(ordinary)
    n_sup = len(found["sup"])
    hass_violations = sum(1 for r in results if not r["hasse_ok"])
    euler_violations = sum(1 for r in results if r["kind"] != "sup" and not r["euler_ok"])
    max_abs_rho = 0.0
    max_abs_z = 0.0
    for r in results:
        if r["kind"] == "sup":
            continue
        for d in DS:
            max_abs_rho = max(max_abs_rho, abs(r["corr"][d]["rho"]))
            max_abs_z = max(max_abs_z, abs(r["corr"][d]["z"]))

    min_r = min((c["r"] for c in ordinary), default=1)
    summary = {
        "task": "T-9570",
        "n_ordinary": n_ordinary,
        "n_general": len(found["general"]),
        "n_j0": len(found["j0"]),
        "n_supersingular_controls": n_sup,
        "hasse_congruence_verified": all_hasse,
        "hasse_violations": hass_violations,
        "euler_point_constancy_verified": all_euler,
        "euler_violations": euler_violations,
        "max_abs_rho_cartier": max_abs_rho,
        "max_abs_z_cartier": max_abs_z,
        "correlation_bound": 3 / math.sqrt(min_r),
        "elapsed_s": round(time.time() - t0, 3),
        "curves": results,
    }
    ok = (
        n_ordinary >= 8
        and len(found["general"]) >= GENERAL_QUOTA
        and len(found["j0"]) >= J0_QUOTA
        and n_sup >= SUP_QUOTA
        and all_hasse
        and hass_violations == 0
        and all_euler
        and euler_violations == 0
    )
    summary["ok"] = bool(ok)
    print("ECDLP_RESULT_JSON: " + json.dumps(summary))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
