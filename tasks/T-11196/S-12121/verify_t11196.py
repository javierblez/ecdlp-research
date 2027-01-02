#!/usr/bin/env python3
"""T-11196: R1142 H3 full-range degree-d Coppersmith-tiling benchmark.

Pure-stdlib deterministic script. For explicit curves:
  E1/F_10007 : y^2 = x^3 + x + 1
  E2/F_40009 : y^2 = x^3 + 2x + 3
  E3/F_100003: y^2 = x^3 + 3x + 5
computes exact Legendre point counts #E(F_p), factors them, selects the
largest prime-order subgroup order r, finds a verified generator P with
[r]P=O, and solves a deterministic ECDLP target Q=[n]P by counted BSGS.

For d in {2,3,4}: X=floor(r^(1/d)), K=ceil(r/X), omega=d, C_lat=d^2,
W_cop=K*C_lat; verifies r<=K*X, X^2<=r, d^4*r<=W_cop^2, 16*r<=W_cop^2,
r<=W_cop^2, and 4*d^2*r<=X*W_cop^3.  Note: exact point counting shows
E1 has #E=10065, not the task-text r1=9941; the script records this
discrepancy and uses the certified largest prime-order subgroup r=61.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
from fractions import Fraction

CURVES = [
    ("E1", 10007, 1, 1, 9941),
    ("E2", 40009, 2, 3, None),
    ("E3", 100003, 3, 5, None),
]
DS = (2, 3, 4)


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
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


def factorize(n):
    fac = {}
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            fac[d] = e
        d += 1 if d == 2 else 2
    if m > 1:
        fac[m] = fac.get(m, 0) + 1
    return fac


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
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
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def ec_add_counted(P, Q, p, a):
    if P is None:
        return Q, 0
    if Q is None:
        return P, 0
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0 or y1 == 0:
            return None, 1
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3), 1


def ec_mul_counted(k, P, p, a):
    R = None
    A = P
    ops = 0
    while k > 0:
        if k & 1:
            R, c = ec_add_counted(R, A, p, a)
            ops += c
        k >>= 1
        if k:
            A, c = ec_add_counted(A, A, p, a)
            ops += c
    return R, ops


def ec_mul(k, P, p, a):
    return ec_mul_counted(k, P, p, a)[0]


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    return p + 1 + sum(chi[(x * x % p * x + a * x + b) % p]
                       for x in range(p))


def find_subgroup_generator(p, a, b, r, h):
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        for yy in (y, (-y) % p):
            Q = (x, yy)
            P, _ = ec_mul_counted(h, Q, p, a)
            if P is not None and ec_mul(r, P, p, a) is None:
                return P
    return None


def bsgs_counted(P, Q, p, a, r):
    m = math.isqrt(r) + 1
    ops = 0
    baby = {}
    cur = None
    for j in range(m):
        baby.setdefault(cur, j)
        cur, c = ec_add_counted(cur, P, p, a)
        ops += c
    neg_mP, c = ec_mul_counted(r - m, P, p, a)
    ops += c
    cur = Q
    for i in range(m + 1):
        if cur in baby:
            return (i * m + baby[cur]) % r, ops
        cur, c = ec_add_counted(cur, neg_mP, p, a)
        ops += c
    return None, ops


def iroot_floor(n, d):
    if n <= 1:
        return n
    x = int(n ** (1.0 / d))
    while (x + 1) ** d <= n:
        x += 1
    while x ** d > n:
        x -= 1
    return x


def main():
    out = {
        "task": "T-11196",
        "curves_checked": len(CURVES),
        "d_values": ",".join(str(d) for d in DS),
        "all_curves_certified": True,
        "all_generators_verified": True,
        "all_bsgs_verified": True,
        "all_h3_inequalities_hold": True,
        "all_h2_cubic_inequalities_hold": True,
        "e1_claimed_r9941_matches_exact_order": False,
        "e1_exact_point_count": 0,
        "total_targets_verified": 0,
    }
    for ci, (name, p, a, b, claimed_r) in enumerate(CURVES, 1):
        exact_order = point_count(p, a, b)
        fac = factorize(exact_order)
        r = max(fac)
        h = exact_order // r
        cert = (
            is_prime(p) and is_prime(r) and p > 3
            and (4 * a ** 3 + 27 * b * b) % p != 0
            and exact_order % r == 0
        )
        P = find_subgroup_generator(p, a, b, r, h)
        gen_ok = (
            P is not None
            and (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
            and ec_mul(r, P, p, a) is None
        )
        if not cert:
            out["all_curves_certified"] = False
        if not gen_ok:
            out["all_generators_verified"] = False
        # Deterministic ECDLP target and exact BSGS check.
        n_target = 1 + (ci * 12345 + 7) % (r - 1) if r > 1 else 0
        Q = ec_mul(n_target, P, p, a) if P is not None else None
        n_recovered, bsgs_ops = bsgs_counted(P, Q, p, a, r)
        bsgs_ok = (
            P is not None and n_recovered == n_target
            and ec_mul(n_recovered, P, p, a) == Q)
        if bsgs_ok:
            out["total_targets_verified"] += 1
        else:
            out["all_bsgs_verified"] = False
        pref = name.lower()
        out[f"{pref}_p"] = p
        out[f"{pref}_a"] = a
        out[f"{pref}_b"] = b
        out[f"{pref}_exact_point_count"] = exact_order
        out[f"{pref}_factorization"] = "*".join(
            f"{q}^{e}" if e > 1 else str(q) for q, e in sorted(fac.items()))
        out[f"{pref}_r_largest_prime_subgroup"] = r
        out[f"{pref}_cofactor"] = h
        out[f"{pref}_claimed_r"] = claimed_r if claimed_r is not None else -1
        out[f"{pref}_Px"] = P[0] if P is not None else -1
        out[f"{pref}_Py"] = P[1] if P is not None else -1
        out[f"{pref}_certified"] = cert
        out[f"{pref}_generator_verified"] = gen_ok
        out[f"{pref}_n_target"] = n_target
        out[f"{pref}_n_recovered"] = n_recovered if n_recovered is not None else -1
        out[f"{pref}_bsgs_verified"] = bsgs_ok
        out[f"{pref}_bsgs_group_ops"] = bsgs_ops
        if name == "E1":
            out["e1_claimed_r9941_matches_exact_order"] = (r == claimed_r)
            out["e1_exact_point_count"] = exact_order
        for d in DS:
            X = iroot_floor(r, d)
            K = (r + X - 1) // X
            omega = d
            C_lat = d * d
            W_cop = K * C_lat
            dp = f"{pref}_d{d}"
            h3_ok = (
                d >= 2 and d <= omega and omega ** 2 <= C_lat
                and X ** 2 <= r and r <= K * X and K * C_lat <= W_cop
                and d ** 4 * r <= W_cop ** 2
                and 16 * r <= W_cop ** 2
                and r <= W_cop ** 2)
            h2_ok = 4 * d ** 2 * r <= X * W_cop ** 3
            if not h3_ok:
                out["all_h3_inequalities_hold"] = False
            if not h2_ok:
                out["all_h2_cubic_inequalities_hold"] = False
            out[f"{dp}_X"] = X
            out[f"{dp}_K"] = K
            out[f"{dp}_omega"] = omega
            out[f"{dp}_C_lat"] = C_lat
            out[f"{dp}_W_cop"] = W_cop
            out[f"{dp}_KX_ge_r"] = K * X >= r
            out[f"{dp}_d4r_le_Wcop_sq"] = d ** 4 * r <= W_cop ** 2
            out[f"{dp}_16r_le_Wcop_sq"] = 16 * r <= W_cop ** 2
            out[f"{dp}_r_le_Wcop_sq"] = r <= W_cop ** 2
            out[f"{dp}_h2_cubic_ok"] = h2_ok
            out[f"{dp}_W_cop_over_bsgs_ops"] = round(
                W_cop / bsgs_ops, 6)
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["all_generators_verified"]
        and out["all_bsgs_verified"]
        and out["all_h3_inequalities_hold"]
        and out["all_h2_cubic_inequalities_hold"]
        and out["total_targets_verified"] == len(CURVES))
    out["verdict"] = "supports" if out["ok"] else "refutes"
    print("T-11196 R1142.H3 Coppersmith-tiling benchmark")
    print("curve p      #E      r     P              BSGS  d  X   K   W_cop  d4r<=W^2 h2cubic")
    for name, p, a, b, _c in CURVES:
        pref = name.lower()
        for d in DS:
            dp = f"{pref}_d{d}"
            print(f"{name:>4} {p:>7} {out[pref+'_exact_point_count']:>7} "
                  f"{out[pref+'_r_largest_prime_subgroup']:>6} "
                  f"({out[pref+'_Px']},{out[pref+'_Py']}) "
                  f"{out[pref+'_bsgs_group_ops']:>5} {d:>2} "
                  f"{out[dp+'_X']:>4} {out[dp+'_K']:>4} "
                  f"{out[dp+'_W_cop']:>6} "
                  f"{str(out[dp+'_d4r_le_Wcop_sq']):>10} "
                  f"{str(out[dp+'_h2_cubic_ok']):>8}")
    print(f"ok={out['ok']} e1_claimed_9941_matches="
          f"{out['e1_claimed_r9941_matches_exact_order']} "
          f"e1_exact_order={out['e1_exact_point_count']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
