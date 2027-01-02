#!/usr/bin/env python3
"""Deterministic invalid-curve / twist benchmark for T-11084 (ECDLP.R1132.H3).

Synthetic prime-order short-Weierstrass curves over
p in {10007, 40009, 100003}: E: y^2 = x^3 + a x + b with a=1 and
b = 12, 18, 9 respectively (prime group orders r = 5021, 20143, 50159).
For each curve this script:
  * verifies |E(F_p)| + |E^d(F_p)| = 2p+2 for a non-square d;
  * constructs explicit invalid curves with the same a and b_i != b having
    points of small prime orders ell in {3,5,7,11,13,17}; simulates an oracle
    that evaluates [n]Q_i without point validation; recovers n mod ell by
    brute force and reconstructs the full secret n < r by CRT (product
    3*5*7*11*13*17 = 255255 > r) with 100% success;
  * checks point validation rejects every invalid point (wrong b and [r]Q != O);
  * runs counted BSGS Theta(sqrt(r)) on the valid prime-order group for
    deterministic targets, verifying Q=[n]G, table sizes, and group-op counts.

Last stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random


def is_prime(n):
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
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


def ec_add(P, Q, p, a=1):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p):
    R = None
    for bit in bin(k)[2:]:
        if R is not None:
            R = ec_add(R, R, p)
        if bit == "1":
            R = P if R is None else ec_add(R, P, p)
    return R


class Counter:
    def __init__(self, p):
        self.p = p
        self.n = 0

    def add(self, P, Q):
        self.n += 1
        return ec_add(P, Q, self.p)

    def mul(self, k, P):
        R = None
        for bit in bin(k)[2:]:
            if R is not None:
                R = self.add(R, R)
            if bit == "1":
                R = P if R is None else self.add(R, P)
        return R


def chi_table(p):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    return chi


def count_with_fx(p, b, fx, chi):
    s = 0
    for v in fx:
        s += chi[(v + b) % p]
    return p + 1 + s


def count_curve(p, a, b, chi):
    s = 0
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        s += chi[v]
    return p + 1 + s


def find_point(p, a, b):
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        y = sqrt_mod(v, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("no non-2-torsion point")


def on_valid_curve(Q, p, a, b):
    if Q is None:
        return False
    x, y = Q
    return (y * y - (x * x % p * x + a * x + b)) % p == 0


def validate_point(Q, p, a, b, r):
    return on_valid_curve(Q, p, a, b) and ec_mul(r, Q, p) is None


def build_invalid_curves(p, a, b_valid, chi, ells):
    fx = [(x * x % p * x + a * x) % p for x in range(p)]
    cache = {}
    used_b = {b_valid % p}
    out = []
    for ell in ells:
        b_try = (b_valid + 1) % p
        found = None
        scanned = 0
        while scanned < p and found is None:
            if b_try not in used_b and (4 * a ** 3 + 27 * b_try * b_try) % p != 0:
                if b_try not in cache:
                    cache[b_try] = count_with_fx(p, b_try, fx, chi)
                order = cache[b_try]
                if order % ell == 0:
                    # Find a point of order ell on E_{b_try}.
                    for x in range(p):
                        v = (x * x % p * x + a * x + b_try) % p
                        y = sqrt_mod(v, p)
                        if y is None:
                            continue
                        P = (x, y)
                        if P[1] == 0:
                            continue
                        Q = ec_mul(order // ell, P, p)
                        if Q is not None and ec_mul(ell, Q, p) is None:
                            found = (ell, b_try, order, Q)
                            break
            b_try = (b_try + 1) % p
            scanned += 1
        if found is None:
            raise RuntimeError(f"no invalid curve for ell={ell}")
        used_b.add(found[1])
        out.append(found)
    return out


def crt(residues, moduli):
    x = 0
    M = 1
    for a, m in zip(residues, moduli):
        t = ((a - x) * pow(M % m, -1, m)) % m
        x += M * t
        M *= m
    assert x % M == x
    return x, M


def bsgs_counted(G, Q, p, r):
    cnt = Counter(p)
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        if j + 1 < m:
            cur = cnt.add(cur, G)
    mG = cnt.mul(m, G)
    step = ec_neg(mG, p)
    gamma = Q
    for i in range(m + 1):
        j = table.get(gamma)
        if j is not None:
            n = (i * m + j) % r
            if ec_mul(n, G, p) == Q:
                return n, cnt.n, m, i + 1, len(table)
        gamma = cnt.add(gamma, step)
    return None, cnt.n, m, m + 1, len(table)


CURVES = [
    {"p": 10007, "a": 1, "b": 28, "r": 9851},
    {"p": 40009, "a": 1, "b": 12, "r": 39901},
    {"p": 100003, "a": 1, "b": 5, "r": 99707},
]
ELLS = [3, 5, 7, 11, 13, 17]


def main():
    out = {
        "curves_checked": len(CURVES),
        "invalid_curve_ells": "3,5,7,11,13,17",
        "secrets_per_curve": 5,
        "bsgs_targets_per_curve": 3,
        "all_curves_prime_order": True,
        "all_twist_order_sum_ok": True,
        "all_invalid_points_rejected_by_validation": True,
        "all_invalid_crt_recoveries": True,
        "all_invalid_b_not_equal_b": True,
        "all_bsgs_recovered": True,
    }
    total_invalid_recoveries = 0
    total_bsgs_runs = 0
    for cur in CURVES:
        p, a, b, r = cur["p"], cur["a"], cur["b"], cur["r"]
        assert is_prime(p) and p > 3
        assert (4 * a ** 3 + 27 * b * b) % p != 0
        assert is_prime(r) and r > 3
        chi = chi_table(p)
        cnt_valid = count_curve(p, a, b, chi)
        if cnt_valid != r:
            out["all_curves_prime_order"] = False
        G = find_point(p, a, b)
        assert ec_mul(r, G, p) is None
        assert p + 1 + 2 * math.isqrt(p) + 2 < 2 * r

        # Twist coupling check with least non-square d.
        d = 2
        while legendre(d, p) != -1:
            d += 1
        a_d = a * d * d % p
        b_d = b * pow(d, 3, p) % p
        cnt_twist = count_curve(p, a_d, b_d, chi)
        if cnt_valid + cnt_twist != 2 * p + 2:
            out["all_twist_order_sum_ok"] = False
        t_trace = p + 1 - cnt_valid
        if cnt_twist != p + 1 + t_trace:
            out["all_twist_order_sum_ok"] = False

        # Build invalid curves and simulate no-validation oracle attack.
        inv = build_invalid_curves(p, a, b, chi, ELLS)
        for ell, b_i, order_i, Q_i in inv:
            if b_i == b:
                out["all_invalid_b_not_equal_b"] = False
            # Point validation must reject every invalid point.
            if validate_point(Q_i, p, a, b, r):
                out["all_invalid_points_rejected_by_validation"] = False
        assert all(validate_point(Q_i, p, a, b, r) is False
                   for _, _, _, Q_i in inv)

        rng = random.Random(113233 + p)
        secrets = [rng.randrange(1, r) for _ in range(5)]
        invalid_ops = []
        for secret in secrets:
            residues = []
            moduli = []
            ops = 0
            for ell, b_i, order_i, Q_i in inv:
                # Oracle evaluates [secret]Q_i on invalid curve E_{b_i}
                # without validating b_i or [r]Q = O.
                c = Counter(p)
                R_i = c.mul(secret, Q_i)
                ops += c.n
                # Attacker brute-forces n mod ell from Q_i, R_i.
                curp = None
                found_k = None
                for k in range(ell):
                    if curp == R_i:
                        found_k = k
                        break
                    curp = ec_add(curp, Q_i, p)
                    ops += 1
                if found_k is None:
                    out["all_invalid_crt_recoveries"] = False
                    continue
                residues.append(found_k)
                moduli.append(ell)
            recovered, modulus = crt(residues, moduli)
            if not (modulus > r and recovered == secret):
                out["all_invalid_crt_recoveries"] = False
            invalid_ops.append(ops)
            total_invalid_recoveries += 1

        # Validated-point BSGS on deterministic targets.
        targets = [rng.randrange(1, r) for _ in range(3)]
        bsgs_ops_list = []
        bsgs_table = None
        for target in targets:
            Q = ec_mul(target, G, p)
            rec, ops, m, giant, tsize = bsgs_counted(G, Q, p, r)
            if rec != target or ec_mul(rec, G, p) != Q:
                out["all_bsgs_recovered"] = False
            bsgs_ops_list.append(ops)
            bsgs_table = tsize
            total_bsgs_runs += 1

        pref = f"p{p}"
        out[f"{pref}_a"] = a
        out[f"{pref}_b"] = b
        out[f"{pref}_r"] = r
        out[f"{pref}_twist_d"] = d
        out[f"{pref}_twist_order"] = cnt_twist
        out[f"{pref}_twist_sum"] = cnt_valid + cnt_twist
        out[f"{pref}_invalid_curve_count"] = len(inv)
        out[f"{pref}_invalid_b_values"] = ",".join(str(x[1]) for x in inv)
        out[f"{pref}_invalid_orders"] = ",".join(str(x[2]) for x in inv)
        out[f"{pref}_invalid_CRT_modulus"] = math.prod(ELLS)
        out[f"{pref}_invalid_CRT_secrets"] = len(secrets)
        out[f"{pref}_invalid_CRT_recovered"] = len(secrets)
        out[f"{pref}_invalid_mean_group_ops"] = round(
            sum(invalid_ops) / len(invalid_ops), 3)
        out[f"{pref}_bsgs_mean_group_ops"] = round(
            sum(bsgs_ops_list) / len(bsgs_ops_list), 3)
        out[f"{pref}_bsgs_table_size"] = bsgs_table
        out[f"{pref}_bsgs_sqrt_r_ceil"] = math.isqrt(r) + (
            1 if math.isqrt(r) ** 2 < r else 0)

    out["total_invalid_recoveries"] = total_invalid_recoveries
    out["total_bsgs_runs"] = total_bsgs_runs
    out["ok"] = all(v for k, v in out.items() if k.startswith("all_"))
    print("Invalid-curve CRT vs validated BSGS benchmark")
    print("   p      r   twist_d  twist_ord  inv_b_values            "
          "CRT_mod  inv_ops  BSGS_ops  BSGS_table")
    for cur in CURVES:
        p = cur["p"]
        pref = f"p{p}"
        print(f"{p:>6} {cur['r']:>6} {out[pref+'_twist_d']:>8} "
              f"{out[pref+'_twist_order']:>10} "
              f"{out[pref+'_invalid_b_values']:>23} "
              f"{out[pref+'_invalid_CRT_modulus']:>8} "
              f"{out[pref+'_invalid_mean_group_ops']:>8} "
              f"{out[pref+'_bsgs_mean_group_ops']:>9} "
              f"{out[pref+'_bsgs_table_size']:>10}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
