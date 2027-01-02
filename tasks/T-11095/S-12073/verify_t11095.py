#!/usr/bin/env python3
"""T-11095: Pseudorandomness and pullback decorrelation of odd
division-polynomial Legendre symbols on prime-order E(F_p).

Pure stdlib deterministic verifier on six certified prime-order curves:
  (1009,1,14,1013), (1511,2,7,1447), (2003,1,20,2083),
  (2503,3,2,2551), (3001,2,13,3037), (3511,1,29,3607).

For each curve certifies exact Legendre point count #E=r prime, r!=p,
nonsingular, canonical smallest-x/y generator P with [r]P=O; verifies
division-polynomial identity x([m]Q)=x(Q)-psi_{m-1}psi_{m+1}/psi_m^2 for
m=3,5 on sample multiples; verifies zero vanishing values of psi_3, psi_5
on k=1..N; computes 7 statistic families and Stouffer pooled scores; computes
M=200 seeded permutation-control z-scores for lag1, mult, cross.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math
import random

CURVES = [
    ("E1", 1009, 1, 14, 1013),
    ("E2", 1511, 2, 7, 1447),
    ("E3", 2003, 1, 20, 2083),
    ("E4", 2503, 3, 2, 2551),
    ("E5", 3001, 2, 13, 3037),
    ("E6", 3511, 1, 29, 3607),
]
M_PERM = 200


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


def legendre(v, p):
    v %= p
    if v == 0:
        return 0
    return 1 if pow(v, (p - 1) // 2, p) == 1 else -1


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


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, p, a)
        A = ec_add(A, A, p, a)
        k >>= 1
    return R


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    return p + 1 + sum(chi[(x * x % p * x + a * x + b) % p]
                       for x in range(p))


def canonical_point(p, a, b):
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        y = sqrt_mod(v, p)
        if y is not None:
            return (x, min(y, (p - y) % p))
    return None


def psi3(x, a, b, p):
    x2 = x * x % p
    return (3 * x2 % p * x2 + 6 * a % p * x2 + 12 * b % p * x
            - a * a) % p


def tilde_psi4(x, a, b, p):
    x2 = x * x % p
    x3 = x2 * x % p
    x4 = x2 * x2 % p
    x6 = x4 * x2 % p
    inner = (x6 + 5 * a % p * x4 + 20 * b % p * x3
             - 5 * a * a % p * x2 - 4 * a * b % p * x
             - 8 * b * b - a * a * a) % p
    return 2 * inner % p


def psi5(x, a, b, p):
    f = (x * x % p * x + a * x + b) % p
    return (16 * f * f % p * tilde_psi4(x, a, b, p)
            - pow(psi3(x, a, b, p), 3, p)) % p


def poly_m(m, x, a, b, p):
    if m == 3:
        return psi3(x, a, b, p)
    return psi5(x, a, b, p)


def check_division_identity(Q, a, b, p):
    x, y = Q
    f = (x * x % p * x + a * x + b) % p
    assert y * y % p == f
    p3 = psi3(x, a, b, p)
    t4 = tilde_psi4(x, a, b, p)
    p5 = psi5(x, a, b, p)
    p2 = 2 * y % p
    p4 = 2 * y % p * t4 % p
    # m=3: psi2*psi4/psi3^2
    x3_formula = (x - p2 * p4 * pow(p3 * p3 % p, p - 2, p)) % p
    x3_actual = ec_mul(3, Q, p, a)[0]
    # psi6 = (psi3/psi2)*(psi5*psi2^2 - psi4^2)
    p6 = (p3 * pow(p2, p - 2, p) % p
          * ((p5 * p2 % p * p2 - p4 * p4) % p)) % p
    x5_formula = (x - p4 * p6 * pow(p5 * p5 % p, p - 2, p)) % p
    x5_actual = ec_mul(5, Q, p, a)[0]
    return (x3_formula == x3_actual), (x5_formula == x5_actual)


def stats_for(seq, r, m):
    N = len(seq)
    bias = sum(seq) / math.sqrt(N)
    lag1 = sum(seq[i] * seq[i + 1] for i in range(N - 1)) / math.sqrt(N - 1)
    pull = [min((m * k) % r, r - ((m * k) % r)) - 1 for k in range(1, N + 1)]
    mult = sum(seq[i] * seq[pull[i]] for i in range(N)) / math.sqrt(N)
    return bias, lag1, mult


def cross_stat(s3, s5, N):
    return sum(a * b for a, b in zip(s3, s5)) / math.sqrt(N)


def perm_z(obs, seq, stat_fn, seed):
    rng = random.Random(seed)
    vals = []
    arr = list(seq)
    for _ in range(M_PERM):
        rng.shuffle(arr)
        vals.append(stat_fn(arr))
    mean = sum(vals) / len(vals)
    var = sum((v - mean) ** 2 for v in vals) / (len(vals) - 1)
    sd = math.sqrt(var)
    return 0.0 if sd == 0 else (obs - mean) / sd


def compact_z_perm(seq, other, r, m, statkind, seed):
    N = len(seq)
    if statkind == "lag1":
        def fn(a):
            return sum(a[i] * a[i + 1] for i in range(N - 1)) / math.sqrt(N - 1)
    elif statkind == "mult":
        pull = [min((m * k) % r, r - ((m * k) % r)) - 1
                for k in range(1, N + 1)]
        def fn(a):
            return sum(a[i] * a[pull[i]] for i in range(N)) / math.sqrt(N)
    else:
        def fn(a):
            return sum(x * y for x, y in zip(a, other)) / math.sqrt(N)
    obs = fn(seq)
    rng = random.Random(seed)
    vals = []
    arr = list(seq)
    for _ in range(M_PERM):
        rng.shuffle(arr)
        vals.append(fn(arr))
    mean = sum(vals) / len(vals)
    var = sum((v - mean) ** 2 for v in vals) / (len(vals) - 1)
    sd = math.sqrt(var)
    return 0.0 if sd == 0 else (obs - mean) / sd


def main():
    out = {
        "task": "T-11095",
        "curves_checked": len(CURVES),
        "M_perm": M_PERM,
        "all_curves_certified": True,
        "all_division_identities_ok": True,
        "identity_checks_total": 0,
        "zero_vanishing_all": True,
        "vanishing_psi3_total": 0,
        "vanishing_psi5_total": 0,
        "individual_stat_checks": 0,
        "all_individual_abs_Z_lt_3p5": True,
        "pooled_families_checked": 0,
        "all_pooled_abs_Z_lt_2p5": True,
        "perm_z_checks": 0,
        "all_perm_abs_z_lt_3": True,
        "max_abs_individual_Z": 0.0,
        "max_abs_pooled_Z": 0.0,
        "max_abs_perm_z": 0.0,
    }
    families = ["bias3", "bias5", "lag1_3", "lag1_5",
                "mult3", "mult5", "cross"]
    pooled_vals = {f: [] for f in families}
    for ci, (cname, p, a, b, r) in enumerate(CURVES):
        cert = (is_prime(p) and is_prime(r) and p > 3 and r != p
                and (4 * a ** 3 + 27 * b * b) % p != 0
                and point_count(p, a, b) == r)
        P = canonical_point(p, a, b)
        if P is None or ec_mul(r, P, p, a) is not None:
            cert = False
        out[f"{cname}_p"] = p
        out[f"{cname}_a"] = a
        out[f"{cname}_b"] = b
        out[f"{cname}_r"] = r
        out[f"{cname}_Px"] = P[0]
        out[f"{cname}_Py"] = P[1]
        out[f"{cname}_N"] = (r - 1) // 2
        out[f"{cname}_certified"] = bool(cert)
        if not cert:
            out["all_curves_certified"] = False
        N = (r - 1) // 2
        # enumerate x([k]P), k=1..N
        xs = []
        cur = P
        for k in range(1, N + 1):
            xs.append(cur[0])
            cur = ec_add(cur, P, p, a)
        # division-polynomial identity on deterministic sample points
        sample_ks = sorted(set([1, 2, 3, 5, N // 2, N]))
        for k in sample_ks:
            Q = ec_mul(k, P, p, a)
            ok3, ok5 = check_division_identity(Q, a, b, p)
            out["identity_checks_total"] += 2
            if not (ok3 and ok5):
                out["all_division_identities_ok"] = False
        # Legendre sequences
        seq3 = []
        seq5 = []
        z3 = z5 = 0
        for x in xs:
            l3 = legendre(psi3(x, a, b, p), p)
            l5 = legendre(psi5(x, a, b, p), p)
            if l3 == 0:
                z3 += 1
            if l5 == 0:
                z5 += 1
            seq3.append(l3 if l3 != 0 else 0)
            seq5.append(l5 if l5 != 0 else 0)
        out["vanishing_psi3_total"] += z3
        out["vanishing_psi5_total"] += z5
        out[f"{cname}_vanishing_psi3"] = z3
        out[f"{cname}_vanishing_psi5"] = z5
        if z3 or z5:
            out["zero_vanishing_all"] = False
        b3, l1_3, m3 = stats_for(seq3, r, 3)
        b5, l1_5, m5 = stats_for(seq5, r, 5)
        cr = cross_stat(seq3, seq5, N)
        vals = {"bias3": b3, "bias5": b5, "lag1_3": l1_3,
                "lag1_5": l1_5, "mult3": m3, "mult5": m5, "cross": cr}
        base_seed = int.from_bytes(hashlib.sha256(
            f"T-11095|{cname}".encode()).digest(), "big")
        perms = {
            "lag1_3": compact_z_perm(seq3, None, r, 3, "lag1", base_seed + 1),
            "lag1_5": compact_z_perm(seq5, None, r, 5, "lag1", base_seed + 2),
            "mult3": compact_z_perm(seq3, None, r, 3, "mult", base_seed + 3),
            "mult5": compact_z_perm(seq5, None, r, 5, "mult", base_seed + 4),
            "cross": compact_z_perm(seq3, seq5, r, 3, "cross", base_seed + 5),
        }
        for fam in families:
            val = vals[fam]
            pooled_vals[fam].append(val)
            out[f"{cname}_{fam}_Z"] = round(val, 6)
            out["individual_stat_checks"] += 1
            if abs(val) >= 3.5:
                out["all_individual_abs_Z_lt_3p5"] = False
            if abs(val) > out["max_abs_individual_Z"]:
                out["max_abs_individual_Z"] = round(abs(val), 6)
        for fam, zv in perms.items():
            out[f"{cname}_zperm_{fam}"] = round(zv, 6)
            out["perm_z_checks"] += 1
            if abs(zv) >= 3.0:
                out["all_perm_abs_z_lt_3"] = False
            if abs(zv) > out["max_abs_perm_z"]:
                out["max_abs_perm_z"] = round(abs(zv), 6)
    for fam in families:
        Zp = sum(pooled_vals[fam]) / math.sqrt(len(CURVES))
        out[f"Zpool_{fam}"] = round(Zp, 6)
        out["pooled_families_checked"] += 1
        if abs(Zp) >= 2.5:
            out["all_pooled_abs_Z_lt_2p5"] = False
        if abs(Zp) > out["max_abs_pooled_Z"]:
            out["max_abs_pooled_Z"] = round(abs(Zp), 6)
    out["hypothesis_supported"] = bool(
        out["all_curves_certified"]
        and out["all_division_identities_ok"]
        and out["zero_vanishing_all"]
        and out["all_individual_abs_Z_lt_3p5"]
        and out["all_pooled_abs_Z_lt_2p5"]
        and out["all_perm_abs_z_lt_3"])
    out["verdict"] = "supports" if out["hypothesis_supported"] else "refutes"
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["all_division_identities_ok"]
        and out["individual_stat_checks"] == 6 * len(families)
        and out["pooled_families_checked"] == len(families)
        and out["perm_z_checks"] == 6 * 5)
    print("T-11095 odd division-polynomial Legendre sequence census")
    print(f"certified={out['all_curves_certified']} "
          f"zero3={out['vanishing_psi3_total']} zero5={out['vanishing_psi5_total']} "
          f"max|Z|={out['max_abs_individual_Z']:.3f} "
          f"max|Zpool|={out['max_abs_pooled_Z']:.3f} "
          f"max|zperm|={out['max_abs_perm_z']:.3f} "
          f"verdict={out['verdict']}")
    for fam in families:
        print(f"  {fam:>7}: Zpool={out[f'Zpool_{fam}']:+.3f}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
