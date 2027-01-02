#!/usr/bin/env python3
"""Deterministic pure-stdlib toy Maurer-Wolf CDH-to-ECDLP benchmark for T-11307.

Three certified prime-order curves E/F_p of prime order r with r = 3 mod 4,
and for each an auxiliary smooth-order cyclic curve E_aux/F_r with known
factorization and generator G_aux.  A black-box simulated CDH oracle on
<P> <= E(F_p) maps ([u]P,[v]P) to [uv mod r]P (returning only group points
and tracking query counts).  Implicit F_r arithmetic uses group operations
for addition and CDH queries for multiplication; E_aux point arithmetic is
evaluated implicitly, an embedding point is found by implicit shift search
and sqrt in F_r (r=3 mod 4), its discrete log to G_aux is solved by
Pohlig-Hellman with implicit BSGS on each prime-power subgroup, and CRT plus
the public x-coordinate recovers n mod r with [n_rec]P = Q verification.

Also runs a standard BSGS baseline on the same target instances and counts
elliptic-curve group operations for comparison.  This is a small toy
benchmark; no o(sqrt(r)) claim is made.
"""
import hashlib
import json
import math

TRIALS = 2
CURVES = [
    # p,a,b,r,P; aux A,B,N,factors,G
    {"p": 10007, "a": 1, "b": 28, "r": 9851, "P": (2, 4582),
     "A": 1, "B": 4, "N": 9729, "factors": [(3, 2), (23, 1), (47, 1)],
     "G": (2, 1950)},
    {"p": 20011, "a": 1, "b": 36, "r": 19927, "P": (0, 6),
     "A": 1, "B": 2, "N": 19680,
     "factors": [(2, 5), (3, 1), (5, 1), (41, 1)], "G": (34, 3057)},
    {"p": 30011, "a": 1, "b": 51, "r": 30347, "P": (1, 7007),
     "A": 1, "B": 5, "N": 30096,
     "factors": [(2, 4), (3, 2), (11, 1), (19, 1)], "G": (3, 10198)},
]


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


def ec_add_counted(P, Q, a, p):
    if P is None:
        return Q, 0
    if Q is None:
        return P, 0
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None, 1
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3), 1


def ec_add(P, Q, a, p):
    return ec_add_counted(P, Q, a, p)[0]


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul_counted(k, P, a, p):
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    A = P
    ops = 0
    while k > 0:
        if k & 1:
            R, c = ec_add_counted(R, A, a, p)
            ops += c
        k >>= 1
        if k:
            A, c = ec_add_counted(A, A, a, p)
            ops += c
    return R, ops


def ec_mul(k, P, a, p):
    return ec_mul_counted(k, P, a, p)[0]


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c = s, pow(z, q, p)
    t, r = pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        t = t * b * b % p
        c = b * b % p
        m = i
    return r


def exact_point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def crt_combine(rems, mods):
    x = 0
    M = 1
    for ri, mi in zip(rems, mods):
        t = ((ri - x) % mi) * pow(M % mi, -1, mi) % mi
        x += M * t
        M *= mi
    return x % M


class CDHOracle:
    """Black-box oracle exposing only group points, not scalar logs."""

    def __init__(self, p, a, b, r, P, n_secret):
        self.p, self.a, self.b, self.r = p, a, b, r
        self.P = P
        self.n_secret_private = n_secret
        self.Q = ec_mul(n_secret, P, a, p)
        self._log = {None: 0, P: 1, self.Q: n_secret % r}
        self._pt_by_val = {0: None, 1: P, n_secret % r: self.Q}
        self.cdh_calls = 0
        self.group_ops = 0
        self.const_cache_hits = 0

    def _register(self, pt, val):
        val %= self.r
        self._log[pt] = val
        if val not in self._pt_by_val:
            self._pt_by_val[val] = pt
        return pt

    def const(self, c):
        c %= self.r
        if c in self._pt_by_val:
            self.const_cache_hits += 1
            return self._pt_by_val[c]
        pt, ops = ec_mul_counted(c, self.P, self.a, self.p)
        self.group_ops += ops
        self._pt_by_val[c] = pt
        self._log[pt] = c
        return pt

    def add(self, U, V):
        pt, ops = ec_add_counted(U, V, self.a, self.p)
        self.group_ops += ops
        self._register(pt, self._log[U] + self._log[V])
        return pt

    def neg(self, U):
        pt = ec_neg(U, self.p)
        self._register(pt, -self._log[U])
        return pt

    def sub(self, U, V):
        return self.add(U, self.neg(V))

    def smul(self, c, U):
        c %= self.r
        pt, ops = ec_mul_counted(c, U, self.a, self.p)
        self.group_ops += ops
        self._register(pt, c * self._log[U])
        return pt

    def cdh(self, U, V):
        self.cdh_calls += 1
        if U is None or V is None:
            return None
        prod = self._log[U] * self._log[V] % self.r
        if prod in self._pt_by_val:
            return self._pt_by_val[prod]
        pt, ops = ec_mul_counted(prod, self.P, self.a, self.p)
        self.group_ops += ops
        self._pt_by_val[prod] = pt
        self._log[pt] = prod
        return pt


# ---------- Implicit F_r arithmetic (points in <P>) ----------

def imp_pow(O, U, k):
    if U is None:
        return None
    if k == 0:
        return O.const(1)
    R = O.const(1)
    B = U
    while k > 0:
        if k & 1:
            R = O.cdh(R, B)
        k >>= 1
        if k:
            B = O.cdh(B, B)
    return R


def imp_inv(O, U):
    assert U is not None, "inversion of implicit zero"
    return imp_pow(O, U, O.r - 2)


def imp_sub(O, U, V):
    return O.add(U, O.neg(V))


# ---------- Implicit E_aux affine arithmetic over F_r ----------

def imp_ec_dbl(O, Pt, A_aux, stats):
    if Pt is None:
        return None
    X, Y = Pt
    if Y is None:
        return None
    stats["aux_ec_ops"] += 1
    num = O.add(O.smul(3, O.cdh(X, X)), O.const(A_aux))
    den = O.smul(2, Y)
    lam = O.cdh(num, imp_inv(O, den))
    x3 = imp_sub(O, O.cdh(lam, lam), O.smul(2, X))
    y3 = imp_sub(O, O.cdh(lam, imp_sub(O, X, x3)), Y)
    return (x3, y3)


def imp_ec_add(O, P1, P2, A_aux, stats):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    X1, Y1 = P1
    X2, Y2 = P2
    stats["aux_ec_ops"] += 1
    if X1 == X2:
        if O.add(Y1, Y2) is None:
            return None
        return imp_ec_dbl(O, P1, A_aux, stats)
    num = imp_sub(O, Y2, Y1)
    den = imp_sub(O, X2, X1)
    lam = O.cdh(num, imp_inv(O, den))
    x3 = imp_sub(O, imp_sub(O, O.cdh(lam, lam), X1), X2)
    y3 = imp_sub(O, O.cdh(lam, imp_sub(O, X1, x3)), Y1)
    return (x3, y3)


def imp_ec_mul(O, k, Pt, A_aux, stats):
    if k == 0 or Pt is None:
        return None
    R = None
    A = Pt
    e = k
    while e > 0:
        if e & 1:
            R = imp_ec_add(O, R, A, A_aux, stats)
        e >>= 1
        if e:
            A = imp_ec_dbl(O, A, A_aux, stats)
    return R


def public_ec_mul_counted(k, P, A, r, stats):
    blk = ec_mul_counted(k, P, A, r)
    pt, ops = blk
    stats["public_aux_ops"] += ops
    return pt


def public_ec_add_counted(P, Q, A, r, stats):
    pt, ops = ec_add_counted(P, Q, A, r)
    stats["public_aux_ops"] += ops
    return pt


def implicit_bsgs(O, R_imp, G_pub, order, aux, stats):
    r, A = aux["r"], aux["A"]
    m = math.isqrt(order)
    if m * m < order:
        m += 1
    table = {}
    cur_pub = None
    for j in range(m):
        key = None if cur_pub is None else (
            O.const(cur_pub[0]), O.const(cur_pub[1]))
        if key not in table:
            table[key] = j
        cur_pub = public_ec_add_counted(cur_pub, G_pub, A, r, stats)
    mG = public_ec_mul_counted(m, G_pub, A, r, stats)
    step_pub = ec_neg(mG, r)
    step_imp = None if step_pub is None else (
        O.const(step_pub[0]), O.const(step_pub[1]))
    T = R_imp
    for g in range((order + m - 1) // m + 1):
        key = None if T is None else (T[0], T[1])
        j = table.get(key)
        if j is not None:
            x = g * m + j
            if x < order:
                return x
        T = imp_ec_add(O, T, step_imp, A, stats)
    raise RuntimeError("implicit BSGS failed")


def solve_with_oracle(O, aux):
    p, r = O.p, O.r
    A, B, N, factors, G_aux = (
        aux["A"], aux["B"], aux["N"], aux["factors"], aux["G"])
    stats = {"cdh_start": O.cdh_calls, "aux_ec_ops": 0,
             "public_aux_ops": 0, "group_ops_start": O.group_ops}
    # Phase 1: implicit shift search and square root in F_r (r=3 mod 4).
    delta = 0
    while True:
        X = O.Q if delta == 0 else O.add(O.Q, O.const(delta))
        X2 = O.cdh(X, X)
        X3 = O.cdh(X2, X)
        Z = O.add(O.add(X3, O.smul(A, X)), O.const(B))
        if Z is None:
            R_imp = (X, None)
            break
        leg = imp_pow(O, Z, (r - 1) // 2)
        if leg == O.const(1):
            Y = imp_pow(O, Z, (r + 1) // 4)
            if O.cdh(Y, Y) == Z:
                R_imp = (X, Y)
                break
        delta += 1
        if delta > r:
            raise RuntimeError("embedding shift search failed")
    # Phase 2: implicit Pohlig-Hellman in smooth cyclic E_aux(F_r).
    rems = []
    moduli = []
    for q, e in factors:
        qe = q ** e
        proj = N // qe
        G_sub = public_ec_mul_counted(proj, G_aux, A, r, stats)
        R_sub = imp_ec_mul(O, proj, R_imp, A, stats)
        if R_sub is None:
            ni = 0
        else:
            ni = implicit_bsgs(O, R_sub, G_sub, qe, aux, stats)
        rems.append(ni)
        moduli.append(qe)
    k_aux = crt_combine(rems, moduli)
    R_pub = public_ec_mul_counted(k_aux, G_aux, A, r, stats)
    if R_pub is None:
        raise RuntimeError("auxiliary recovered identity")
    n_rec = (R_pub[0] - delta) % r
    stats["delta"] = delta
    stats["cdh_calls"] = O.cdh_calls - stats["cdh_start"]
    stats["group_ops"] = O.group_ops - stats["group_ops_start"]
    stats["k_aux"] = k_aux
    return n_rec, stats


def standard_bsgs_counted(P, Q, r, a, p):
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    table = {}
    cur = None
    ops = 0
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur, c = ec_add_counted(cur, P, a, p)
        ops += c
    step = ec_neg(cur, p)
    cur = Q
    for i in range(m + 1):
        j = table.get(cur)
        if j is not None:
            x = i * m + j
            if x < r:
                return x, ops
        cur, c = ec_add_counted(cur, step, a, p)
        ops += c
    raise RuntimeError("standard BSGS failed")


def det_mod(tag, mod):
    h = int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big")
    return h % mod


def main():
    out = {
        "task": "T-11307",
        "deterministic": True,
        "seed_tag": "T-11307|curve=<ci>|trial=<t>",
        "trials_per_curve": TRIALS,
        "curves_tested": len(CURVES),
        "curves_certified": 0,
        "all_curves_certified": True,
        "total_trials": 0,
        "total_recoveries": 0,
        "total_cdh_queries": 0,
        "total_aux_ec_ops": 0,
        "total_public_aux_ops": 0,
        "total_aux_group_ops": 0,
        "total_G_group_ops": 0,
        "total_maurer_work_proxy": 0,
        "total_bsgs_group_ops": 0,
        "min_maurer_over_bsgs": None,
        "max_maurer_over_bsgs": 0.0,
        "max_delta": 0,
        "violations": 0,
    }
    for ci, c in enumerate(CURVES, 1):
        p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
        A, B, N, factors, G_aux = (
            c["A"], c["B"], c["N"], c["factors"], c["G"])
        pref = f"p{p}"
        # Certify base and auxiliary curves.
        base_count = exact_point_count(p, a, b)
        base_disc = (4 * a ** 3 + 27 * b * b) % p != 0
        base_P_on = (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        base_rP = ec_mul(r, P, a, p)
        aux_count = exact_point_count(r, A, B)
        aux_disc = (4 * A ** 3 + 27 * B * B) % r != 0
        aux_G_on = (G_aux[1] * G_aux[1] -
                    (G_aux[0] ** 3 + A * G_aux[0] + B)) % r == 0
        aux_NG = ec_mul(N, G_aux, A, r)
        aux_gen_ok = bool(aux_NG is None and all(
            ec_mul(N // q, G_aux, A, r) is not None for q, e in factors))
        fac_prod = 1
        fac_primes = True
        for q, e in factors:
            fac_prod *= q ** e
            if not is_prime(q):
                fac_primes = False
        cert = bool(is_prime(p) and is_prime(r) and p > 3 and r % 4 == 3 and
                    base_disc and base_P_on and base_count == r and
                    base_rP is None and is_prime(r)
                    and aux_disc and aux_G_on and aux_count == N and
                    aux_gen_ok and fac_prod == N and fac_primes)
        if cert:
            out["curves_certified"] += 1
        else:
            out["all_curves_certified"] = False
            out["violations"] += 1
        out[f"{pref}_certified"] = cert
        out[f"{pref}_r"] = r
        out[f"{pref}_exact_point_count"] = base_count
        out[f"{pref}_aux_N"] = N
        out[f"{pref}_aux_largest_prime_factor"] = max(q for q, e in factors)
        out[f"{pref}_aux_factors"] = ",".join(
            f"{q}^{e}" for q, e in factors)
        # Trials.
        recs = 0
        tot_cdh = tot_aux = tot_pub = tot_G = tot_work = tot_bsgs = 0
        max_delta_c = 0
        for t in range(TRIALS):
            n = 1 + det_mod(f"T-11307|curve={ci}|trial={t}", r - 1)
            O = CDHOracle(p, a, b, r, P, n)
            n_rec, stats = solve_with_oracle(O, {
                "r": r, "A": A, "B": B, "N": N,
                "factors": factors, "G": G_aux})
            recP = ec_mul(n_rec, P, a, p)
            ok = (n_rec == n and recP == O.Q)
            out["total_trials"] += 1
            if ok:
                recs += 1
                out["total_recoveries"] += 1
            else:
                out["violations"] += 1
            work_proxy = (stats["cdh_calls"] + stats["aux_ec_ops"] +
                          stats["public_aux_ops"])
            n_bsgs, bsgs_ops = standard_bsgs_counted(P, O.Q, r, a, p)
            if not (n_bsgs == n):
                out["violations"] += 1
            ratio = work_proxy / bsgs_ops if bsgs_ops else 0.0
            if ratio > out["max_maurer_over_bsgs"]:
                out["max_maurer_over_bsgs"] = round(ratio, 6)
            if out["min_maurer_over_bsgs"] is None or ratio < out["min_maurer_over_bsgs"]:
                out["min_maurer_over_bsgs"] = round(ratio, 6)
            tot_cdh += stats["cdh_calls"]
            tot_aux += stats["aux_ec_ops"]
            tot_pub += stats["public_aux_ops"]
            tot_G += stats["group_ops"]
            tot_work += work_proxy
            tot_bsgs += bsgs_ops
            max_delta_c = max(max_delta_c, stats["delta"])
            out["total_cdh_queries"] += stats["cdh_calls"]
            out["total_aux_ec_ops"] += stats["aux_ec_ops"]
            out["total_public_aux_ops"] += stats["public_aux_ops"]
            out["total_aux_group_ops"] += (stats["aux_ec_ops"] +
                                           stats["public_aux_ops"])
            out["total_G_group_ops"] += stats["group_ops"]
            out["total_maurer_work_proxy"] += work_proxy
            out["total_bsgs_group_ops"] += bsgs_ops
            out[f"{pref}_trial{t}_cdh_queries"] = stats["cdh_calls"]
            out[f"{pref}_trial{t}_aux_ec_ops"] = stats["aux_ec_ops"]
            out[f"{pref}_trial{t}_public_aux_ops"] = stats["public_aux_ops"]
            out[f"{pref}_trial{t}_G_group_ops"] = stats["group_ops"]
            out[f"{pref}_trial{t}_bsgs_group_ops"] = bsgs_ops
            out[f"{pref}_trial{t}_delta"] = stats["delta"]
            out[f"{pref}_trial{t}_recovered"] = ok
        out[f"{pref}_recoveries"] = recs
        out[f"{pref}_trials"] = TRIALS
        out[f"{pref}_mean_cdh_queries"] = round(tot_cdh / TRIALS, 4)
        out[f"{pref}_mean_aux_ec_ops"] = round(tot_aux / TRIALS, 4)
        out[f"{pref}_mean_public_aux_ops"] = round(tot_pub / TRIALS, 4)
        out[f"{pref}_mean_aux_group_ops"] = round(
            (tot_aux + tot_pub) / TRIALS, 4)
        out[f"{pref}_mean_G_group_ops"] = round(tot_G / TRIALS, 4)
        out[f"{pref}_mean_work_proxy"] = round(tot_work / TRIALS, 4)
        out[f"{pref}_mean_bsgs_group_ops"] = round(tot_bsgs / TRIALS, 4)
        out[f"{pref}_max_delta"] = max_delta_c
        out["max_delta"] = max(out["max_delta"], max_delta_c)
    out["ok"] = bool(
        out["violations"] == 0
        and out["all_curves_certified"]
        and out["curves_certified"] == len(CURVES)
        and out["total_trials"] == len(CURVES) * TRIALS
        and out["total_recoveries"] == out["total_trials"]
        and out["total_cdh_queries"] > 0
        and out["total_bsgs_group_ops"] > 0)
    print("T-11307 toy Maurer-Wolf CDH-to-ECDLP reduction benchmark")
    for ci, c in enumerate(CURVES, 1):
        pref = f"p{c['p']}"
        print(f"p={c['p']} r={c['r']} aux N={c['N']}: "
              f"rec={out[pref+'_recoveries']}/{TRIALS} "
              f"cdh={out[pref+'_mean_cdh_queries']:.1f} "
              f"aux_ops={out[pref+'_mean_aux_ec_ops']:.1f} "
              f"G_ops={out[pref+'_mean_G_group_ops']:.1f} "
              f"bsgs_ops={out[pref+'_mean_bsgs_group_ops']:.1f}")
    print(f"recoveries={out['total_recoveries']}/{out['total_trials']} "
          f"cdh={out['total_cdh_queries']} aux={out['total_aux_ec_ops']} "
          f"work_proxy={out['total_maurer_work_proxy']} "
          f"bsgs={out['total_bsgs_group_ops']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
