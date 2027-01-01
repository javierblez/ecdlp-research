#!/usr/bin/env python3
"""T-10916: Negation-map Pollard rho sqrt(2) speedup and 1/(2m) escape rate.

Empirical test of negation-map equivalence-class m-adding (m=32) Pollard rho
walks with deterministic doubling escape for fruitless 2-cycles, versus standard
m-adding walks, on six certified non-anomalous prime-order curves
E_p / F_p : y^2 = x^3 + x + b.

Pure Python 3 stdlib only (hashlib, math, json). Deterministic: every per-trial
value (n_t, a_0, b_0, branch pairs (c_i,d_i)) is derived from SHA-256 of the
UTF-8 encoding of "p:t:LABEL:idx" reduced modulo r.

A collision whose linear equation has a zero denominator is "useless" (n is
undetermined from it); the walk is then continued past the first collision
(which fixes T) to recover n from the first useful collision. If the walk enters
an exact cycle (every subsequent collision is also useless), a doubling breakout
step is applied to escape the cycle before resuming the scan. T is always the
first collision, as specified; E freezes at T_neg. Breakout steps occur after
T_neg and therefore do not affect T, E, speedup or escape-rate metrics.

Emits a flat ECDLP_RESULT_JSON object on stdout.
"""

import hashlib
import json
import math
import sys

CURVES = [
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (3511, 29, 3607),
    (4001, 27, 4019),
    (4507, 18, 4493),
]
M = 32
TRIALS = 200
LABEL = "T-10916"
MAX_STEPS = 5000
A_COEF = 1  # curve y^2 = x^3 + A_COEF*x + b

SQRT2 = math.sqrt(2.0)
SQRT_PI_2 = math.sqrt(math.pi / 2.0)
SQRT_PI_4 = math.sqrt(math.pi / 4.0)
ONE_OVER_2M = 1.0 / (2.0 * M)  # 1/64


# ---------------- elliptic-curve arithmetic over F_p ----------------

def inv_mod(a, p):
    return pow(a % p, p - 2, p)


def ec_add(P, Q, p, a=A_COEF):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + a) * inv_mod(2 * y1, p) % p
    else:
        m = (y2 - y1) * inv_mod(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a=A_COEF):
    k = int(k)
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    addend = P
    while k:
        if k & 1:
            R = ec_add(R, addend, p, a)
        addend = ec_add(addend, addend, p, a)
        k >>= 1
    return R


def legendre(v, p):
    v %= p
    if v == 0:
        return 0
    e = pow(v, (p - 1) // 2, p)
    if e == p - 1:
        return -1
    return 1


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


# ---------------- deterministic SHA-256 derivation ----------------

def derive_u64(p, t, idx):
    msg = "{p}:{t}:{LABEL}:{idx}".format(p=p, t=t, LABEL=LABEL, idx=idx).encode("utf-8")
    return int.from_bytes(hashlib.sha256(msg).digest()[:8], "big")


# ---------------- curve certification & generator ----------------

def certify_curve(p, b, r):
    # Legendre-sum point count: #E = 1 + sum_x (1 + chi(x^3+x+b))
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        total += 1 + legendre(rhs, p)
    ok_count = (total == r)
    ok_prime = is_prime(r)
    # find generator P: minimal x>=0, minimal y in [0,(p-1)/2]
    P = None
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if legendre(rhs, p) < 0:
            continue
        y_found = None
        for y in range((p - 1) // 2 + 1):
            if (y * y) % p == rhs:
                y_found = y
                break
        if y_found is not None:
            P = (x, y_found)
            break
    ok_rP = (ec_mul(r, P, p) is None)
    return {
        "legendre_count": total,
        "r": r,
        "count_equals_r": ok_count,
        "r_is_prime": ok_prime,
        "P": [list(P)] if P else None,
        "rP_is_O": ok_rP,
        "certified": bool(ok_count and ok_prime and P is not None and ok_rP),
    }


# ---------------- the two walks ----------------

def canon(P, p):
    """Canonical representative (x, min(y,p-y)) and sign s.t. R = s * C."""
    if P is None:
        return None, 1
    x, y = P
    if y <= (p - 1) // 2:
        return (x, y), 1
    return (x, (p - y) % p), -1


def branch_pairs(p, t, r):
    n = derive_u64(p, t, 0) % (r - 1) + 1
    a0 = derive_u64(p, t, 1) % r
    b0 = derive_u64(p, t, 2) % r
    pairs = []
    for i in range(M):
        c = derive_u64(p, t, 3 + 2 * i) % r
        d = derive_u64(p, t, 4 + 2 * i) % r
        pairs.append((c, d))
    return n, a0, b0, pairs


def walk_standard(P, Q, branches, branch_coeffs, p, r, a0, b0):
    """Standard m-adding walk. Returns (T_std, n_std).

    T_std = first full state collision R_k = R_j.
    n_std recovered from the first useful collision (nonzero denominator).
    """
    R = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q, p), p)
    a, b = a0 % r, b0 % r
    seen = {}  # point -> (k, a, b)  (first occurrence only)
    k = 0
    T_std = None
    n_std = None
    while k < MAX_STEPS:
        if R in seen:
            j, aj, bj = seen[R]
            if T_std is None:
                T_std = k                     # first state collision (timing)
            if n_std is None:
                num = (a - aj) % r
                denom = (bj - b) % r
                if denom != 0:                # useful collision -> recover n
                    n_std = (num * pow(denom, r - 2, r)) % r
            if T_std is not None and n_std is not None:
                return T_std, n_std
        else:
            seen[R] = (k, a, b)
        i = 0 if R is None else R[0] % M
        ci, di = branch_coeffs[i]
        Si = branches[i]
        R = ec_add(R, Si, p)
        a = (a + ci) % r
        b = (b + di) % r
        k += 1
    return T_std, n_std  # may be None if cap hit


def walk_negation(P, Q, branches, branch_coeffs, p, r, a0, b0):
    """Negation-map m-adding walk with doubling escape. Returns (T_neg, E, n_neg).

    T_neg = first x-collision (timing). Escape counter E freezes at T_neg.
    n_neg recovered from the first useful collision (nonzero denominator).
    If the walk enters an exact cycle (every collision useless), a doubling
    breakout step is applied to escape the cycle before resuming the scan.
    Breakout happens after T_neg, so it does not affect T_neg or E.
    """
    R0 = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q, p), p)
    C, sig = canon(R0, p)          # C_k, sig_k : R_k = sig_k * C_k
    a, b = a0 % r, b0 % r          # actual coefficients of R_k = aP + bQ
    seen = {}                      # xkey -> (j, a_j, b_j, sig_j, C_j) (first occurrence)
    k = 0
    E = 0
    old_C = None                   # C_{k-1}
    T_neg = None
    n_neg = None
    breakout = False               # once True, use a doubling step to escape an exact cycle
    while k < MAX_STEPS:
        xkey = None if C is None else C[0]
        if xkey in seen:
            j, aj, bj, sj, Cj = seen[xkey]
            if T_neg is None:
                T_neg = k          # first x-collision (timing); stop counting escapes after
            if n_neg is None:
                if C == Cj:
                    s = sig * sj           # R_k = s * R_j
                else:
                    s = -sig * sj
                num = (a - s * aj) % r
                denom = (s * bj - b) % r
                if denom != 0:             # useful collision -> recover n
                    n_neg = (num * pow(denom, r - 2, r)) % r
                    return T_neg, E, n_neg
                breakout = True            # useless collision: break exact cycle next step
        else:
            seen[xkey] = (k, a, b, sig, C)
        i = 0 if C is None else C[0] % M
        ci, di = branch_coeffs[i]
        if breakout:
            # escape an exact cycle: double the canonical point (post-T_neg, so E is unaffected)
            Rp = ec_mul(2, C, p)
            Ak = (sig * a) % r
            Bk = (sig * b) % r
            ap = (2 * Ak) % r
            bp = (2 * Bk) % r
            breakout = False
        else:
            Si = branches[i]
            Rp = ec_add(C, Si, p)        # candidate actual next point
            escaped = False
            if T_neg is None and k >= 1 and Rp is not None and old_C is not None:
                xRp = None if Rp is None else Rp[0]
                xCp = None if old_C is None else old_C[0]
                if xRp == xCp:           # fruitless 2-cycle -> doubling escape
                    Rp = ec_mul(2, C, p)
                    escaped = True
                    E += 1
            Ak = (sig * a) % r           # coefficients of canonical C_k
            Bk = (sig * b) % r
            if escaped:
                ap = (2 * Ak) % r
                bp = (2 * Bk) % r
            else:
                ap = (Ak + ci) % r
                bp = (Bk + di) % r
        a, b = ap, bp                # R_{k+1} = ap P + bp Q
        old_C = C                    # C_k becomes old_C for next iteration
        C, sig = canon(Rp, p)        # C_{k+1}, sig_{k+1}
        k += 1
    return T_neg, E, n_neg


# ---------------- main ----------------

def main():
    results = {
        "task_id": "T-10916",
        "curves": [],
        "trials_total": 0,
        "neg_recovered": 0,
        "neg_errors": 0,
        "neg_norecovery": 0,
        "std_recovered": 0,
        "std_errors": 0,
        "std_norecovery": 0,
        "T_std_total": 0,
        "T_neg_total": 0,
        "E_total": 0,
        "neg_recovery_rate": 0.0,
        "std_recovery_rate": 0.0,
        "neg_error_rate": 0.0,
        "std_error_rate": 0.0,
        "sigma_pool": 0.0,
        "eta_pool": 0.0,
        "norm_T_std_pool": 0.0,
        "norm_T_neg_pool": 0.0,
        "ok": False,
    }
    all_T_std = []
    all_T_neg = []
    all_norm_std = []
    all_norm_neg = []
    certified = 0

    for (p, b, r) in CURVES:
        cert = certify_curve(p, b, r)
        if not cert["certified"]:
            results["curves"].append({
                "p": p, "b": b, "r": r, "certified": False, "cert": cert,
            })
            continue
        certified += 1
        P = tuple(cert["P"][0])
        Tstds = []
        Tnegs = []
        Es = []
        for t in range(1, TRIALS + 1):
            n, a0, b0, pairs = branch_pairs(p, t, r)
            Q = ec_mul(n, P, p)
            branches = [ec_add(ec_mul(c, P, p), ec_mul(d, Q, p), p)
                        for (c, d) in pairs]
            branch_coeffs = pairs
            Tstd, n_std = walk_standard(P, Q, branches, branch_coeffs, p, r, a0, b0)
            Tneg, E, n_neg = walk_negation(P, Q, branches, branch_coeffs, p, r, a0, b0)
            results["trials_total"] += 1
            if Tstd is None or Tneg is None:
                results["std_norecovery"] += 1
                results["neg_norecovery"] += 1
                continue
            Tstds.append(Tstd)
            Tnegs.append(Tneg)
            Es.append(E)
            all_T_std.append(Tstd)
            all_T_neg.append(Tneg)
            results["T_std_total"] += Tstd
            results["T_neg_total"] += Tneg
            results["E_total"] += E
            rr = math.sqrt(r)
            all_norm_std.append(Tstd / rr)
            all_norm_neg.append(Tneg / rr)
            # standard-walk recovery
            ok_std = (n_std is not None) and (n_std == n)
            err_std = (n_std is not None) and (n_std != n)
            if ok_std:
                results["std_recovered"] += 1
            elif err_std:
                results["std_errors"] += 1
            else:
                results["std_norecovery"] += 1
            # negation-walk recovery
            ok_neg = (n_neg is not None) and (n_neg == n)
            err_neg = (n_neg is not None) and (n_neg != n)
            if ok_neg:
                results["neg_recovered"] += 1
            elif err_neg:
                results["neg_errors"] += 1
            else:
                results["neg_norecovery"] += 1
        mean_std = sum(Tstds) / len(Tstds) if Tstds else 0.0
        mean_neg = sum(Tnegs) / len(Tnegs) if Tnegs else 0.0
        sigma = (mean_std / mean_neg) if mean_neg > 0 else 0.0
        eta = (sum(Es) / sum(Tnegs)) if sum(Tnegs) > 0 else 0.0
        results["curves"].append({
            "p": p, "b": b, "r": r, "certified": True, "cert": cert,
            "trials": len(Tstds),
            "mean_T_std": mean_std,
            "mean_T_neg": mean_neg,
            "speedup": sigma,
            "speedup_diff": abs(sigma - SQRT2),
            "escape_rate": eta,
            "escape_diff": abs(eta - ONE_OVER_2M),
        })

    results["curves_certified"] = certified
    tt = results["trials_total"]
    results["neg_recovery_rate"] = (results["neg_recovered"] / tt if tt else 0.0)
    results["std_recovery_rate"] = (results["std_recovered"] / tt if tt else 0.0)
    results["neg_error_rate"] = (results["neg_errors"] / tt if tt else 0.0)
    results["std_error_rate"] = (results["std_errors"] / tt if tt else 0.0)
    results["sigma_pool"] = (results["T_std_total"] / results["T_neg_total"]
                             if results["T_neg_total"] else 0.0)
    results["eta_pool"] = (results["E_total"] / results["T_neg_total"]
                           if results["T_neg_total"] else 0.0)
    results["norm_T_std_pool"] = (sum(all_norm_std) / len(all_norm_std) if all_norm_std else 0.0)
    results["norm_T_neg_pool"] = (sum(all_norm_neg) / len(all_norm_neg) if all_norm_neg else 0.0)

    checks = []
    checks.append(("certified_all6", certified == 6))
    checks.append(("std_recovery_ge_99", results["std_recovery_rate"] >= 0.99))
    checks.append(("neg_recovery_ge_99", results["neg_recovery_rate"] >= 0.99))
    checks.append(("std_zero_errors", results["std_errors"] == 0))
    checks.append(("neg_zero_errors", results["neg_errors"] == 0))
    per_curve_sigma_ok = all(
        abs(c["speedup"] - SQRT2) <= 0.15 for c in results["curves"] if c["certified"]
    )
    per_curve_eta_ok = all(
        abs(c["escape_rate"] - ONE_OVER_2M) <= 0.005 for c in results["curves"] if c["certified"]
    )
    checks.append(("per_curve_sigma", per_curve_sigma_ok))
    checks.append(("pool_sigma", abs(results["sigma_pool"] - SQRT2) <= 0.08))
    checks.append(("per_curve_eta", per_curve_eta_ok))
    checks.append(("pool_eta", abs(results["eta_pool"] - ONE_OVER_2M) <= 0.0025))
    checks.append(("norm_std", abs(results["norm_T_std_pool"] - SQRT_PI_2) <= 0.08))
    checks.append(("norm_neg", abs(results["norm_T_neg_pool"] - SQRT_PI_4) <= 0.08))
    results["checks"] = [{"name": n, "passed": bool(v)} for (n, v) in checks]
    results["ok"] = all(v for (_, v) in checks)
    results["sqrt2"] = SQRT2
    results["one_over_2m"] = ONE_OVER_2M
    results["sqrt_pi_2"] = SQRT_PI_2
    results["sqrt_pi_4"] = SQRT_PI_4

    print(json.dumps(results))
    return 0 if results["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
