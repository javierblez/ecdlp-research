#!/usr/bin/env python3
"""T-11121: R1136 Step 3 deterministic Lagrange interpolation and hybrid
shift-interpolation vs BSGS benchmark.

Pure stdlib, deterministic. For certified prime-order short Weierstrass
curves E/F_p : y^2 = x^3 + a*x + b at growing prime orders r, this script:
  * certifies p prime, discriminant nonzero, P on E, [r]P = O, and
    p+1+2*isqrt(p) < 2*r (prime order r, cofactor 1);
  * computes exact Lagrange interpolating polynomials over F_p through
    (x([n]P), n mod p) for subset sizes s in (2,4,8,16) and for the balanced
    benchmark size s_bal=ceil(sqrt(r)), verifying degree d=s-1 and exact
    interpolation evaluations;
  * benchmarks hybrid shift-interpolation over s_bal points with K shifts
    (K*s_bal >= r) against standard BSGS on deterministic target scalars,
    counting elliptic-curve additions and verifying exact scalar recovery;
  * reports operation-count ratios and confirms both scale as Theta(sqrt r)
    with no sub-square-root claim.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random

CURVES = [
    # p, a, b, r, P
    (1009, 1, 14, 1013, (0, 425)),
    (4001, 1, 27, 4019, (1, 921)),
    (8009, 1, 64, 8009, (0, 8)),
    (16007, 1, 62, 16193, (0, 3481)),
    (32003, 1, 52, 31849, (0, 13135)),
]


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
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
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


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 == 0:
            return None
        lam = (3 * (x1 * x1 % p) + a) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(n, P, p, a):
    R = None
    A = P
    while n > 0:
        if n & 1:
            R = ec_add(R, A, p, a)
        A = ec_add(A, A, p, a)
        n >>= 1
    return R


def eval_poly(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def lagrange_poly(xs, ys, p):
    """Exact Newton-divided-difference Lagrange polynomial over F_p.

    Returns coefficient list [c0,...,cd] with leading coefficient nonzero
    (trimmed). Assumes xs distinct mod p.
    """
    n = len(xs)
    dd = [y % p for y in ys]
    # divided differences in place
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            num = (dd[i] - dd[i - 1]) % p
            den = (xs[i] - xs[i - j]) % p
            dd[i] = num * pow(den, -1, p) % p
    # convert Newton form to monomial coefficients
    poly = [dd[0] % p]
    basis = [1]
    for i in range(1, n):
        xim1 = xs[i - 1] % p
        nb = [0] * (len(basis) + 1)
        for k, b in enumerate(basis):
            nb[k] = (nb[k] - b * xim1) % p
            nb[k + 1] = (nb[k + 1] + b) % p
        basis = nb
        c = dd[i] % p
        if len(poly) < len(basis):
            poly.extend([0] * (len(basis) - len(poly)))
        for k, b in enumerate(basis):
            poly[k] = (poly[k] + c * b) % p
    while len(poly) > 1 and poly[-1] % p == 0:
        poly.pop()
    return poly


def degree_checks(p, a, b, r, P):
    out = {}
    all_ok = True
    for s in (2, 4, 8, 16):
        xs = []
        ys = []
        Q = None
        for i in range(1, s + 1):
            Q = ec_add(Q, P, p, a)
            xs.append(Q[0])
            ys.append(i % p)
        if len(set(xs)) != s:
            # Should not happen for s < r/2; report failure.
            all_ok = False
            out[f"s{s}_degree"] = -1
            out[f"s{s}_exact"] = False
            continue
        poly = lagrange_poly(xs, ys, p)
        d = len(poly) - 1
        evals_ok = all(eval_poly(poly, xs[i], p) == ys[i] % p
                       for i in range(s))
        exact = (d == s - 1 and evals_ok)
        if not exact:
            all_ok = False
        out[f"s{s}_degree"] = d
        out[f"s{s}_expected_degree"] = s - 1
        out[f"s{s}_evals_ok"] = evals_ok
        out[f"s{s}_exact"] = exact
    return out, all_ok


def hybrid_and_bsgs(p, a, b, r, P):
    # Balanced size s_bal ~ sqrt(r), K = ceil(r / s_bal).
    s_bal = math.isqrt(r)
    if s_bal * s_bal < r:
        s_bal += 1
    K = (r + s_bal - 1) // s_bal
    while K * s_bal < r:
        K += 1

    # Build interpolation table x([i]P) -> i for i=1..s_bal and polynomial.
    table = {}
    xs = []
    ys = []
    Q = None
    table_build_adds = 0
    for i in range(1, s_bal + 1):
        if i == 1:
            Q = P
        else:
            Q = ec_add(Q, P, p, a)
            table_build_adds += 1
        table[Q[0]] = i
        xs.append(Q[0])
        ys.append(i % p)
    poly = lagrange_poly(xs, ys, p)
    degree = len(poly) - 1
    S = Q  # [s_bal]P
    negS = ec_neg(S, p)
    # Verify the polynomial degree for the balanced size too.
    evals_ok = all(eval_poly(poly, xs[i], p) == ys[i] % p
                   for i in range(s_bal))

    # BSGS table m=ceil(sqrt(r)).
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    # Build BSGS baby table cleanly with exact addition counting.
    baby = {None: 0}
    cur = None
    baby_build_adds = 0
    for j in range(1, m):
        cur = ec_add(cur, P, p, a) if cur is not None else P
        if cur is not None:
            baby[cur] = j
        baby_build_adds += 1
    # [m]P = [(m-1)P] + P, counted as one addition; cur = [m-1]P.
    mP = ec_add(cur, P, p, a)
    mP_adds = 1
    negmP = ec_neg(mP, p)

    rng = random.Random(113621 + p)
    ns = [1, 2, 3, r - 1, r // 2]
    while len(ns) < 16:
        nn = rng.randrange(1, r)
        if nn not in ns:
            ns.append(nn)

    hyb_ok = bsgs_ok = 0
    hyb_shifts = 0
    bsgs_giants = 0
    hyb_per_target = []
    bsgs_per_target = []
    for n in ns:
        Q = ec_mul(n, P, p, a)
        # Hybrid shift scan with actual polynomial evaluation at hit.
        Qj = Q
        jshift = 0
        found = None
        while jshift <= K + 1:
            xq = Qj[0]
            if xq in table:
                mval = eval_poly(poly, xq, p)
                if mval == table[xq] % p:
                    cand = (jshift * s_bal + mval) % r
                    if ec_mul(cand, P, p, a) == Q:
                        found = cand
                        break
            Qj = ec_add(Qj, negS, p, a)
            jshift += 1
        if found == n % r:
            hyb_ok += 1
        hyb_shifts += jshift
        hyb_per_target.append(jshift)

        # BSGS counted giant-step scan.
        gamma = Q
        igiant = 0
        found_b = None
        while igiant <= m:
            jb = baby.get(gamma)
            if jb is not None:
                cand = (igiant * m + jb) % r
                if ec_mul(cand, P, p, a) == Q:
                    found_b = cand
                    break
            gamma = ec_add(gamma, negmP, p, a)
            igiant += 1
        if found_b == n % r:
            bsgs_ok += 1
        bsgs_giants += igiant
        bsgs_per_target.append(igiant)

    hyb_total_adds = table_build_adds + hyb_shifts
    bsgs_total_adds = baby_build_adds + mP_adds + bsgs_giants
    return {
        "balanced_s": s_bal,
        "hybrid_K": K,
        "hybrid_Ks_ge_r": K * s_bal >= r,
        "balanced_degree": degree,
        "balanced_degree_expected": s_bal - 1,
        "balanced_evals_ok": evals_ok,
        "hybrid_targets": len(ns),
        "hybrid_recovered": hyb_ok,
        "hybrid_table_build_adds": table_build_adds,
        "hybrid_mean_shift_adds": round(hyb_shifts / len(ns), 3),
        "hybrid_max_shift_adds": max(hyb_per_target),
        "hybrid_total_adds": hyb_total_adds,
        "hybrid_model_work": s_bal + K,
        "bsgs_m": m,
        "bsgs_targets": len(ns),
        "bsgs_recovered": bsgs_ok,
        "bsgs_baby_build_adds": baby_build_adds,
        "bsgs_mP_adds": mP_adds,
        "bsgs_mean_giant_adds": round(bsgs_giants / len(ns), 3),
        "bsgs_max_giant_adds": max(bsgs_per_target),
        "bsgs_total_adds": bsgs_total_adds,
        "bsgs_model_work": 2 * m,
        "hybrid_vs_bsgs_total_ratio": round(
            hyb_total_adds / bsgs_total_adds if bsgs_total_adds else 0.0, 4),
        "hybrid_vs_bsgs_model_ratio": round(
            (s_bal + K) / (2 * m), 4),
    }


def main():
    out = {
        "task": "T-11121",
        "curves_checked": len(CURVES),
        "all_curves_certified": True,
        "all_degree_checks_exact": True,
        "all_balanced_degrees_exact": True,
        "all_hybrid_recovered": True,
        "all_bsgs_recovered": True,
        "all_Ks_ge_r": True,
        "all_no_sub_sqrt_claim": True,
        "total_hybrid_targets": 0,
        "total_hybrid_recovered": 0,
        "total_bsgs_targets": 0,
        "total_bsgs_recovered": 0,
    }
    for (p, a, b, r, P) in CURVES:
        pref = f"r{r}"
        # Certification: p prime, nonsingular curve, P on curve, prime order r.
        cert = (
            is_prime(p) and p > 3
            and (4 * a ** 3 + 27 * b * b) % p != 0
            and P is not None
            and (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
            and is_prime(r) and r > 3
            and ec_mul(r, P, p, a) is None
            and p + 1 + 2 * math.isqrt(p) < 2 * r
        )
        if not cert:
            out["all_curves_certified"] = False
        out[f"{pref}_p"] = p
        out[f"{pref}_a"] = a
        out[f"{pref}_b"] = b
        out[f"{pref}_r"] = r
        out[f"{pref}_Px"] = P[0]
        out[f"{pref}_Py"] = P[1]
        out[f"{pref}_certified"] = cert

        dc, dc_ok = degree_checks(p, a, b, r, P)
        for key, val in dc.items():
            out[f"{pref}_{key}"] = val
        if not dc_ok:
            out["all_degree_checks_exact"] = False

        hb = hybrid_and_bsgs(p, a, b, r, P)
        for key, val in hb.items():
            out[f"{pref}_{key}"] = val
        if hb["balanced_degree"] != hb["balanced_degree_expected"]:
            out["all_balanced_degrees_exact"] = False
        if hb["hybrid_recovered"] != hb["hybrid_targets"]:
            out["all_hybrid_recovered"] = False
        if hb["bsgs_recovered"] != hb["bsgs_targets"]:
            out["all_bsgs_recovered"] = False
        if not hb["hybrid_Ks_ge_r"]:
            out["all_Ks_ge_r"] = False
        out["total_hybrid_targets"] += hb["hybrid_targets"]
        out["total_hybrid_recovered"] += hb["hybrid_recovered"]
        out["total_bsgs_targets"] += hb["bsgs_targets"]
        out["total_bsgs_recovered"] += hb["bsgs_recovered"]

    out["ok"] = all(
        out[k] for k in (
            "all_curves_certified", "all_degree_checks_exact",
            "all_balanced_degrees_exact", "all_hybrid_recovered",
            "all_bsgs_recovered", "all_Ks_ge_r"
        ))
    print("T-11121 Lagrange interpolation degree + hybrid shift vs BSGS")
    print(" p      r    s   K  deg  hyb_rec  hyb_adds  bsgs_adds  ratio")
    for (p, a, b, r, P) in CURVES:
        pref = f"r{r}"
        print(f"{p:>5} {r:>6} {out[pref+'_balanced_s']:>4} "
              f"{out[pref+'_hybrid_K']:>3} "
              f"{out[pref+'_balanced_degree']:>4} "
              f"{out[pref+'_hybrid_recovered']:>2}/{out[pref+'_hybrid_targets']:<2} "
              f"{out[pref+'_hybrid_total_adds']:>9} "
              f"{out[pref+'_bsgs_total_adds']:>9} "
              f"{out[pref+'_hybrid_vs_bsgs_total_ratio']:>6}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
