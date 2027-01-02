#!/usr/bin/env python3
"""Deterministic Velu transfer work-accounting benchmark for T-10853.

Three inline instances E/F_p: y^2 = x^3 + x + b with p in [100000,200000],
ell in {2,3,5}, and #E(F_p) = ell * r with r prime:

  ell=2: p=100003, b=37, #E=100186=2*50093
  ell=3: p=100003, b=35, #E=100227=3*33409
  ell=5: p=100019, b=49, #E=100055=5*20011

For each instance the verifier:
  * certifies p prime, discriminant nonzero, exact Legendre point count N,
    r prime, generator P of order r, kernel generator T of order ell;
  * builds the Velu quotient E' and checks exact point count #E'=#E;
  * evaluates phi by the Velu kernel-sum formula on every point of E(F_p)
    (exhaustive, >=2000 points) and verifies phi lands on E', the kernel of
    phi is exactly <T> of size ell, and |image(phi)| = #E/ell;
  * samples homomorphism pairs phi(P+Q)=phi(P)+phi(Q);
  * for 20 deterministic target scalars k, runs counted BSGS on E and on E'
    and verifies exact discrete-log preservation;
  * compares direct BSGS additions with transfer additions including Velu
    evaluation cost (ell-1 additions per evaluated point; 2(ell-1) for
    evaluating both P and Q).

All output values are flat scalars. Final stdout line:
  ECDLP_RESULT_JSON: <flat scalar JSON>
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


def next_prime(n):
    while not is_prime(n):
        n += 1
    return n


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    raise ValueError("expected p == 3 mod 4")


def chi_table(p):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    return chi


def count_curve(p, a, b, chi):
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2 and y1 == y2:
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a):
    R = None
    for bit in bin(k)[2:]:
        if R is not None:
            R = ec_add(R, R, p, a)
        if bit == "1":
            R = P if R is None else ec_add(R, P, p, a)
    return R


class Counter:
    def __init__(self, p, a):
        self.p = p
        self.a = a
        self.n = 0

    def add(self, P, Q):
        self.n += 1
        return ec_add(P, Q, self.p, self.a)

    def mul(self, k, P):
        R = None
        for bit in bin(k)[2:]:
            if R is not None:
                R = self.add(R, R)
            if bit == "1":
                R = P if R is None else self.add(R, P)
        return R


def velu_coefficients(p, a, b, kernel_nonzero):
    t = 0
    w = 0
    for xq, yq in kernel_nonzero:
        tq = (3 * xq * xq + a) % p
        uq = (2 * yq * yq) % p
        t = (t + tq) % p
        w = (w + uq + xq * tq) % p
    ap = (a - 5 * t) % p
    bp = (b - 7 * w) % p
    return ap, bp


def velu_eval_counted(P, p, a, kernel_nonzero, kernelset, p_counter):
    """Velu kernel-sum evaluation; counts exactly (ell-1) group additions."""
    if P is None or P in kernelset:
        return None, 0
    sx, sy = P
    for Q in kernel_nonzero:
        R = p_counter.add(P, Q)
        sx = (sx + R[0] - Q[0]) % p
        sy = (sy + R[1] - Q[1]) % p
    return (sx, sy), p_counter.n


def velu_eval(P, p, a, kernel_nonzero, kernelset):
    if P is None or P in kernelset:
        return None
    sx, sy = P
    for Q in kernel_nonzero:
        R = ec_add(P, Q, p, a)
        sx = (sx + R[0] - Q[0]) % p
        sy = (sy + R[1] - Q[1]) % p
    return (sx, sy)


def bsgs_counted(G, H, p, a, r):
    """Standard BSGS over prime order r; counts every ec_add call."""
    cnt = Counter(p, a)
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
    factor = ec_neg(mG, p)
    gamma = H
    for i in range(m + 1):
        j = table.get(gamma)
        if j is not None:
            n = (i * m + j) % r
            if ec_mul(n, G, p, a) == H:
                return n, cnt.n
        gamma = cnt.add(gamma, factor)
    return None, cnt.n


# Inline certified instances: ell, p, a, b, N, r, P, T, ap, bp.
# ap, bp are recomputed from the kernel in the verifier and checked.
CURVES = [
    {
        "ell": 2, "p": 100003, "a": 1, "b": 37, "N": 100186, "r": 50093,
        "P": (12819, 38567), "T": (1586, 0),
        "ap": 70190, "bp": 23018,
    },
    {
        "ell": 3, "p": 100003, "a": 1, "b": 35, "N": 100227, "r": 33409,
        "P": (56353, 88214), "T": (68166, 81280),
        "ap": 75131, "bp": 95203,
    },
    {
        "ell": 5, "p": 100019, "a": 1, "b": 49, "N": 100055, "r": 20011,
        "P": (88758, 97854), "T": (27431, 57380),
        "ap": 66516, "bp": 5182,
    },
]


def main():
    chi_cache = {}
    out = {
        "task": "T-10853",
        "instances": len(CURVES),
        "all_curve_orders_match": True,
        "all_exhaustive_kernel_image": True,
        "all_homomorphism_samples": True,
        "all_log_preserved": True,
        "all_direct_bsgs_recovered": True,
        "all_quotient_bsgs_recovered": True,
        "all_overhead_exact_2ell_minus_2": True,
        "all_never_undercut": True,
        "all_velu_single_eval_cost_ell_minus_1": True,
        "all_kernel_exact": True,
        "all_image_size_matches": True,
        "all_certified": True,
        "targets_per_instance": 20,
        "exhaustive_points_checked": 0,
        "total_direct_bsgs_additions": 0,
        "total_transfer_bsgs_additions": 0,
        "total_velu_eval_additions": 0,
        "max_abs_overhead_error": 0,
    }
    for cur in CURVES:
        ell = cur["ell"]
        p = cur["p"]
        a = cur["a"]
        b = cur["b"]
        N = cur["N"]
        r = cur["r"]
        P = cur["P"]
        T = cur["T"]
        pref = f"ell{ell}"
        # Certification.
        disk = (4 * pow(a, 3, p) + 27 * (b * b % p)) % p
        assert is_prime(p) and p > 3 and disk != 0
        assert is_prime(r) and r > 3 and ell * r == N
        if p not in chi_cache:
            chi_cache[p] = chi_table(p)
        chi = chi_cache[p]
        N_actual = count_curve(p, a, b, chi)
        assert N_actual == N
        # Points P and T on curve and exact orders.
        for X, Y in (P, T):
            assert (Y * Y - (X * X % p * X + a * X + b)) % p == 0
        assert P is not None and ec_mul(r, P, p, a) is None
        assert ec_mul(ell, T, p, a) is None and T is not None
        kernel_nonzero = [ec_mul(i, T, p, a) for i in range(1, ell)]
        assert len(set(kernel_nonzero)) == ell - 1
        assert all(Q is not None for Q in kernel_nonzero)
        kernelset = set(kernel_nonzero)
        assert len(kernelset) == ell - 1
        ap, bp = velu_coefficients(p, a, b, kernel_nonzero)
        assert ap == cur["ap"] and bp == cur["bp"]
        assert (4 * ap ** 3 + 27 * bp * bp) % p != 0
        Np = count_curve(p, ap, bp, chi)
        if Np != N:
            out["all_curve_orders_match"] = False
        out[f"{pref}_p"] = p
        out[f"{pref}_b"] = b
        out[f"{pref}_N"] = N
        out[f"{pref}_r"] = r
        out[f"{pref}_N_prime"] = Np
        out[f"{pref}_order_match"] = (Np == N)
        out[f"{pref}_Px"] = P[0]
        out[f"{pref}_Py"] = P[1]
        out[f"{pref}_Tx"] = T[0]
        out[f"{pref}_Ty"] = T[1]
        out[f"{pref}_ap"] = ap
        out[f"{pref}_bp"] = bp
        out[f"{pref}_disc"] = disk

        # Exhaustive Velu map over all F_p points (affine + infinity).
        kernel_preimages = 0
        image = {None}
        affine_points = []
        for x in range(p):
            rhs = (x * x % p * x + a * x + b) % p
            y = sqrt_mod(rhs, p)
            if y is None:
                continue
            pts_here = [(x, y)]
            if y != 0:
                pts_here.append((x, (-y) % p))
            for pt in pts_here:
                affine_points.append(pt)
                img = velu_eval(pt, p, a, kernel_nonzero, kernelset)
                if img is None:
                    kernel_preimages += 1
                else:
                    Yx, Yy = img
                    if (Yy * Yy - (Yx * Yx % p * Yx + ap * Yx + bp)) % p != 0:
                        out["all_exhaustive_kernel_image"] = False
                    image.add(img)
        # Check O maps to O and add to kernel preimage count.
        kernel_preimages += 1
        out[f"{pref}_exhaustive_points"] = len(affine_points) + 1
        out[f"{pref}_kernel_preimages"] = kernel_preimages
        out[f"{pref}_kernel_size_expected"] = ell
        out[f"{pref}_image_size"] = len(image)
        out[f"{pref}_image_size_expected"] = N // ell
        if kernel_preimages != ell:
            out["all_kernel_exact"] = False
        if len(image) != N // ell:
            out["all_image_size_matches"] = False
        if (len(affine_points) + 1 != N or kernel_preimages != ell
                or len(image) != N // ell):
            out["all_exhaustive_kernel_image"] = False
        out["exhaustive_points_checked"] += len(affine_points) + 1

        # Deterministic homomorphism sample check phi(P+Q)=phi(P)+phi(Q).
        rng_h = random.Random(108530 + 100 * ell + p)
        hom_ok = True
        for _ in range(100):
            P1 = affine_points[rng_h.randrange(len(affine_points))]
            P2 = affine_points[rng_h.randrange(len(affine_points))]
            lhs = velu_eval(ec_add(P1, P2, p, a), p, a, kernel_nonzero,
                            kernelset)
            img1 = velu_eval(P1, p, a, kernel_nonzero, kernelset)
            img2 = velu_eval(P2, p, a, kernel_nonzero, kernelset)
            rhs_sum = ec_add(img1, img2, p, ap)
            if lhs != rhs_sum:
                hom_ok = False
                break
        out[f"{pref}_homomorphism_100pairs"] = hom_ok
        if not hom_ok:
            out["all_homomorphism_samples"] = False

        # 20 deterministic k values (edge + seeded random).
        rng_k = random.Random(108531 + 100 * ell + p)
        kvals = [1, r - 1, 2, r - 2, r // 2]
        while len(kvals) < 20:
            k = rng_k.randrange(1, r)
            if k not in kvals:
                kvals.append(k)
        kvals = kvals[:20]
        phiP = velu_eval(P, p, a, kernel_nonzero, kernelset)

        direct_total = 0
        quotient_total = 0
        eval_total = 0
        recovered_direct = 0
        recovered_quotient = 0
        log_preserved = 0
        exact_overhead = 0
        # Per target accounting.
        for k in kvals:
            Q = ec_mul(k, P, p, a)
            # Direct BSGS on E.
            n_dir, dir_ops = bsgs_counted(P, Q, p, a, r)
            if n_dir == k:
                recovered_direct += 1
            # Transfer: Velu evaluation on P and Q (counted) then BSGS on E'.
            cp = Counter(p, a)
            phiP_counted, opP = velu_eval_counted(
                P, p, a, kernel_nonzero, kernelset, cp)
            cq = Counter(p, a)
            phiQ_counted, opQ = velu_eval_counted(
                Q, p, a, kernel_nonzero, kernelset, cq)
            if opP != ell - 1 or opQ != ell - 1:
                out["all_velu_single_eval_cost_ell_minus_1"] = False
            eval_ops = opP + opQ
            n_tr, tr_bsgs_ops = bsgs_counted(
                phiP_counted, phiQ_counted, p, ap, r)
            if n_tr == k:
                recovered_quotient += 1
            if n_tr == n_dir == k:
                log_preserved += 1
            direct_total += dir_ops
            quotient_total += tr_bsgs_ops
            eval_total += eval_ops
            overhead = (tr_bsgs_ops + eval_ops) - dir_ops
            err = abs(overhead - 2 * (ell - 1))
            if err > out["max_abs_overhead_error"]:
                out["max_abs_overhead_error"] = err
            if overhead == 2 * (ell - 1):
                exact_overhead += 1
            if tr_bsgs_ops + eval_ops < dir_ops:
                out["all_never_undercut"] = False
            # Accumulate global transfer count as quotient BSGS + eval cost.
            total_tr_i = tr_bsgs_ops + eval_ops
            out["total_transfer_bsgs_additions"] += total_tr_i
            out["total_direct_bsgs_additions"] += dir_ops
            out["total_velu_eval_additions"] += eval_ops
        out[f"{pref}_targets"] = len(kvals)
        out[f"{pref}_direct_recovered"] = recovered_direct
        out[f"{pref}_quotient_recovered"] = recovered_quotient
        out[f"{pref}_log_preserved"] = log_preserved
        out[f"{pref}_overhead_exact_count"] = exact_overhead
        out[f"{pref}_expected_overhead_per_target"] = 2 * (ell - 1)
        out[f"{pref}_direct_bsgs_additions"] = direct_total
        out[f"{pref}_quotient_bsgs_additions"] = quotient_total
        out[f"{pref}_velu_eval_additions"] = eval_total
        out[f"{pref}_transfer_total_additions"] = quotient_total + eval_total
        out[f"{pref}_mean_direct_bsgs_additions"] = round(
            direct_total / len(kvals), 3)
        out[f"{pref}_mean_transfer_additions"] = round(
            (quotient_total + eval_total) / len(kvals), 3)
        out[f"{pref}_mean_overhead"] = round(
            ((quotient_total + eval_total) - direct_total) / len(kvals), 6)
        if recovered_direct != len(kvals):
            out["all_direct_bsgs_recovered"] = False
        if recovered_quotient != len(kvals):
            out["all_quotient_bsgs_recovered"] = False
        if log_preserved != len(kvals):
            out["all_log_preserved"] = False
        if exact_overhead != len(kvals):
            out["all_overhead_exact_2ell_minus_2"] = False
        out[f"{pref}_ok"] = (Np == N and kernel_preimages == ell
                             and len(image) == N // ell and hom_ok
                             and recovered_direct == len(kvals)
                             and recovered_quotient == len(kvals)
                             and exact_overhead == len(kvals))

    # Overall ok.
    out["ok"] = all(v for k, v in out.items()
                    if k.startswith("all_") and isinstance(v, bool))
    out["ok"] = out["ok"] and all(out[f"ell{c['ell']}_ok"] for c in CURVES)
    # Printing human-readable summary table first.
    print("Velu transfer work accounting at larger prime-order subgroups")
    print("ell        p      b          N      r  #E'=#E  |ker|  |im|  "
          "targets  rec  overhead  mean_direct  mean_transfer")
    for cur in CURVES:
        ell = cur["ell"]
        pref = f"ell{ell}"
        print(f"{ell:>3} {out[pref+'_p']:>8} {out[pref+'_b']:>6} "
              f"{out[pref+'_N']:>10} {out[pref+'_r']:>7} "
              f"{str(out[pref+'_order_match']):>7} "
              f"{out[pref+'_kernel_preimages']:>6} "
              f"{out[pref+'_image_size']:>6} "
              f"{out[pref+'_targets']:>8} "
              f"{out[pref+'_log_preserved']:>4} "
              f"{out[pref+'_expected_overhead_per_target']:>8} "
              f"{out[pref+'_mean_direct_bsgs_additions']:>11} "
              f"{out[pref+'_mean_transfer_additions']:>13}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
