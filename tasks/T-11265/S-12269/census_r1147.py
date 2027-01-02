#!/usr/bin/env python3
"""Deterministic pure-stdlib factor-base census for ECDLP.R1147.H3.

For four explicit prime-order curves E/F_p : y^2 = x^3 + x + b with
(p, b, r) in {(509,17,503), (701,12,733), (907,1,947), (1103,26,1091)},
certify the exact point count/order, a generator P, and inversion symmetry.
Census low-x factor bases for alpha in {1/4, 1/2} and M=100 matched
SHA-256-seeded inversion-symmetric controls per curve/alpha cell.

For every subset S of Z/rZ (s = |S|), compute exact additive energy E(S),
ordered representation counts, sumset support size, nontrivial Cayley
spectral radius via a Bluestein DFT (using iterative radix-2 FFT), Parseval
relative errors, and check the wave inequalities:

  H1: s^4 <= r*E,  s^4 <= |S+S|*E,  E <= s^3
  H2: lambda^2 * (r-1) >= s*(r-s)
  H3: r*(r-1)*E >= (r-1)*s^4 + s^2*(r-s)^2

No ECDLP security, hardness, or sub-square-root claim is made: H1-H3 are
universal finite-group inequalities and this is a finite empirical census.
"""

import cmath
import hashlib
import json
import math

CURVES = [
    (509, 17, 503),
    (701, 12, 733),
    (907, 1, 947),
    (1103, 26, 1091),
]
ALPHAS = [("1/4", 1, 4), ("1/2", 1, 2)]
M_CONTROLS = 100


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


# ------------------------- elliptic curve arithmetic -------------------------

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
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def point_count_affine(p, a, b):
    """Exact #E(F_p) = 1 + sum_x (1 + chi(x^3+ax+b))."""
    total = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, exp, p) == 1:
            total += 2
    return total


def find_generator(p, a, b, r):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            y = 0
        else:
            if pow(rhs, (p - 1) // 2, p) != 1:
                continue
            # p is small in this census; search directly for a square root.
            y = next(t for t in range(p) if (t * t) % p == rhs)
        P = (x, y)
        if ec_mul(r, P, a, p) is None and P is not None:
            # Verify the full cyclic table has r distinct points.
            seen = set()
            cur = None
            for _ in range(r):
                if cur in seen:
                    return None, None
                seen.add(cur)
                cur = ec_add(cur, P, a, p)
            if cur is None and len(seen) == r:
                return P, seen
    return None, None


def build_log_table(p, a, b, r, P):
    """Return points[n] = [n]P for n=0..r-1 and certify order r."""
    points = []
    cur = None
    for _ in range(r):
        points.append(cur)
        cur = ec_add(cur, P, a, p)
    return points, (cur is None)


def low_x_factor_base(p, points, r, alpha_num, alpha_den):
    """S = {n in Z/rZ : [n]P has x < floor(alpha*p)}; 0 (point at infinity)
    has no x-coordinate and is excluded."""
    threshold = (alpha_num * p) // alpha_den
    S = [n for n in range(1, r) if points[n][0] < threshold]
    return S, threshold


def is_inversion_symmetric(S, r):
    T = set(S)
    return all(((-n) % r) in T for n in S)


# ------------------------- SHA-256 matched controls -------------------------

def sha256_control(r, s, p, b, alpha_label, index):
    """Matched inversion-symmetric subset of size s generated from SHA-256."""
    assert s % 2 == 0
    half = (r - 1) // 2
    need = s // 2
    label = "ECDLP-R1147-H3|%d|%d|%d|%s|%d" % (p, b, r, alpha_label, index)
    seed = hashlib.sha256(label.encode("ascii")).digest()
    chosen = set()
    ctr = 0
    while len(chosen) < need:
        block = hashlib.sha256(seed + ctr.to_bytes(8, "big")).digest()
        ctr += 1
        for off in range(0, 32, 8):
            if len(chosen) >= need:
                break
            v = int.from_bytes(block[off:off + 8], "big")
            chosen.add(1 + (v % half))
    ks = sorted(chosen)
    return sorted(ks + [r - k for k in ks])


# ------------------------- radix-2 FFT / Bluestein DFT -------------------------

def build_fft_plan(n):
    bits = n.bit_length() - 1
    bitrev = [0] * n
    for i in range(1, n):
        bitrev[i] = (bitrev[i >> 1] >> 1) | ((i & 1) << (bits - 1))
    roots_fwd = []
    roots_inv = []
    length = 2
    while length <= n:
        half = length >> 1
        ang = 2.0 * math.pi / length
        wf = complex(math.cos(ang), math.sin(ang))
        wi = complex(math.cos(ang), -math.sin(ang))
        rf = [1 + 0j] * half
        ri = [1 + 0j] * half
        for j in range(1, half):
            rf[j] = rf[j - 1] * wf
            ri[j] = ri[j - 1] * wi
        roots_fwd.append(rf)
        roots_inv.append(ri)
        length <<= 1
    return bitrev, roots_fwd, roots_inv


def fft_inplace(a, plan, invert=False):
    n = len(a)
    bitrev, roots_fwd, roots_inv = plan
    for i in range(n):
        j = bitrev[i]
        if i < j:
            a[i], a[j] = a[j], a[i]
    roots = roots_inv if invert else roots_fwd
    length = 2
    for stage in roots:
        half = length >> 1
        for base in range(0, n, length):
            for k in range(half):
                u = a[base + k]
                v = a[base + k + half] * stage[k]
                a[base + k] = u + v
                a[base + k + half] = u - v
        length <<= 1
    if invert:
        inv_n = 1.0 / n
        for i in range(n):
            a[i] *= inv_n


def build_bluestein(r, n_fft, plan):
    """Precompute chirp arrays and FFT of Bluestein kernel for odd prime r."""
    inv2 = (r + 1) // 2
    root = cmath.exp(-2j * math.pi / r)
    chirp_pos = [root ** ((inv2 * j * j) % r) for j in range(r)]
    B = [0j] * n_fft
    for t in range(r):
        v = root ** ((-inv2 * t * t) % r)
        B[t] = v
        if t > 0:
            B[n_fft - t] = v
    fft_inplace(B, plan, invert=False)
    return chirp_pos, B


def dft_norms2_bluestein(S, r, n_fft, plan, chirp_pos, B_fft):
    """Return |hat(m)|^2 for m=0..r-1 via Bluestein FFT."""
    A = [0j] * n_fft
    for a in S:
        A[a] = chirp_pos[a]
    fft_inplace(A, plan, invert=False)
    for i in range(n_fft):
        A[i] *= B_fft[i]
    fft_inplace(A, plan, invert=True)
    return [A[k].real * A[k].real + A[k].imag * A[k].imag for k in range(r)]


# ------------------------- exact additive combinatorics -------------------------

def exact_representations_bigint(S, r):
    """Exact cyclic ordered representation counts by integer convolution.

    Encode the indicator of S as a base-2^k integer with digit positions k*a.
    Since every convolution coefficient is at most s < 2^k, squaring the
    integer yields the exact linear convolution digits with no carries.
    Folding indices u and u+r gives the cyclic counts in Z/rZ.
    """
    s = len(S)
    kbits = s.bit_length() + 1
    P = 0
    for a in S:
        P |= 1 << (kbits * a)
    P2 = P * P
    mask = (1 << kbits) - 1
    coeff = [0] * (2 * r - 1)
    cur = P2
    for u in range(2 * r - 1):
        coeff[u] = cur & mask
        cur >>= kbits
    rep = [0] * r
    for u in range(r):
        c = coeff[u]
        if u + r <= 2 * r - 2:
            c += coeff[u + r]
        rep[u] = c
    return rep, 0.0


def exact_representations_direct(S, r):
    rep = [0] * r
    for a in S:
        for b in S:
            u = a + b
            if u >= r:
                u -= r
            rep[u] += 1
    return rep


def subset_metrics(S, r, n_fft, plan, chirp_pos, B_fft, do_direct=False):
    s = len(S)
    rep, max_resid = exact_representations_bigint(S, r)
    energy = sum(c * c for c in rep)
    support = sum(1 for c in rep if c > 0)
    rep_min = min(rep)
    rep_max = max(rep)
    direct_ok = True
    if do_direct:
        rep_d = exact_representations_direct(S, r)
        direct_ok = (rep_d == rep)
        if not direct_ok:
            energy = sum(c * c for c in rep_d)
            support = sum(1 for c in rep_d if c > 0)
            rep_min = min(rep_d)
            rep_max = max(rep_d)

    norms2 = dft_norms2_bluestein(S, r, n_fft, plan, chirp_pos, B_fft)
    total2 = sum(norms2)
    nontriv2 = sum(norms2[1:])
    fourth = sum(v * v for v in norms2)
    lam_sq = max(norms2[1:]) if r > 1 else 0.0

    denom2 = r * s
    rel_second = abs(total2 - denom2) / denom2 if denom2 else 0.0
    denom2n = s * (r - s)
    rel_nontriv2 = abs(nontriv2 - denom2n) / denom2n if denom2n else 0.0
    denom4 = r * energy
    rel_fourth = abs(fourth - denom4) / denom4 if denom4 else 0.0

    s4 = s ** 4
    # Wave inequalities (integer-exact except the floating spectral check).
    h1_energy_ok = (s4 <= r * energy)
    h1_support_ok = (s4 <= support * energy)
    h1_upper_ok = (energy <= s ** 3)
    h2_lhs = lam_sq * (r - 1)
    h2_rhs = s * (r - s)
    h2_tol = 1e-7 * (1.0 + abs(h2_lhs) + abs(h2_rhs))
    h2_ok = (h2_lhs + h2_tol >= h2_rhs)
    h3_lhs = r * (r - 1) * energy
    h3_rhs = (r - 1) * s4 + s * s * (r - s) ** 2
    h3_ok = (h3_lhs >= h3_rhs)

    return {
        "s": s,
        "energy": energy,
        "support": support,
        "rep_min": rep_min,
        "rep_max": rep_max,
        "lambda_sq": lam_sq,
        "lambda": math.sqrt(lam_sq) if lam_sq > 0 else 0.0,
        "rel_second": rel_second,
        "rel_nontriv_second": rel_nontriv2,
        "rel_fourth": rel_fourth,
        "max_fft_resid": max_resid,
        "h1_energy_ok": h1_energy_ok,
        "h1_support_ok": h1_support_ok,
        "h1_upper_ok": h1_upper_ok,
        "h2_ok": h2_ok,
        "h3_ok": h3_ok,
        "h3_slack": h3_lhs - h3_rhs,
        "h2_slack": h2_lhs - h2_rhs,
        "direct_ok": direct_ok,
        "direct_checked": do_direct,
    }


def main():
    curves_certified = 0
    curves_prime_order = 0
    disc_checks = 0
    generator_checks = 0
    inversion_base_ok = 0
    inversion_controls_ok = 0
    factor_bases = 0
    controls = 0
    total_subsets = 0
    direct_crosschecks = 0
    direct_mismatches = 0
    max_fft_resid = 0.0
    max_rel_second = 0.0
    max_rel_nontriv = 0.0
    max_rel_fourth = 0.0
    max_lambda_sq = 0.0
    max_lambda = 0.0
    counts = {
        "h1_energy_checks": 0,
        "h1_support_checks": 0,
        "h1_upper_checks": 0,
        "h2_checks": 0,
        "h3_checks": 0,
    }
    violations = {
        "h1_energy": 0,
        "h1_support": 0,
        "h1_upper": 0,
        "h2_spectral": 0,
        "h3_collapse": 0,
        "parseval_consistency": 0,
        "direct_energy": 0,
    }

    for (p, b, r) in CURVES:
        a = 1
        assert is_prime(p) and is_prime(r)
        disc = (4 * a * a * a + 27 * b * b) % p
        disc_ok = (disc != 0)
        disc_checks += int(disc_ok)
        order = point_count_affine(p, a, b)
        if order == r:
            curves_prime_order += 1
        P, _ = find_generator(p, a, b, r)
        assert P is not None
        points, order_ok = build_log_table(p, a, b, r, P)
        if order_ok and len(set(points)) == r:
            generator_checks += 1
        assert disc_ok and order == r and order_ok

        n_fft = 1
        while n_fft < 2 * r - 1:
            n_fft <<= 1
        plan = build_fft_plan(n_fft)
        chirp_pos, B_fft = build_bluestein(r, n_fft, plan)

        curve_certified = True
        for (alpha_label, anum, aden) in ALPHAS:
            S_base, threshold = low_x_factor_base(p, points, r, anum, aden)
            inv_ok = is_inversion_symmetric(S_base, r)
            if inv_ok:
                inversion_base_ok += 1
            else:
                curve_certified = False
            s = len(S_base)
            assert s % 2 == 0 and s > 0

            # Factor-base metrics with exact direct convolution cross-check.
            m = subset_metrics(S_base, r, n_fft, plan, chirp_pos, B_fft, do_direct=True)
            direct_crosschecks += 1
            if not m["direct_ok"]:
                direct_mismatches += 1
                violations["direct_energy"] += 1
            factor_bases += 1
            total_subsets += 1
            max_fft_resid = max(max_fft_resid, m["max_fft_resid"])
            max_rel_second = max(max_rel_second, m["rel_second"])
            max_rel_nontriv = max(max_rel_nontriv, m["rel_nontriv_second"])
            max_rel_fourth = max(max_rel_fourth, m["rel_fourth"])
            max_lambda_sq = max(max_lambda_sq, m["lambda_sq"])
            max_lambda = max(max_lambda, m["lambda"])
            counts["h1_energy_checks"] += 1
            counts["h1_support_checks"] += 1
            counts["h1_upper_checks"] += 1
            counts["h2_checks"] += 1
            counts["h3_checks"] += 1
            violations["h1_energy"] += int(not m["h1_energy_ok"])
            violations["h1_support"] += int(not m["h1_support_ok"])
            violations["h1_upper"] += int(not m["h1_upper_ok"])
            violations["h2_spectral"] += int(not m["h2_ok"])
            violations["h3_collapse"] += int(not m["h3_ok"])
            if max(m["rel_second"], m["rel_nontriv_second"], m["rel_fourth"]) > 1e-6:
                violations["parseval_consistency"] += 1

            cell_base = {
                "kind": "factor_base",
                "curve": "%d,%d,%d" % (p, b, r),
                "alpha": alpha_label,
                "threshold_x": threshold,
                "inversion_symmetric": inv_ok,
                "s": m["s"],
                "energy": m["energy"],
                "support": m["support"],
                "rep_min": m["rep_min"],
                "rep_max": m["rep_max"],
                "lambda_sq": round(m["lambda_sq"], 9),
                "lambda": round(m["lambda"], 9),
                "rel_err_second": m["rel_second"],
                "rel_err_nontriv_second": m["rel_nontriv_second"],
                "rel_err_fourth": m["rel_fourth"],
                "h1_energy_viol": int(not m["h1_energy_ok"]),
                "h1_support_viol": int(not m["h1_support_ok"]),
                "h1_upper_viol": int(not m["h1_upper_ok"]),
                "h2_spectral_viol": int(not m["h2_ok"]),
                "h3_collapse_viol": int(not m["h3_ok"]),
            }
            print("CELL_JSON: " + json.dumps(cell_base, sort_keys=True, separators=(",", ":")))

            # Matched SHA-256 inversion-symmetric controls.
            ctrl_energy_min = None
            ctrl_energy_max = None
            ctrl_lambda_min = None
            ctrl_lambda_max = None
            ctrl_support_min = None
            ctrl_support_max = None
            for ci in range(M_CONTROLS):
                S_ctrl = sha256_control(r, s, p, b, alpha_label, ci)
                if len(S_ctrl) != s or not is_inversion_symmetric(S_ctrl, r):
                    curve_certified = False
                else:
                    inversion_controls_ok += 1
                # Direct cross-check the first control in each cell.
                do_direct = (ci == 0)
                mc = subset_metrics(S_ctrl, r, n_fft, plan, chirp_pos, B_fft, do_direct=do_direct)
                if do_direct:
                    direct_crosschecks += 1
                    if not mc["direct_ok"]:
                        direct_mismatches += 1
                        violations["direct_energy"] += 1
                controls += 1
                total_subsets += 1
                max_fft_resid = max(max_fft_resid, mc["max_fft_resid"])
                max_rel_second = max(max_rel_second, mc["rel_second"])
                max_rel_nontriv = max(max_rel_nontriv, mc["rel_nontriv_second"])
                max_rel_fourth = max(max_rel_fourth, mc["rel_fourth"])
                max_lambda_sq = max(max_lambda_sq, mc["lambda_sq"])
                max_lambda = max(max_lambda, mc["lambda"])
                counts["h1_energy_checks"] += 1
                counts["h1_support_checks"] += 1
                counts["h1_upper_checks"] += 1
                counts["h2_checks"] += 1
                counts["h3_checks"] += 1
                violations["h1_energy"] += int(not mc["h1_energy_ok"])
                violations["h1_support"] += int(not mc["h1_support_ok"])
                violations["h1_upper"] += int(not mc["h1_upper_ok"])
                violations["h2_spectral"] += int(not mc["h2_ok"])
                violations["h3_collapse"] += int(not mc["h3_ok"])
                if max(mc["rel_second"], mc["rel_nontriv_second"], mc["rel_fourth"]) > 1e-6:
                    violations["parseval_consistency"] += 1
                ctrl_energy_min = mc["energy"] if ctrl_energy_min is None else min(ctrl_energy_min, mc["energy"])
                ctrl_energy_max = mc["energy"] if ctrl_energy_max is None else max(ctrl_energy_max, mc["energy"])
                ctrl_support_min = mc["support"] if ctrl_support_min is None else min(ctrl_support_min, mc["support"])
                ctrl_support_max = mc["support"] if ctrl_support_max is None else max(ctrl_support_max, mc["support"])
                ctrl_lambda_min = mc["lambda"] if ctrl_lambda_min is None else min(ctrl_lambda_min, mc["lambda"])
                ctrl_lambda_max = mc["lambda"] if ctrl_lambda_max is None else max(ctrl_lambda_max, mc["lambda"])

            cell_ctrl = {
                "kind": "controls_aggregate",
                "curve": "%d,%d,%d" % (p, b, r),
                "alpha": alpha_label,
                "controls": M_CONTROLS,
                "s": s,
                "energy_min": ctrl_energy_min,
                "energy_max": ctrl_energy_max,
                "support_min": ctrl_support_min,
                "support_max": ctrl_support_max,
                "lambda_min": round(ctrl_lambda_min, 9),
                "lambda_max": round(ctrl_lambda_max, 9),
            }
            print("CELL_JSON: " + json.dumps(cell_ctrl, sort_keys=True, separators=(",", ":")))

        if curve_certified:
            curves_certified += 1

    total_ineq_checks = sum(counts.values())
    total_ineq_viol = (violations["h1_energy"] + violations["h1_support"] +
                       violations["h1_upper"] + violations["h2_spectral"] +
                       violations["h3_collapse"])
    ok = (
        curves_certified == 4 and curves_prime_order == 4 and
        disc_checks == 4 and generator_checks == 4 and
        inversion_base_ok == 8 and inversion_controls_ok == 800 and
        factor_bases == 8 and controls == 800 and total_subsets == 808 and
        direct_crosschecks == 16 and direct_mismatches == 0 and
        total_ineq_viol == 0 and violations["parseval_consistency"] == 0 and
        max_fft_resid < 1e-6
    )

    result = {
        "ok": bool(ok),
        "curves_certified": curves_certified,
        "curves_prime_order": curves_prime_order,
        "discriminant_checks": disc_checks,
        "generator_order_checks": generator_checks,
        "inversion_symmetric_factor_bases": inversion_base_ok,
        "inversion_symmetric_controls": inversion_controls_ok,
        "factor_bases": factor_bases,
        "controls": controls,
        "total_subsets": total_subsets,
        "controls_per_cell": M_CONTROLS,
        "alpha_levels": len(ALPHAS),
        "direct_energy_crosschecks": direct_crosschecks,
        "direct_energy_mismatches": direct_mismatches,
        "max_exact_energy_residual": max_fft_resid,
        "max_parseval_second_rel_err": max_rel_second,
        "max_parseval_nontriv_second_rel_err": max_rel_nontriv,
        "max_parseval_fourth_rel_err": max_rel_fourth,
        "max_spectral_radius_sq": max_lambda_sq,
        "max_spectral_radius": max_lambda,
        "h1_energy_checks": counts["h1_energy_checks"],
        "h1_energy_violations": violations["h1_energy"],
        "h1_support_checks": counts["h1_support_checks"],
        "h1_support_violations": violations["h1_support"],
        "h1_upper_checks": counts["h1_upper_checks"],
        "h1_upper_violations": violations["h1_upper"],
        "h2_spectral_checks": counts["h2_checks"],
        "h2_spectral_violations": violations["h2_spectral"],
        "h3_collapse_checks": counts["h3_checks"],
        "h3_collapse_violations": violations["h3_collapse"],
        "total_inequality_checks": total_ineq_checks,
        "total_inequality_violations": total_ineq_viol,
        "parseval_consistency_violations": violations["parseval_consistency"],
        "total_violations": total_ineq_viol + violations["parseval_consistency"] + violations["direct_energy"],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
