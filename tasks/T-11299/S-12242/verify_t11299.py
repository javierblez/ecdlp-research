#!/usr/bin/env python3
"""Deterministic pure-stdlib GLV-lattice relation experiment for T-11299.

For five certified prime-order j=0 CM curves E_b/F_p: y^2=x^3+b with
p=2^k-c, p=1 mod 3, a=0, b!=0, prime r, endomorphism phi(x,y)=(beta*x,y)
(beta^2+beta+1=0 mod p, phi(P)=[lambda]P, lambda^2+lambda+1=0 mod r),
k in {16,24,32,40,48}:

  * Construct the 2D relation lattice L = {(a,b) : a+b*lambda = 0 mod r}
    with basis [(r,0), (-lambda mod r, 1)] and reduce it by exact 2D Gauss
    /LLL reduction (delta=3/4, size-reduced, Lovasz checked).
  * For each deterministic synthetic scalar n in [1,r-1], form Q=[n]P and
    use Babai nearest-plane rounding in the reduced basis to find the coset
    representative (a,b) satisfying a+b*lambda = n mod r with
    |a|,|b|=O(sqrt(r)).
  * Verify [a]P + [b]phi(P) = Q on the actual curve using a=0 group law and
    explicit pseudo-Mersenne reduction p=2^k-c.

NOTE (honest scope): a+b*lambda = n mod r requires the scalar n as input to
define the coset; this experiment measures GLV scalar decomposition and
relation verification, not recovery of an unknown discrete log from Q alone
(for unknown n, locating a short coset representative is equivalent to the
GLV/lattice ECDLP search problem).  Metrics compare measured decomposition
work against sqrt(r) and the calibrated sqrt(6) Pollard-rho baseline
sqrt(pi*r/6) for scale only; they are not an ECDLP attack speedup claim.

Final stdout line: flat timing-free scalar ECDLP_RESULT_JSON with ok:true.
"""
import hashlib
import json
import math

TRIALS = 100
CURVES = [
    # k, c, p, b, r, P, beta, lambda
    (16, 15, 65521, 17, 65353, (1, 1086), 16673, 64181),
    (24, 3, 16777213, 7, 16770451, (6, 7827705), 5097910, 14401602),
    (32, 315, 4294966981, 13, 4294939651, (2, 213086585), 3097197480, 2626719654),
    (40, 789, 1099511626987, 11, 1099509643963,
     (3, 263841980912), 960335059614, 1028319576708),
    (48, 513, 281474976710143, 5, 281474965731367,
     (3, 73005128539905), 250391575663873, 169928142579125),
]


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pm_reduce(x, k, c, p):
    mask = (1 << k) - 1
    while x >= p:
        high = x >> k
        if high == 0:
            x -= p
        else:
            x = (x & mask) + high * c
    return x


def fmul(x, y, k, c, p):
    return pm_reduce(x * y, k, c, p)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, k, c, p):
    if P is None:
        return Q, 0
    if Q is None:
        return P, 0
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None, 1
        # a = 0 curve: doubling numerator is 3*x1^2
        num = pm_reduce(3 * fmul(x1, x1, k, c, p), k, c, p)
        den = pm_reduce(2 * y1, k, c, p)
        lam = fmul(num, pow(den, p - 2, p), k, c, p)
    else:
        num = (y2 - y1) % p
        den = (x2 - x1) % p
        lam = fmul(num, pow(den, p - 2, p), k, c, p)
    x3 = (fmul(lam, lam, k, c, p) - x1 - x2) % p
    y3 = (fmul(lam, (x1 - x3) % p, k, c, p) - y1) % p
    return (x3, y3), 1


def ec_mul_counted(scalar, P, k, c, p):
    R = None
    A = P
    ops = 0
    s = scalar
    while s > 0:
        if s & 1:
            R, cadd = ec_add(R, A, k, c, p)
            ops += cadd
        s >>= 1
        if s:
            A, cadd = ec_add(A, A, k, c, p)
            ops += cadd
    return R, ops


def ec_mul_signed(scalar, P, k, c, p):
    if scalar < 0:
        R, ops = ec_mul_counted(-scalar, P, k, c, p)
        return ec_neg(R, p), ops
    return ec_mul_counted(scalar, P, k, c, p)


def nearest_div(num, den):
    if den < 0:
        num, den = -num, -den
    if num >= 0:
        return (num + den // 2) // den
    return -((-num + den // 2) // den)


def gauss_reduce(B):
    u = B[0][:]
    v = B[1][:]
    ops = 0
    while True:
        nu = u[0] * u[0] + u[1] * u[1]
        nv = v[0] * v[0] + v[1] * v[1]
        if nv < nu:
            u, v = v, u
            nu, nv = nv, nu
            ops += 1
        dot = u[0] * v[0] + u[1] * v[1]
        q = nearest_div(dot, nu)
        if q == 0:
            break
        v = [v[0] - q * u[0], v[1] - q * u[1]]
        ops += 1
    return u, v, ops


def verify_reduced(u, v, r, lam, delta_num=3, delta_den=4):
    nu = u[0] * u[0] + u[1] * u[1]
    nv = v[0] * v[0] + v[1] * v[1]
    dot = u[0] * v[0] + u[1] * v[1]
    det = u[0] * v[1] - v[0] * u[1]
    size_ok = 2 * abs(dot) <= nu
    lovasz_ok = nv >= nu  # Gauss-reduced => mu<=1/2, ||v||>=||u||
    det_ok = abs(det) == r
    lat_ok = all((row[0] + row[1] * lam) % r == 0 for row in (u, v))
    return bool(size_ok and lovasz_ok and det_ok and lat_ok), nu, nv, dot


def babai_decompose(n, u, v, r, lam):
    det = u[0] * v[1] - v[0] * u[1]
    qa = nearest_div(n * v[1], det)
    qb = nearest_div(-n * u[1], det)
    lx = qa * u[0] + qb * v[0]
    ly = qa * u[1] + qb * v[1]
    a = n - lx
    b = -ly
    return a, b


def det_hash(tag, mod):
    h = int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big")
    return h % mod


def main():
    out = {
        "task": "T-11299",
        "deterministic": True,
        "trials_per_size": TRIALS,
        "sizes_tested": len(CURVES),
        "sizes_csv": ",".join(str(c[0]) for c in CURVES),
        "curves_certified": 0,
        "all_curves_certified": True,
        "total_trials": 0,
        "total_successes": 0,
        "success_probability": 0.0,
        "total_lattice_ops": 0,
        "total_relation_verify_group_ops": 0,
        "total_work_ops": 0,
        "work_factor": 0.0,
        "sqrt_r_ratio": 0.0,
        "calibrated_sqrt6_rho_ratio": 0.0,
        "calibrated_sqrt6_rho_baseline_mean": 0.0,
        "max_abs_a_over_sqrt_r": 0.0,
        "max_abs_b_over_sqrt_r": 0.0,
        "all_lll_reduced": True,
        "all_relation_checks": True,
        "scoped_note": "known-n GLV decomposition; not unknown-n ECDLP solving",
        "violations": 0,
    }
    ratio_sqrt_r_accum = 0.0
    ratio_rho6_accum = 0.0
    rho6_sum = 0.0
    for (k, c, p, b, r, P, beta, lam) in CURVES:
        pref = f"k{k}"
        # Curve and endomorphism certification.
        pseudo_ok = (p + c == 1 << k)
        p_prime = is_prime(p)
        r_prime = is_prime(r)
        p_mod3 = (p % 3 == 1)
        b_ok = (b % p != 0)
        disc_ok = ((27 * b * b) % p != 0)
        P_on = ((P[1] * P[1] - (P[0] ** 3 + b)) % p == 0)
        rP, _ = ec_mul_counted(r, P, k, c, p)
        order_ok = (rP is None)
        hasse_r = abs(p + 1 - r) <= 2 * math.isqrt(p) + 2
        unique_ok = (r > 4 * math.isqrt(p) + 4)
        beta_ok = ((beta * beta + beta + 1) % p == 0)
        lam_ok = ((lam * lam + lam + 1) % r == 0)
        phiP = (fmul(beta, P[0], k, c, p), P[1])
        lamP, _ = ec_mul_counted(lam, P, k, c, p)
        phi_ok = (phiP == lamP)
        cert = bool(pseudo_ok and p_prime and r_prime and p_mod3 and b_ok
                    and disc_ok and P_on and order_ok and hasse_r and
                    unique_ok and beta_ok and lam_ok and phi_ok)
        if cert:
            out["curves_certified"] += 1
        else:
            out["all_curves_certified"] = False
            out["violations"] += 1
        # Raw lattice basis uses r and lambda (from phi eigenvalue on F_p curve).
        B = [[r, 0], [(-lam) % r, 1]]
        u, v, _ = gauss_reduce(B)
        lll_ok, nu, nv, dot = verify_reduced(u, v, r, lam)
        if not lll_ok:
            out["all_lll_reduced"] = False
            out["violations"] += 1
        successes = 0
        size_lattice_ops = 0
        size_verify_ops = 0
        size_conv_ratio_sqrt = 0.0
        size_conv_ratio_rho6 = 0.0
        max_a_ratio = 0.0
        max_b_ratio = 0.0
        for t in range(TRIALS):
            n = 1 + det_hash(f"T-11299|k={k}|trial={t}", r - 1)
            Q, q_ops = ec_mul_counted(n, P, k, c, p)
            # Re-run Gauss reduction per trial and count ops (same basis).
            ur, vr, gops = gauss_reduce(B)
            a, bb = babai_decompose(n, ur, vr, r, lam)
            decomp_ok = ((a + bb * lam - n) % r == 0)
            # Verify [a]P + [bb]phi(P) == Q via a=0 group law / PM reduction.
            aP, ops_a = ec_mul_signed(a, P, k, c, p)
            bphiP, ops_b = ec_mul_signed(bb, phiP, k, c, p)
            sumP, ops_sum = ec_add(aP, bphiP, k, c, p)
            verify_ops = ops_a + ops_b + ops_sum
            rel_ok = (sumP == Q and decomp_ok)
            # Count one Babai rounding/decomposition op unit plus Gauss updates.
            lattice_ops = gops + 1
            work_ops = lattice_ops + verify_ops
            if rel_ok:
                successes += 1
            else:
                out["all_relation_checks"] = False
                out["violations"] += 1
            size_lattice_ops += lattice_ops
            size_verify_ops += verify_ops
            sqrt_r = math.sqrt(r)
            rho6 = math.sqrt(math.pi * r / 6.0)
            wf = float(work_ops)
            size_conv_ratio_sqrt += wf / sqrt_r
            size_conv_ratio_rho6 += wf / rho6
            ratio_sqrt_r_accum += wf / sqrt_r
            ratio_rho6_accum += wf / rho6
            rho6_sum += rho6
            ar = abs(a) / sqrt_r
            br = abs(bb) / sqrt_r
            if ar > max_a_ratio:
                max_a_ratio = ar
            if br > max_b_ratio:
                max_b_ratio = br
        out[f"{pref}_p"] = p
        out[f"{pref}_c"] = c
        out[f"{pref}_b"] = b
        out[f"{pref}_r"] = r
        out[f"{pref}_certified"] = cert
        out[f"{pref}_successes"] = successes
        out[f"{pref}_success_probability"] = round(successes / TRIALS, 6)
        out[f"{pref}_mean_lattice_ops"] = round(size_lattice_ops / TRIALS, 4)
        out[f"{pref}_mean_verify_group_ops"] = round(
            size_verify_ops / TRIALS, 4)
        out[f"{pref}_mean_work_ops"] = round(
            (size_lattice_ops + size_verify_ops) / TRIALS, 4)
        out[f"{pref}_mean_work_over_sqrt_r"] = round(
            (size_lattice_ops + size_verify_ops) / TRIALS / math.sqrt(r), 12)
        out[f"{pref}_mean_work_over_sqrt6_rho"] = round(
            (size_lattice_ops + size_verify_ops) / TRIALS /
            math.sqrt(math.pi * r / 6.0), 12)
        out[f"{pref}_max_abs_a_over_sqrt_r"] = round(max_a_ratio, 6)
        out[f"{pref}_max_abs_b_over_sqrt_r"] = round(max_b_ratio, 6)
        out["total_lattice_ops"] += size_lattice_ops
        out["total_relation_verify_group_ops"] += size_verify_ops
        out["total_work_ops"] += size_lattice_ops + size_verify_ops
        if max_a_ratio > out["max_abs_a_over_sqrt_r"]:
            out["max_abs_a_over_sqrt_r"] = round(max_a_ratio, 6)
        if max_b_ratio > out["max_abs_b_over_sqrt_r"]:
            out["max_abs_b_over_sqrt_r"] = round(max_b_ratio, 6)
    # Global totals.
    out["total_trials"] = len(CURVES) * TRIALS
    out["total_successes"] = sum(out[f"k{c[0]}_successes"] for c in CURVES)
    out["success_probability"] = round(
        out["total_successes"] / out["total_trials"], 6)
    out["work_factor"] = round(
        out["total_work_ops"] / out["total_trials"], 4)
    out["sqrt_r_ratio"] = round(
        ratio_sqrt_r_accum / out["total_trials"], 12)
    out["calibrated_sqrt6_rho_ratio"] = round(
        ratio_rho6_accum / out["total_trials"], 12)
    out["calibrated_sqrt6_rho_baseline_mean"] = round(
        rho6_sum / out["total_trials"], 4)
    out["ok"] = bool(
        out["violations"] == 0
        and out["all_curves_certified"]
        and out["curves_certified"] == len(CURVES)
        and out["all_lll_reduced"]
        and out["all_relation_checks"]
        and out["total_successes"] == out["total_trials"]
        and out["total_trials"] == len(CURVES) * TRIALS
        and out["success_probability"] == 1.0)
    print("T-11299 GLV endomorphism-lattice relation experiment")
    for (k, c, p, b, r, P, beta, lam) in CURVES:
        pref = f"k{k}"
        print(f"k={k} p={p} r={r}: success={out[pref+'_successes']}/{TRIALS} "
              f"lattice_ops={out[pref+'_mean_lattice_ops']:.2f} "
              f"verify_ops={out[pref+'_mean_verify_group_ops']:.2f} "
              f"ratio_sqrt_r={out[pref+'_mean_work_over_sqrt_r']:.3e} "
              f"ratio_rho6={out[pref+'_mean_work_over_sqrt6_rho']:.3e}")
    print(f"success_prob={out['success_probability']} "
          f"work_factor={out['work_factor']} "
          f"sqrt_r_ratio={out['sqrt_r_ratio']} "
          f"rho6_ratio={out['calibrated_sqrt6_rho_ratio']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
