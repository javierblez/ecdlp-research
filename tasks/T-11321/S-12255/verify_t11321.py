#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11321.

Pseudorandomness of p-adic Hensel-lift formal-group projections
delta_s(kP) = psi([r] s(kP)) on non-anomalous prime-order curves
E/F_p: y^2 = x^3 + a x + b.

For four certified curves:
  E1: p=401, a=1, b=16, r=379
  E2: p=409, a=2, b=13, r=379
  E3: p=419, a=1, b=7,  r=449
  E4: p=421, a=1, b=28, r=409

Checks:
  * p>5 and r=#E(F_p) prime via exact Legendre point counting, r!=p,
    nonzero discriminant, lexicographically smallest affine generator P,
    [r]P=O;
  * zero-carry canonical Hensel section s(R) = (x, y_tilde) mod p^2 with
    y_tilde = y + (x^3 + a x + b - y^2)/(2y) mod p^2, curve equation check;
  * [r]s(R) in Jacobian coordinates over Z/p^2Z lies in the formal kernel
    (Z divisible by p, Y unit, Jacobian equation), formal parameter
    z = -X Z Y^{-1} = -X_H Y_H^{-1} in homogeneous coordinates
    (X_H,Y_H,Z_H)=(X Z,Y,Z^3); delta_s(R)=(z//p) mod p (no division by r);
  * exact oddness delta_s(-R) = -delta_s(R) mod p for 100% affine points;
  * formal-group homomorphism psi(U+V)=psi(U)+psi(V) mod p on at least
    1000 pairs per curve in E_1(Z/p^2Z), with U=[r]s(R), V=[r]s(S),
    U+V=[r](s(R)+s(S));
  * full sequence d_k=delta_s(kP), k=0..r-1 (d_0=0), compared against 100
    deterministic SHA-256-seeded uniform odd-function controls
    f:Z/rZ->F_p (f(0)=0, f(-k)=-f(k) mod p) per curve under:
      - marginal chi-square over F_p (both 10 equal-width bins and all p
        residue bins),
      - lag-1 circular character autocorrelation |C_1|, C_1=(1/r) sum
        exp(2pi i (d_k-d_{k+1})/p),
      - maximum nontrivial Fourier cross-correlation
        M = max_{1<=m<=r-1} |(1/r) sum_k exp(2pi i d_k/p)
        exp(-2pi i m k/r)|.
    Per-curve z-scores and per-statistic pooled Stouffer Z-scores against
    controls are reported; hypothesis supported iff all algebraic checks
    pass and per-curve |z|<=2.5, pooled |Z|<=2.0.

Final stdout line: flat timing-free scalar ECDLP_RESULT_JSON with ok:true.
Finite empirical experiment only; no security/asymptotic claim.
"""
import cmath
import hashlib
import json
import math

N_CONTROLS = 100
N_HOM_PAIRS = 1000
CURVES = [
    # idx, p, a, b, r, P
    (1, 401, 1, 16, 379, (0, 0)),  # P replaced by lex-min certified point
    (2, 409, 2, 13, 379, (0, 0)),
    (3, 419, 1, 7, 449, (0, 0)),
    (4, 421, 1, 28, 409, (0, 0)),
]
Z_CURVE_THRESHOLD = 2.5
Z_POOLED_THRESHOLD = 2.0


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


def ec_add_mod(P, Q, a, p):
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


def ec_mul_mod(k, P, a, p):
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add_mod(R, A, a, p)
        A = ec_add_mod(A, A, a, p)
        k >>= 1
    return R


def point_count_legendre(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    return p + 1 + sum(
        chi[(x * x % p * x + a * x + b) % p] for x in range(p))


def find_lex_min_point(p, a, b):
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        for y in range(p):
            if y * y % p == rhs:
                return (x, y)
    return None


def jac_dbl(P, a, mod):
    if P is None:
        return None
    X, Y, Z = P
    if Y % mod == 0:
        return None
    XX = X * X % mod
    YY = Y * Y % mod
    YYYY = YY * YY % mod
    ZZ = Z * Z % mod
    S = 2 * (((X + YY) * (X + YY) - XX - YYYY) % mod) % mod
    M = (3 * XX + a * ZZ * ZZ) % mod
    T = (M * M - 2 * S) % mod
    X3 = T
    Y3 = (M * (S - T) - 8 * YYYY) % mod
    Z3 = ((Y + Z) * (Y + Z) - YY - ZZ) % mod
    return (X3, Y3, Z3)


def jac_add_aff(P1, x2, y2, a, mod):
    if P1 is None:
        return (x2 % mod, y2 % mod, 1)
    X1, Y1, Z1 = P1
    Z1Z1 = Z1 * Z1 % mod
    U2 = x2 * Z1Z1 % mod
    S2 = y2 * Z1 % mod * Z1Z1 % mod
    H = (U2 - X1) % mod
    R = (S2 - Y1) % mod
    if H == 0:
        if R == 0:
            return jac_dbl(P1, a, mod)
        return None
    HH = H * H % mod
    HHH = HH * H % mod
    V = X1 * HH % mod
    X3 = (R * R - HHH - 2 * V) % mod
    Y3 = (R * (V - X3) - Y1 * HHH) % mod
    Z3 = Z1 * H % mod
    return (X3, Y3, Z3)


def jac_mul_aff(k, x, y, a, mod):
    R = None
    for bit in bin(k)[2:]:
        if R is not None:
            R = jac_dbl(R, a, mod)
        if bit == '1':
            R = jac_add_aff(R, x, y, a, mod)
    return R


def lift_y(p, a, b, x, y):
    mod = p * p
    c = (x * x % mod * x + a * x + b - y * y) % mod
    yt = (y + c * pow((2 * y) % mod, -1, mod)) % mod
    return yt, mod


def extract_from_jacobian(R, p, a, b, mod):
    """Return (delta, flags) from a Jacobian point in E_1(Z/p^2Z)."""
    if R is None:
        return 0, (True, True, True, True, True)
    X, Y, Z = R
    jac_eq = ((Y * Y - (X * X % mod * X +
                         a * X % mod * pow(Z, 4, mod) +
                         b * pow(Z, 6, mod))) % mod == 0)
    kernel_ok = (Z % p == 0 and Y % p != 0)
    if not kernel_ok:
        return None, (False, jac_eq, False, False, False)
    invY = pow(Y % mod, -1, mod)
    z = (-X * Z * invY) % mod
    # Homogeneous conversion (X_H,Y_H,Z_H) = (X*Z, Y, Z^3).
    XH = (X * Z) % mod
    YH = Y % mod
    z_hom = (-XH * invY) % mod
    hom_ok = (z_hom == z)
    z_kernel_ok = (z % p == 0)
    if not z_kernel_ok:
        return None, (False, jac_eq, kernel_ok, hom_ok, False)
    delta = (z // p) % p
    id_ok = (-(X * Z) * invY - z) % mod == 0
    return delta, (True, jac_eq, kernel_ok, hom_ok and id_ok, z_kernel_ok)


def defect_point(p, a, b, r, x, y):
    yt, mod = lift_y(p, a, b, x, y)
    curve_ok = ((yt * yt - (x * x % mod * x + a * x + b)) % mod == 0)
    R = jac_mul_aff(r, x, yt, a, mod)
    delta, flags = extract_from_jacobian(R, p, a, b, mod)
    all_ok = bool(curve_ok and flags[0] and flags[1] and flags[2] and
                  flags[3] and flags[4] and delta is not None)
    return delta, yt, all_ok, curve_ok, flags


def affine_add_mod_p2(x1, y1, x2, y2, a, b, mod):
    """Affine addition over Z/mod Z for points reducing to distinct x mod p."""
    dx = (x2 - x1) % mod
    if math.gcd(dx, mod) != 1:
        return None
    lam = (y2 - y1) * pow(dx, -1, mod) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    if (y3 * y3 - (x3 * x3 % mod * x3 + a * x3 + b)) % mod != 0:
        return None
    return (x3, y3)


def compute_stats(seq, p, r, exp_p, twiddle):
    """Compute marginal chi-squares, |C1| and max Fourier correlation M."""
    counts = [0] * p
    bins = [0] * 10
    for d in seq:
        counts[d] += 1
        bins[min(9, d * 10 // p)] += 1
    ep = r / p
    chi_p = sum((c - ep) ** 2 for c in counts) / ep
    e10 = r / 10.0
    chi_10 = sum((b - e10) ** 2 for b in bins) / e10
    c1_sum = 0j
    for k in range(r):
        c1_sum += exp_p[(seq[k] - seq[(k + 1) % r]) % p]
    c1 = abs(c1_sum) / r
    v = [exp_p[d] for d in seq]
    M = 0.0
    for m in range(1, r):
        row = twiddle[m]
        s = 0j
        for k in range(r):
            s += v[k] * row[k]
        a = abs(s) / r
        if a > M:
            M = a
    return chi_10, chi_p, c1, M


def sha_odd_function(ci, p, r, ctrl):
    M = (r - 1) // 2
    seed = f"T-11321|curve={ci}|p={p}|r={r}|control={ctrl}".encode()
    limit = ((1 << 32) // p) * p
    vals = []
    ctr = 0
    hashes = 0
    while len(vals) < M:
        dig = hashlib.sha256(seed + b"|ctr=" + str(ctr).encode()).digest()
        ctr += 1
        hashes += 1
        for off in (0, 4, 8, 12, 16, 20, 24, 28):
            if len(vals) == M:
                break
            val = int.from_bytes(dig[off:off + 4], "big")
            if val < limit:
                vals.append(val % p)
    f = [0] * r
    for k in range(1, M + 1):
        u = vals[k - 1]
        f[k] = u
        f[r - k] = (-u) % p
    return f, hashes


def mean_std(xs):
    n = len(xs)
    mu = sum(xs) / n
    var = sum((x - mu) ** 2 for x in xs) / (n - 1)
    return mu, math.sqrt(var)


def zscore(obs, mu, sd):
    if sd > 0.0:
        return (obs - mu) / sd
    return 0.0 if obs == mu else 999.0


def main():
    out = {
        "task": "T-11321",
        "deterministic": True,
        "controls_per_curve": N_CONTROLS,
        "hom_pairs_goal_per_curve": N_HOM_PAIRS,
        "curves_tested": len(CURVES),
        "curves_certified": 0,
        "all_curves_certified": True,
        "total_affine_points_checked": 0,
        "total_defect_invariant_checks": 0,
        "total_defect_invariant_violations": 0,
        "total_oddness_checks": 0,
        "total_oddness_violations": 0,
        "total_hom_pairs_checked": 0,
        "total_hom_checks": 0,
        "total_hom_violations": 0,
        "total_identity_defects": 0,
        "total_control_sha256_hashes": 0,
        "per_curve_abs_z_threshold": Z_CURVE_THRESHOLD,
        "pooled_abs_Z_threshold": Z_POOLED_THRESHOLD,
        "all_per_curve_within_threshold": True,
        "all_pooled_within_threshold": True,
        "hypothesis_supported": False,
        "violations": 0,
    }
    z_chi10 = []
    z_chip = []
    z_lag = []
    z_four = []
    for (ci, p, a, b, r, _P_decl) in CURVES:
        pref = f"p{p}"
        exact_order = point_count_legendre(p, a, b)
        P = find_lex_min_point(p, a, b)
        disc_ok = (4 * a ** 3 + 27 * b * b) % p != 0
        P_on = (P is not None and
                (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0)
        rP = ec_mul_mod(r, P, a, p) if P is not None else None
        cert = bool(p > 5 and is_prime(p) and is_prime(r) and r != p and
                    r > 3 and disc_ok and P_on and exact_order == r and
                    rP is None)
        if cert:
            out["curves_certified"] += 1
        else:
            out["all_curves_certified"] = False
            out["violations"] += 1
        out[f"{pref}_certified"] = cert
        out[f"{pref}_p"] = p
        out[f"{pref}_a"] = a
        out[f"{pref}_b"] = b
        out[f"{pref}_r"] = r
        out[f"{pref}_Px"] = P[0] if P is not None else -1
        out[f"{pref}_Py"] = P[1] if P is not None else -1
        out[f"{pref}_exact_point_count"] = exact_order

        # Enumerate affine points kP, k=1..r-1 and compute canonical lift defect.
        pts = []
        ylifts = []
        deltas = []
        Q = None
        defect_viol = 0
        curve_ok_count = 0
        jac_ok_count = 0
        kernel_ok_count = 0
        hom_ok_count = 0
        z_kernel_ok_count = 0
        identity_defects = 0
        for k in range(1, r):
            Q = P if Q is None else ec_add_mod(Q, P, a, p)
            pts.append(Q)
            d, yt, all_ok, curve_ok, flags = defect_point(
                p, a, b, r, Q[0], Q[1])
            ylifts.append(yt)
            deltas.append(d if d is not None else -1)
            if curve_ok:
                curve_ok_count += 1
            if flags[1]:
                jac_ok_count += 1
            if flags[2]:
                kernel_ok_count += 1
            if flags[3]:
                hom_ok_count += 1
            if flags[4]:
                z_kernel_ok_count += 1
            if d == 0:
                identity_defects += 1
            if not all_ok:
                defect_viol += 1
                out["total_defect_invariant_violations"] += 1
                out["violations"] += 1
            out["total_defect_invariant_checks"] += 1

        # Oddness: point index j corresponds to k=j+1; -Q index r-k-1.
        odd_ok = 0
        odd_viol = 0
        for j in range(r - 1):
            k = j + 1
            other_idx = r - k - 1
            d = deltas[j]
            dn = deltas[other_idx]
            if d >= 0 and dn >= 0 and dn == (-d) % p:
                odd_ok += 1
            else:
                odd_viol += 1
                out["total_oddness_violations"] += 1
                out["violations"] += 1
            out["total_oddness_checks"] += 1

        # Homomorphism pairs U=[r]s(R), V=[r]s(S), U+V=[r](s(R)+s(S)).
        mod = p * p
        hom_checked = 0
        hom_viol = 0
        hom_affine_ok = 0
        pair_limit_done = False
        for i in range(r - 1):
            if pair_limit_done:
                break
            xi, yi = pts[i]
            yti = ylifts[i]
            di = deltas[i]
            for j in range(i + 1, r - 1):
                xj, yj = pts[j]
                if xi == xj:
                    continue
                ytj = ylifts[j]
                dj = deltas[j]
                W = affine_add_mod_p2(xi, yti, xj, ytj, a, b, mod)
                hom_checked += 1
                out["total_hom_checks"] += 1
                if W is None:
                    hom_viol += 1
                    out["total_hom_violations"] += 1
                    out["violations"] += 1
                else:
                    hom_affine_ok += 1
                    Rw = jac_mul_aff(r, W[0], W[1], a, mod)
                    dw, flags_w = extract_from_jacobian(Rw, p, a, b, mod)
                    if (dw is None or di < 0 or dj < 0 or
                            dw != (di + dj) % p or
                            not all(flags_w)):
                        hom_viol += 1
                        out["total_hom_violations"] += 1
                        out["violations"] += 1
                if hom_checked >= N_HOM_PAIRS:
                    pair_limit_done = True
                    break
        out["total_affine_points_checked"] += r - 1
        out[f"{pref}_affine_points_checked"] = r - 1
        out[f"{pref}_curve_lift_checks_ok"] = curve_ok_count
        out[f"{pref}_jacobian_curve_checks_ok"] = jac_ok_count
        out[f"{pref}_kernel_checks_ok"] = kernel_ok_count
        out[f"{pref}_homogeneous_conversion_checks_ok"] = hom_ok_count
        out[f"{pref}_formal_z_kernel_checks_ok"] = z_kernel_ok_count
        out[f"{pref}_defect_violations"] = defect_viol
        out[f"{pref}_identity_defects"] = identity_defects
        out[f"{pref}_oddness_checks"] = r - 1
        out[f"{pref}_oddness_ok"] = odd_ok
        out[f"{pref}_oddness_violations"] = odd_viol
        out[f"{pref}_hom_pairs_checked"] = hom_checked
        out[f"{pref}_hom_affine_sum_ok"] = hom_affine_ok
        out[f"{pref}_hom_violations"] = hom_viol
        out["total_identity_defects"] += identity_defects
        out["total_hom_pairs_checked"] += hom_checked

        # Full defect sequence d_k, k=0..r-1, d_0=0.
        seq = [0] + [d if d >= 0 else 0 for d in deltas]
        exp_p = [cmath.exp(2j * math.pi * d / p) for d in range(p)]
        roots_r = [cmath.exp(-2j * math.pi * k / r) for k in range(r)]
        twiddle = [
            [roots_r[(m * k) % r] for k in range(r)] for m in range(r)
        ]
        obs_chi10, obs_chip, obs_lag, obs_four = compute_stats(
            seq, p, r, exp_p, twiddle)

        # Deterministic SHA-256 odd-function controls.
        c_chi10 = []
        c_chip = []
        c_lag = []
        c_four = []
        for ctrl in range(N_CONTROLS):
            fseq, nh = sha_odd_function(ci, p, r, ctrl)
            out["total_control_sha256_hashes"] += nh
            s10, sp, sl, sf = compute_stats(fseq, p, r, exp_p, twiddle)
            c_chi10.append(s10)
            c_chip.append(sp)
            c_lag.append(sl)
            c_four.append(sf)
        stats = [
            ("chi2_10", obs_chi10, c_chi10, z_chi10),
            ("chi2_p", obs_chip, c_chip, z_chip),
            ("lag1_abs_C1", obs_lag, c_lag, z_lag),
            ("fourier_max_M", obs_four, c_four, z_four),
        ]
        out[f"{pref}_obs_chi2_10"] = round(obs_chi10, 9)
        out[f"{pref}_obs_chi2_p"] = round(obs_chip, 9)
        out[f"{pref}_obs_lag1_abs_C1"] = round(obs_lag, 9)
        out[f"{pref}_obs_fourier_max_M"] = round(obs_four, 9)
        for name, obs, ctrl_vals, zlist in stats:
            mu, sd = mean_std(ctrl_vals)
            z = zscore(obs, mu, sd)
            zlist.append(z)
            out[f"{pref}_ctrl_{name}_mean"] = round(mu, 9)
            out[f"{pref}_ctrl_{name}_std"] = round(sd, 9)
            out[f"{pref}_ctrl_{name}_max"] = round(max(ctrl_vals), 9)
            out[f"{pref}_ctrl_{name}_min"] = round(min(ctrl_vals), 9)
            out[f"{pref}_z_{name}"] = round(z, 9)
            out[f"{pref}_within_z_{name}"] = bool(abs(z) <= Z_CURVE_THRESHOLD)
            if abs(z) > Z_CURVE_THRESHOLD:
                out["all_per_curve_within_threshold"] = False
    # Per-statistic pooled Stouffer Z across the 4 curves.
    ncurves = len(CURVES)
    stat_zlists = [
        ("chi2_10", z_chi10),
        ("chi2_p", z_chip),
        ("lag1_abs_C1", z_lag),
        ("fourier_max_M", z_four),
    ]
    for name, zlist in stat_zlists:
        Z = sum(zlist) / math.sqrt(ncurves)
        out[f"pooled_Z_{name}"] = round(Z, 9)
        out[f"pooled_within_Z_{name}"] = bool(abs(Z) <= Z_POOLED_THRESHOLD)
        if abs(Z) > Z_POOLED_THRESHOLD:
            out["all_pooled_within_threshold"] = False
    out["ok"] = bool(
        out["violations"] == 0
        and out["all_curves_certified"]
        and out["curves_certified"] == len(CURVES)
        and out["total_defect_invariant_violations"] == 0
        and out["total_oddness_violations"] == 0
        and out["total_hom_violations"] == 0
        and all(out[f"p{c[1]}_hom_pairs_checked"] >= N_HOM_PAIRS
                for c in CURVES))
    # Hypothesis test uses the three named statistics; chi2_p is supplementary.
    out["hypothesis_supported"] = bool(
        out["ok"]
        and out["all_per_curve_within_threshold"]
        and out["all_pooled_within_threshold"])
    print("T-11321 Hensel-lift formal-group projection pseudorandomness census")
    for c in CURVES:
        p = c[1]
        r = c[4]
        pref = f"p{p}"
        print(f"p={p} r={r} P=({out[pref+'_Px']},{out[pref+'_Py']}): "
              f"affine={out[pref+'_affine_points_checked']} "
              f"odd={out[pref+'_oddness_ok']}/{out[pref+'_oddness_checks']} "
              f"hom={out[pref+'_hom_pairs_checked']} "
              f"hom_viol={out[pref+'_hom_violations']} "
              f"z_chi10={out[pref+'_z_chi2_10']:+.4f} "
              f"z_chip={out[pref+'_z_chi2_p']:+.4f} "
              f"z_lag={out[pref+'_z_lag1_abs_C1']:+.4f} "
              f"z_M={out[pref+'_z_fourier_max_M']:+.4f}")
    print(f"curves={out['curves_certified']}/{len(CURVES)} "
          f"pts={out['total_affine_points_checked']} "
          f"odd_viol={out['total_oddness_violations']} "
          f"hom={out['total_hom_pairs_checked']}/"
          f"{out['total_hom_violations']}viol "
          f"Z_chi10={out['pooled_Z_chi2_10']:+.4f} "
          f"Z_chip={out['pooled_Z_chi2_p']:+.4f} "
          f"Z_lag={out['pooled_Z_lag1_abs_C1']:+.4f} "
          f"Z_M={out['pooled_Z_fourier_max_M']:+.4f} "
          f"supported={out['hypothesis_supported']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
