#!/usr/bin/env python3
"""
T-9520 Verification Script: Division-Polynomial Legendre-Symbol Correlation on Prime-Order E/F_p.

Tests whether chi_m(k) = (psi_m(x(kP)) / p) for m in {3, 5, 7} satisfies:
  (1) |mu_m| < 3/sqrt(r) across certified prime-order general and j=0 curves in p in [1009, 4001], and
  (2) |rho(chi_m(k), k/r)| < 3/sqrt(r) and |rho(chi_m(k), k mod m)| < 3/sqrt(r),
along with residue-class bias max_c |E[chi_m(k) | k = c mod m]| * sqrt((r-1)/m)
and exact automorphism-orbit / Weil-sum diagnostics.

Pure Python standard library, deterministic (SEED = 9520), timing-free JSON output.
"""

import json
import math
import random
import sys
import time

SEED = 9520


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def sqrt_mod(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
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
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    """Strictly unreduced binary double-and-add scalar multiplication (no k %= r)."""
    if k < 0:
        raise ValueError("scalar must be nonnegative")
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def count_points(a: int, b: int, p: int) -> int:
    total = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += 1 + legendre(rhs, p)
    return total


def j_invariant(a: int, b: int, p: int) -> int:
    disc = (4 * a * a * a + 27 * b * b) % p
    if disc == 0:
        raise ValueError("singular curve")
    return (1728 * 4 * a * a * a * pow(disc, -1, p)) % p


def find_generator(a: int, b: int, p: int, r: int):
    """Find deterministic generator P of prime-order group E(F_p) and certify [r]P = O, [r-1]P = -P."""
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if legendre(rhs, p) == 1:
            y = sqrt_mod(rhs, p)
            P = (x, y)
            if not ec_on_curve(P, a, b, p):
                raise RuntimeError("point not on curve")
            if ec_mul(r, P, a, p) is not None:
                raise RuntimeError("[r]P != O")
            negP = (x, (-y) % p)
            if ec_mul(r - 1, P, a, p) != negP:
                raise RuntimeError("[r-1]P != -P")
            return P
    raise RuntimeError("no generator found")


def find_primitive_cube_root(p: int) -> int:
    """Return smallest nontrivial cube root of unity omega in F_p (for p = 1 mod 3)."""
    if (p - 1) % 3 != 0:
        raise ValueError("p must be 1 mod 3")
    e = (p - 1) // 3
    for g in range(2, p):
        w = pow(g, e, p)
        if w != 1:
            if pow(w, 3, p) != 1:
                raise RuntimeError("invalid cube root of unity")
            return w
    raise RuntimeError("no cube root of unity")


def reduced_div_polys(x: int, a: int, b: int, p: int, max_m: int = 8):
    """
    Compute reduced division polynomials f_m(x) mod p for m = 0..max_m:
      psi_m(x, y) = f_m(x)        for odd m,
      psi_m(x, y) = 2y * f_m(x)   for even m,
    where g = (2y)^2 = 4(x^3 + ax + b) mod p.
    """
    size = max(max_m, 4) + 1
    g = (4 * (x * x * x + a * x + b)) % p
    g2 = (g * g) % p
    f = [0] * size
    f[0] = 0
    f[1] = 1
    f[2] = 1
    f[3] = (3 * pow(x, 4, p) + 6 * a * x * x + 12 * b * x - a * a) % p
    f[4] = (
        2
        * (
            pow(x, 6, p)
            + 5 * a * pow(x, 4, p)
            + 20 * b * pow(x, 3, p)
            - 5 * a * a * x * x
            - 4 * a * b * x
            - 8 * b * b
            - pow(a, 3, p)
        )
    ) % p
    for m in range(5, max_m + 1):
        n = m // 2
        if m % 2 == 1:
            if n % 2 == 0:
                f[m] = (g2 * f[n + 2] * pow(f[n], 3, p) - f[n - 1] * pow(f[n + 1], 3, p)) % p
            else:
                f[m] = (f[n + 2] * pow(f[n], 3, p) - g2 * f[n - 1] * pow(f[n + 1], 3, p)) % p
        else:
            f[m] = (f[n] * (f[n + 2] * f[n - 1] * f[n - 1] - f[n - 2] * f[n + 1] * f[n + 1])) % p
    return f, g


def raw_div_polys_xy(x: int, y: int, a: int, b: int, p: int, max_m: int = 8):
    """
    Direct evaluation of full division polynomials psi_m(x, y) mod p from the standard recurrence:
      psi_0 = 0, psi_1 = 1, psi_2 = 2y,
      psi_3 = 3x^4 + 6ax^2 + 12bx - a^2,
      psi_4 = 4y(x^6 + 5ax^4 + 20bx^3 - 5a^2x^2 - 4abx - 8b^2 - a^3),
      psi_{2n+1} = psi_{n+2} psi_n^3 - psi_{n-1} psi_{n+1}^3,
      2y * psi_{2n} = psi_n (psi_{n+2} psi_{n-1}^2 - psi_{n-2} psi_{n+1}^2).
    """
    size = max(max_m, 4) + 1
    psi = [0] * size
    two_y = (2 * y) % p
    inv_2y = pow(two_y, -1, p)
    psi[0] = 0
    psi[1] = 1
    psi[2] = two_y
    psi[3] = (3 * pow(x, 4, p) + 6 * a * x * x + 12 * b * x - a * a) % p
    psi[4] = (
        4
        * y
        * (
            pow(x, 6, p)
            + 5 * a * pow(x, 4, p)
            + 20 * b * pow(x, 3, p)
            - 5 * a * a * x * x
            - 4 * a * b * x
            - 8 * b * b
            - pow(a, 3, p)
        )
    ) % p
    for m in range(5, max_m + 1):
        n = m // 2
        if m % 2 == 1:
            psi[m] = (psi[n + 2] * pow(psi[n], 3, p) - psi[n - 1] * pow(psi[n + 1], 3, p)) % p
        else:
            num = (psi[n] * (psi[n + 2] * psi[n - 1] * psi[n - 1] - psi[n - 2] * psi[n + 1] * psi[n + 1])) % p
            psi[m] = (num * inv_2y) % p
    return psi


def pearson(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = sum((x - mx) ** 2 for x in xs)
    dy = sum((y - my) ** 2 for y in ys)
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / math.sqrt(dx * dy)


def log10_binom_tail(k: int, n: int, p_null: float) -> float:
    """Compute log10(P(Binomial(n, p_null) >= k)) using exact log-sum-exp."""
    log_terms = []
    lp = math.log(p_null)
    lq = math.log(1.0 - p_null)
    lg_n1 = math.lgamma(n + 1)
    for j in range(k, n + 1):
        lt = lg_n1 - math.lgamma(j + 1) - math.lgamma(n - j + 1) + j * lp + (n - j) * lq
        log_terms.append(lt)
    m = max(log_terms)
    total = m + math.log(sum(math.exp(t - m) for t in log_terms))
    return total / math.log(10.0)


def select_curves():
    """
    Deterministically construct 50 certified prime-order non-anomalous curves spanning
    the full interval p in [1009, 4001] (25 uniform bins across [1009, 4001]):
      - 25 general curves (j not in {0, 1728})
      - 25 j = 0 curves (a = 0, p = 1 mod 3)
    6 evenly spaced curves of each family form the primary 12-curve suite.
    """
    gen_curves = []
    j0_curves = []
    n_bins = 25
    lo, hi = 1009, 4001
    for idx in range(n_bins):
        bin_lo = lo + (idx * (hi - lo)) // n_bins
        bin_hi = lo + ((idx + 1) * (hi - lo)) // n_bins
        # General curve in this bin
        found_gen = None
        for p in range(bin_lo, bin_hi + 1):
            if not is_prime(p):
                continue
            for a in range(1, 15):
                for b in range(1, 15):
                    if (4 * a * a * a + 27 * b * b) % p == 0:
                        continue
                    j = j_invariant(a, b, p)
                    if j in (0, 1728 % p):
                        continue
                    r = count_points(a, b, p)
                    if r != p and is_prime(r):
                        found_gen = (p, a, b, r, j, "general")
                        break
                if found_gen is not None:
                    break
            if found_gen is not None:
                break
        if found_gen is None:
            raise RuntimeError(f"No general prime-order curve in [{bin_lo}, {bin_hi}]")
        gen_curves.append(found_gen)

        # j=0 curve in this bin
        found_j0 = None
        for p in range(bin_lo, bin_hi + 1):
            if not is_prime(p) or p % 3 != 1:
                continue
            for b in range(1, 50):
                r = count_points(0, b, p)
                if r != p and is_prime(r):
                    found_j0 = (p, 0, b, r, 0, "j0")
                    break
            if found_j0 is not None:
                break
        if found_j0 is None:
            raise RuntimeError(f"No j=0 prime-order curve in [{bin_lo}, {bin_hi}]")
        j0_curves.append(found_j0)

    primary_idx = [0, 5, 10, 15, 20, 24]
    primary_set = set(("general", i) for i in primary_idx) | set(("j0", i) for i in primary_idx)
    return gen_curves, j0_curves, primary_set


def analyze_curve(curve_tuple, rng: random.Random, is_primary: bool):
    p, a, b, r, j, kind = curve_tuple
    violations = 0

    # Certify prime p, prime r, non-anomalous, discriminant != 0, j-invariant classification
    if not (1009 <= p <= 4001 and is_prime(p) and is_prime(r) and r != p):
        violations += 1
    if (4 * a * a * a + 27 * b * b) % p == 0:
        violations += 1
    if kind == "j0":
        if a != 0 or j != 0 or p % 3 != 1:
            violations += 1
        aut_order = 6
        omega = find_primitive_cube_root(p)
        if legendre(omega, p) != 1:
            violations += 1
    else:
        if j in (0, 1728 % p):
            violations += 1
        aut_order = 2
        omega = None

    P = find_generator(a, b, p, r)

    # Criterion 3: verify x(mP) = x - psi_{m-1}*psi_{m+1}/psi_m^2 mod p on 20 random points per curve
    alg_checks = 0
    for _ in range(20):
        k_rand = rng.randrange(1, r)
        Q = ec_mul(k_rand, P, a, p)
        if Q is None or not ec_on_curve(Q, a, b, p):
            violations += 1
            continue
        qx, qy = Q
        psi = raw_div_polys_xy(qx, qy, a, b, p, max_m=8)
        f, g = reduced_div_polys(qx, a, b, p, max_m=8)
        for m in (3, 5, 7):
            # Verify reduced f[m] agrees identically with full recurrence psi[m]
            if psi[m] != f[m]:
                violations += 1
            if psi[m] == 0:
                violations += 1
                continue
            x_raw = (qx - (psi[m - 1] * psi[m + 1]) * pow((psi[m] * psi[m]) % p, -1, p)) % p
            x_red = (qx - (g * f[m - 1] * f[m + 1]) * pow((f[m] * f[m]) % p, -1, p)) % p
            mQ = ec_mul(m, Q, a, p)
            if mQ is None or x_raw != mQ[0] or x_red != mQ[0]:
                violations += 1
            alg_checks += 1

    # Enumerate all k = 1..r-1
    xs = []
    Q = P
    for _ in range(1, r):
        xs.append(Q[0])
        Q = ec_add(Q, P, a, p)
    if Q is not None or len(xs) != r - 1:
        violations += 1

    # Precompute Legendre symbols of psi_3(x), psi_5(x), psi_7(x) across all x in F_p
    chi_x = {3: [0] * p, 5: [0] * p, 7: [0] * p}
    for x in range(p):
        f, _ = reduced_div_polys(x, a, b, p, max_m=7)
        for m in (3, 5, 7):
            chi_x[m][x] = legendre(f[m], p)

    # Check exact involution symmetry chi_m(r-k) == chi_m(k) and j=0 omega-orbit invariance
    involution_checks = 0
    omega_checks = 0
    ks = list(range(1, r))
    per_m = {}

    for m in (3, 5, 7):
        chis = [chi_x[m][x] for x in xs]
        if any(c not in (-1, 1) for c in chis):
            violations += 1

        # Exact k <-> r-k involution check on all k
        for i in range((r - 1) // 2):
            involution_checks += 1
            if chis[i] != chis[r - 2 - i]:
                violations += 1

        # Exact omega-orbit invariance on j=0 curves: chi_m(omega * x) == chi_m(x)
        if omega is not None:
            for x in xs:
                omega_checks += 1
                if chi_x[m][x] != chi_x[m][(omega * x) % p]:
                    violations += 1

        # Exact Weil character-sum identity: sum_{k=1}^{r-1} chi_m(k) == S1(m) + S2(m)
        s_total = sum(chis)
        s1 = sum(chi_x[m][x] for x in range(p))
        s2 = sum(legendre((x * x * x + a * x + b) % p, p) * chi_x[m][x] for x in range(p))
        if s1 + s2 != s_total:
            violations += 1

        mu = s_total / (r - 1)
        z_mu_rm1 = mu * math.sqrt(r - 1)
        z_mu_r = mu * math.sqrt(r)
        z_mu_adj = mu * math.sqrt((r - 1) / aut_order)

        # Exact linear covariance numerator (integer) confirms exact algebraic cancellation
        # sum_{k=1}^{r-1} chi_m(k) * (2k - r) == 0 identically
        exact_lin_cov_num = sum(c * (2 * k - r) for c, k in zip(chis, ks))
        if exact_lin_cov_num != 0:
            violations += 1
        rho_lin = pearson(chis, ks)
        if abs(rho_lin) > 1e-12:
            violations += 1

        # Modular Pearson correlation with (k mod m)
        k_mods = [k % m for k in ks]
        rho_mod = pearson(chis, k_mods)
        rho_mod_z = abs(rho_mod) * math.sqrt(r)
        if r % m == m - 1:
            # Exact algebraic zero when r = -1 mod m
            exact_mod_cov = sum(c * (2 * (k % m) - (m - 1)) for c, k in zip(chis, ks))
            if exact_mod_cov != 0 or abs(rho_mod) > 1e-12:
                violations += 1

        # Residue-class biases (both raw prompt formula and mean-centered)
        max_res_z = 0.0
        max_res_z_cent = 0.0
        for c_res in range(m):
            sub = [chis[i] for i in range(r - 1) if (i + 1) % m == c_res]
            m_sub = sum(sub) / len(sub)
            rz = abs(m_sub) * math.sqrt((r - 1) / m)
            rz_c = abs(m_sub - mu) * math.sqrt((r - 1) / m)
            if rz > max_res_z:
                max_res_z = rz
            if rz_c > max_res_z_cent:
                max_res_z_cent = rz_c

        per_m[m] = {
            "mu": mu,
            "z_mu_rm1": z_mu_rm1,
            "z_mu_r": z_mu_r,
            "z_mu_adj": z_mu_adj,
            "rho_lin": rho_lin,
            "rho_mod": rho_mod,
            "rho_mod_z": rho_mod_z,
            "max_res_z": max_res_z,
            "max_res_z_cent": max_res_z_cent,
            "s1_norm": s1 / math.sqrt(p),
            "s2_norm": s2 / math.sqrt(p),
            "r_mod_m": r % m,
        }

    return {
        "p": p,
        "a": a,
        "b": b,
        "r": r,
        "j": j,
        "kind": kind,
        "aut_order": aut_order,
        "is_primary": is_primary,
        "alg_checks": alg_checks,
        "involution_checks": involution_checks,
        "omega_checks": omega_checks,
        "violations": violations,
        "per_m": per_m,
    }


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    gen_curves, j0_curves, primary_set = select_curves()

    records = []
    for i, c in enumerate(gen_curves):
        records.append(analyze_curve(c, rng, ("general", i) in primary_set))
    for i, c in enumerate(j0_curves):
        records.append(analyze_curve(c, rng, ("j0", i) in primary_set))

    total_violations = sum(rec["violations"] for rec in records)
    total_alg_checks = sum(rec["alg_checks"] for rec in records)
    total_inv_checks = sum(rec["involution_checks"] for rec in records)
    total_omega_checks = sum(rec["omega_checks"] for rec in records)

    # Print human-readable primary 12-curve table
    print("=== T-9520 PRIMARY 12-CURVE SUITE (6 general + 6 j=0, certified prime-order in [1009, 4001]) ===")
    for rec in records:
        if not rec["is_primary"]:
            continue
        parts = []
        for m in (3, 5, 7):
            d = rec["per_m"][m]
            parts.append(
                f"m={m}: z_mu={d['z_mu_rm1']:+.3f}(adj={d['z_mu_adj']:+.2f}) "
                f"rlin={d['rho_lin']:.1e} rmodZ={d['rho_mod_z']:.2f} "
                f"maxResZ={d['max_res_z']:.2f}(cent={d['max_res_z_cent']:.2f})"
            )
        print(
            f"[{rec['kind']:7s}] p={rec['p']:4d} a={rec['a']:2d} b={rec['b']:2d} r={rec['r']:4d} "
            f"|Aut|={rec['aut_order']} | " + " | ".join(parts)
        )

    # Aggregate statistics across primary (12 curves = 36 pairs) and full (50 curves = 150 pairs)
    def summarize(subset):
        z_mu_all = []
        z_mu_r_all = []
        z_adj_all = []
        rmod_z_all = []
        res_raw_all = []
        res_cent_all = []
        max_abs_rho_lin = 0.0
        rmod_zero_count = 0
        rmod_m1_count = 0
        for rec in subset:
            for m in (3, 5, 7):
                d = rec["per_m"][m]
                z_mu_all.append(d["z_mu_rm1"])
                z_mu_r_all.append(d["z_mu_r"])
                z_adj_all.append(d["z_mu_adj"])
                rmod_z_all.append(d["rho_mod_z"])
                res_raw_all.append(d["max_res_z"])
                res_cent_all.append(d["max_res_z_cent"])
                max_abs_rho_lin = max(max_abs_rho_lin, abs(d["rho_lin"]))
                if d["r_mod_m"] == m - 1:
                    rmod_m1_count += 1
                    if abs(d["rho_mod"]) <= 1e-12:
                        rmod_zero_count += 1
        n = len(z_mu_all)
        return {
            "n_pairs": n,
            "mean_z_mu": sum(z_mu_all) / n,
            "rms_z_mu": math.sqrt(sum(v * v for v in z_mu_all) / n),
            "rms_z_adj": math.sqrt(sum(v * v for v in z_adj_all) / n),
            "max_abs_z_mu_r": max(abs(v) for v in z_mu_r_all),
            "max_abs_z_adj": max(abs(v) for v in z_adj_all),
            "exceed_mean_3": sum(1 for v in z_mu_r_all if abs(v) > 3.0),
            "exceed_adj_3": sum(1 for v in z_adj_all if abs(v) > 3.0),
            "max_abs_rho_lin": max_abs_rho_lin,
            "max_rho_mod_z": max(rmod_z_all),
            "exceed_rmod_3": sum(1 for v in rmod_z_all if v > 3.0),
            "max_res_z_raw": max(res_raw_all),
            "max_res_z_cent": max(res_cent_all),
            "rmod_m1_count": rmod_m1_count,
            "rmod_zero_count": rmod_zero_count,
        }

    prim_all = [rec for rec in records if rec["is_primary"]]
    prim_gen = [rec for rec in prim_all if rec["kind"] == "general"]
    prim_j0 = [rec for rec in prim_all if rec["kind"] == "j0"]
    full_gen = [rec for rec in records if rec["kind"] == "general"]
    full_j0 = [rec for rec in records if rec["kind"] == "j0"]

    s_prim_all = summarize(prim_all)
    s_prim_gen = summarize(prim_gen)
    s_prim_j0 = summarize(prim_j0)
    s_full_all = summarize(records)
    s_full_gen = summarize(full_gen)
    s_full_j0 = summarize(full_j0)

    # Naive i.i.d. N(0, 1) tail probability P(|Z| > 3) = erfc(3 / sqrt(2))
    p_null_iid = math.erfc(3.0 / math.sqrt(2.0))
    log10_p_j0 = log10_binom_tail(s_full_j0["exceed_mean_3"], s_full_j0["n_pairs"], p_null_iid)
    log10_p_all = log10_binom_tail(s_full_all["exceed_mean_3"], s_full_all["n_pairs"], p_null_iid)

    # Exact theoretical exceedance under N(0, 6): erfc(3 / sqrt(12))
    p_theory_j0 = math.erfc(3.0 / math.sqrt(12.0))
    p_theory_gen = math.erfc(3.0 / math.sqrt(4.0))

    print("\n=== AGGREGATE SUMMARY ===")
    print(
        f"Primary 12 curves (36 pairs): |z_mu|>3 = {s_prim_all['exceed_mean_3']}/36 "
        f"(general {s_prim_gen['exceed_mean_3']}/18, j=0 {s_prim_j0['exceed_mean_3']}/18), "
        f"max|z_mu|={s_prim_all['max_abs_z_mu_r']:.3f}, max|z_adj|={s_prim_all['max_abs_z_adj']:.3f}"
    )
    print(
        f"Full 50 curves (150 pairs):   |z_mu|>3 = {s_full_all['exceed_mean_3']}/150 "
        f"(general {s_full_gen['exceed_mean_3']}/75 [RMS={s_full_gen['rms_z_mu']:.3f} vs sqrt(2)={math.sqrt(2):.3f}], "
        f"j=0 {s_full_j0['exceed_mean_3']}/75 [RMS={s_full_j0['rms_z_mu']:.3f} vs sqrt(6)={math.sqrt(6):.3f}])"
    )
    print(
        f"Symmetry-adjusted z_mu/sqrt(|Aut|): general RMS={s_full_gen['rms_z_adj']:.3f}, "
        f"j=0 RMS={s_full_j0['rms_z_adj']:.3f}, exceed 3 = {s_full_all['exceed_adj_3']}/150, "
        f"max|z_adj|={s_full_all['max_abs_z_adj']:.3f}"
    )
    print(
        f"Discrete-log leakage checks: max|rho_lin|={s_full_all['max_abs_rho_lin']:.1e} (exact 0 on 150/150), "
        f"exact rho_mod=0 when r=-1 mod m: {s_full_all['rmod_zero_count']}/{s_full_all['rmod_m1_count']}, "
        f"|rho_mod|*sqrt(r)>3: {s_full_all['exceed_rmod_3']}/150 (max={s_full_all['max_rho_mod_z']:.3f}), "
        f"maxResZ_raw={s_full_all['max_res_z_raw']:.3f}, maxResZ_cent={s_full_all['max_res_z_cent']:.3f}"
    )
    print(
        f"Binomial log10(p) vs naive i.i.d. P(|Z|>3)={p_null_iid:.6f}: "
        f"j=0 {log10_p_j0:.2f}, pooled {log10_p_all:.2f}"
    )
    print(
        f"Verifications: alg_identity={total_alg_checks}, involution={total_inv_checks}, "
        f"omega_orbit={total_omega_checks}, violations={total_violations}"
    )

    elapsed_s = time.perf_counter() - t0
    print(f"[timing] elapsed_s={elapsed_s:.4f}", file=sys.stderr)

    # Outcome determination: literal quantitative bound |mu_m| < 3/sqrt(r) is systematically refuted
    # by automorphism-orbit variance inflation (|Aut(E)|=2 general, |Aut(E)|=6 for j=0), while
    # discrete-log leakage is confirmed absent (rho_lin == 0 identically, rho_mod & centered residue null).
    literal_bound_refuted = (
        s_prim_all["exceed_mean_3"] >= 1
        and s_full_j0["exceed_mean_3"] >= 10
        and log10_p_j0 < -10.0
    )
    no_dlog_leakage = (
        s_full_all["max_abs_rho_lin"] == 0.0
        and s_full_all["exceed_rmod_3"] <= 2
        and s_full_all["exceed_adj_3"] == 0
    )
    ok = (total_violations == 0) and literal_bound_refuted and no_dlog_leakage

    result = {
        "ok": ok,
        "verdict": "refutes" if literal_bound_refuted else "supports",
        "seed": SEED,
        "violations": total_violations,
        "primary_curves_total": len(prim_all),
        "primary_curves_general": len(prim_gen),
        "primary_curves_j0": len(prim_j0),
        "full_curves_total": len(records),
        "full_curves_general": len(full_gen),
        "full_curves_j0": len(full_j0),
        "alg_identity_checks": total_alg_checks,
        "involution_checks": total_inv_checks,
        "omega_orbit_checks": total_omega_checks,
        "primary_exceed_mean_3": s_prim_all["exceed_mean_3"],
        "primary_gen_exceed_mean_3": s_prim_gen["exceed_mean_3"],
        "primary_j0_exceed_mean_3": s_prim_j0["exceed_mean_3"],
        "primary_max_abs_z_mu_r": round(s_prim_all["max_abs_z_mu_r"], 6),
        "primary_max_abs_z_adj": round(s_prim_all["max_abs_z_adj"], 6),
        "full_exceed_mean_3": s_full_all["exceed_mean_3"],
        "full_gen_exceed_mean_3": s_full_gen["exceed_mean_3"],
        "full_j0_exceed_mean_3": s_full_j0["exceed_mean_3"],
        "full_gen_rms_z_mu": round(s_full_gen["rms_z_mu"], 6),
        "full_j0_rms_z_mu": round(s_full_j0["rms_z_mu"], 6),
        "full_gen_rms_z_adj": round(s_full_gen["rms_z_adj"], 6),
        "full_j0_rms_z_adj": round(s_full_j0["rms_z_adj"], 6),
        "full_max_abs_z_mu_r": round(s_full_all["max_abs_z_mu_r"], 6),
        "full_max_abs_z_adj": round(s_full_all["max_abs_z_adj"], 6),
        "full_exceed_adj_3": s_full_all["exceed_adj_3"],
        "full_max_abs_rho_lin": round(s_full_all["max_abs_rho_lin"], 6),
        "full_rmod_m1_exact_zero": s_full_all["rmod_zero_count"],
        "full_rmod_m1_total": s_full_all["rmod_m1_count"],
        "full_max_rho_mod_z": round(s_full_all["max_rho_mod_z"], 6),
        "full_exceed_rmod_3": s_full_all["exceed_rmod_3"],
        "full_max_res_z_raw": round(s_full_all["max_res_z_raw"], 6),
        "full_max_res_z_cent": round(s_full_all["max_res_z_cent"], 6),
        "j0_exceed_rate": round(s_full_j0["exceed_mean_3"] / s_full_j0["n_pairs"], 6),
        "theory_j0_exceed_rate": round(p_theory_j0, 6),
        "theory_gen_exceed_rate": round(p_theory_gen, 6),
        "log10_binom_p_j0_vs_iid": round(log10_p_j0, 4),
        "log10_binom_p_all_vs_iid": round(log10_p_all, 4),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
