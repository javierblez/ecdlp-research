#!/usr/bin/env python3
"""T-10971: Residual smoothness bias driven by small odd prime (3-torsion).

Deterministic pure-stdlib census over 40 evenly spaced 16-bit primes
(32768 < p < 65536), 100 SHA-256-seeded short Weierstrass curves per prime
(4000 curves total).

For each curve E/F_p: y^2 = x^3 + a*x + b:
  * exact #E(F_p) via Legendre-symbol table sum;
  * cross-check [N]P = O for a deterministic curve point P;
  * v3(N), v2(N), largest prime factor q of N, smooth iff q^2 < p;
  * deterministic sample cross-check that (#E divisible by 3) matches the
    psi_3 rational 3-torsion root test (psi_3(x)=3x^4+6a x^2+12b x-a^2).

Controls are EXACT per-prime conditional controls: for every prime p we
enumerate every integer in its Hasse interval [ceil(p+1-2sqrt p),
floor(p+1+2sqrt p)] and compute the exact smooth fraction conditional on
v3 class (0, 1, >=2) and, jointly, on (v2 class, v3 class).

Pre-specified decision rule (N-09405):
  (R) REFUTE if v3=0 excess 95% CI lower bound > +0.02.
  (S) SUPPORT if unmatched pooled excess CI lower bound > +0.02 while every
      3-adic stratum with n >= 300 has excess CI inside [-0.02,+0.02].
  (N) NEGATIVE if no material excess exists anywhere.
  Otherwise INCONCLUSIVE.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math
import time

N_SEEDS = 100
N_PRIMES = 40
CI_Z = 1.96


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def spf_sieve(n):
    spf = list(range(n + 1))
    spf[0] = 0
    if n >= 1:
        spf[1] = 1
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def lpf_sieve(n, spf):
    lpf = [1] * (n + 1)
    for v in range(2, n + 1):
        x = v
        best = 1
        while x > 1:
            p = spf[x]
            if p > best:
                best = p
            while x % p == 0:
                x //= p
        lpf[v] = best
    return lpf


def vtable(n, prime):
    v = [0] * (n + 1)
    x = prime
    while x <= n:
        for m in range(x, n + 1, x):
            v[m] += 1
        x *= prime
    return v


def sha_int(s):
    return int.from_bytes(hashlib.sha256(s.encode("utf-8")).digest(), "big")


def curve_params(p, i, j):
    v = sha_int(f"T-10784L|r={p}|seed={i}|attempt={j}")
    return v % p, (v // p) % p


def legendre_table(p):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    return chi


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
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
    if P == Q:
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a)
        k >>= 1
    return R


def find_first_point(p, a, b, chi):
    for x in range(p):
        fx = (x * x % p * x + a * x + b) % p
        if chi[fx] == 1:
            y = tonelli_shanks(fx, p)
            if y is not None:
                return (x, y)
    return None


def check_psi3_3torsion(p, a, b, chi):
    """Return True iff there is x in F_p with psi_3(x)=0 and f(x) square.

    This detects a rational affine point of order 3.
    """
    for x in range(p):
        x2 = x * x % p
        psi = (3 * x2 % p * x2 + 6 * a % p * x2
               + 12 * b % p * x - a * a) % p
        if psi == 0:
            fx = (x2 * x + a * x + b) % p
            if fx != 0 and chi[fx] == 1:
                return True
    return False


def wilson(x, n, z=CI_Z):
    if n == 0:
        return (0.0, 0.0, 0.0)
    ph = x / n
    denom = 1.0 + z * z / n
    center = (ph + z * z / (2.0 * n)) / denom
    half = (z / denom) * math.sqrt(ph * (1.0 - ph) / n
                                   + z * z / (4.0 * n * n))
    return (max(0.0, center - half), ph, min(1.0, center + half))


def main():
    t0 = time.time()
    all_primes = [p for p in range(32768, 65536) if is_prime(p)]
    primes = [all_primes[(i * len(all_primes)) // N_PRIMES]
              for i in range(N_PRIMES)]
    primes = sorted(set(primes))
    max_n = max(primes) + 1 + int(2 * math.sqrt(max(primes))) + 10
    spf = spf_sieve(max_n)
    lpf = lpf_sieve(max_n, spf)
    v2tab = vtable(max_n, 2)
    v3tab = vtable(max_n, 3)

    # Per-prime exact Hasse-window conditional smooth fractions.
    # q3[(p, t3)] = (smooth_count, total_count)
    q3 = {}
    q23 = {}
    q_all = {}
    hasse_bounds = {}
    for p in primes:
        lo = math.ceil(p + 1 - 2 * math.sqrt(p))
        hi = math.floor(p + 1 + 2 * math.sqrt(p))
        hasse_bounds[p] = (lo, hi)
        for t3 in (0, 1, 2):
            q3[(p, t3)] = [0, 0]
        c_all = [0, 0]
        for m in range(lo, hi + 1):
            sm = 1 if lpf[m] * lpf[m] < p else 0
            t3 = min(v3tab[m], 2)
            v2c = min(v2tab[m], 3)
            q3[(p, t3)][0] += sm
            q3[(p, t3)][1] += 1
            key = (p, v2c, t3)
            if key not in q23:
                q23[key] = [0, 0]
            q23[key][0] += sm
            q23[key][1] += 1
            c_all[0] += sm
            c_all[1] += 1
        q_all[p] = c_all

    # Global accumulators by v3 class 0,1,2(>=2) and unmatched.
    # Each stratum stores [curves, smooth, exp_smooth_sum, var_sum]
    strata = {t: [0, 0, 0.0, 0.0] for t in (0, 1, 2)}
    unmatched = [0, 0, 0, 0.0, 0.0]  # curves,smooth,ctrl_s,ctrl_n,exp...
    # Unmatched reference: aggregate exact Hasse control over all curves can
    # use exact pooled Hasse fraction per prime weighted by number of curves.
    unmatched_exp = 0.0
    unmatched_var = 0.0
    joint_exp = 0.0
    joint_var = 0.0
    joint_obs = 0
    joint_n = 0
    curve_v3_counts = {0: 0, 1: 0, 2: 0}
    curve_v2v3_cells = {}
    # sample cross-check accumulators
    cross_N_checked = 0
    cross_N_ok = 0
    cross_psi3_checked = 0
    cross_psi3_ok = 0
    cross_psi3_3div = 0
    all_in_hasse = True
    all_roots_sample_ok = True

    for pi, p in enumerate(primes):
        chi = legendre_table(p)
        xs = list(range(p))
        x3 = [(x * x % p) * x % p for x in xs]
        lo, hi = hasse_bounds[p]
        for i in range(N_SEEDS):
            j = 0
            while True:
                a, b = curve_params(p, i, j)
                if (4 * a * a * a + 27 * b * b) % p != 0:
                    break
                j += 1
            s = sum(chi[(c + a * x + b) % p] for x, c in zip(xs, x3))
            n = 1 + p + s
            if not (lo <= n <= hi):
                all_in_hasse = False
            sm = 1 if lpf[n] * lpf[n] < p else 0
            t3 = min(v3tab[n], 2)
            v2c = min(v2tab[n], 3)
            curve_v3_counts[t3] += 1
            cell = (v2c, t3)
            if cell not in curve_v2v3_cells:
                curve_v2v3_cells[cell] = [0, 0]
            curve_v2v3_cells[cell][0] += 1
            curve_v2v3_cells[cell][1] += sm

            # matched exact conditional control for this curve
            sc, tot = q3[(p, t3)]
            q = sc / tot
            var = q * (1.0 - q)
            st = strata[t3]
            st[0] += 1
            st[1] += sm
            st[2] += q
            st[3] += var
            # joint (v2 class, v3 class)
            jsc, jtot = q23.get((p, v2c, t3), (sc, tot))
            jq = jsc / jtot
            joint_n += 1
            joint_obs += sm
            joint_exp += jq
            joint_var += jq * (1.0 - jq)
            # unmatched exact Hasse expectation (uniform over Hasse window)
            asc, atot = q_all[p]
            aq = asc / atot
            unmatched_exp += aq
            unmatched_var += aq * (1.0 - aq)
            unmatched[0] += 1
            unmatched[1] += sm
            unmatched[2] += asc
            unmatched[3] += atot

            # Cross-check [N]P = O on deterministic point (every curve).
            P = find_first_point(p, a, b, chi)
            if P is not None:
                cross_N_checked += 1
                if ec_mul(n, P, p, a) is None:
                    cross_N_ok += 1
            # psi_3 rational 3-torsion root test on deterministic sample:
            # every curve with i % 20 == 0 (5 curves per prime = 200 curves)
            if i % 20 == 0:
                has3 = check_psi3_3torsion(p, a, b, chi)
                div3 = (n % 3 == 0)
                cross_psi3_checked += 1
                if has3 == div3:
                    cross_psi3_ok += 1
                if has3:
                    cross_psi3_3div += 1

    elapsed = time.time() - t0
    out = {
        "task": "T-10971",
        "primes_total": len(primes),
        "curves_total": sum(strata[t][0] for t in strata),
        "curves_per_prime": N_SEEDS,
        "all_in_hasse": all_in_hasse,
        "cross_N_checked": cross_N_checked,
        "cross_N_ok": cross_N_ok,
        "cross_psi3_checked": cross_psi3_checked,
        "cross_psi3_ok": cross_psi3_ok,
        "cross_psi3_3div": cross_psi3_3div,
        "elapsed_seconds": round(elapsed, 3),
    }

    def stats_block(name, n, smooth, exp_sum, var_sum):
        if n == 0:
            return
        phat = smooth / n
        qbar = exp_sum / n
        excess = phat - qbar
        se_obs = math.sqrt(phat * (1.0 - phat) / n) if n else 0.0
        ci_lo = excess - CI_Z * se_obs
        ci_hi = excess + CI_Z * se_obs
        z = (smooth - exp_sum) / math.sqrt(var_sum) if var_sum > 0 else 0.0
        pval = math.erfc(abs(z) / math.sqrt(2.0))
        out[f"{name}_n"] = n
        out[f"{name}_smooth"] = smooth
        out[f"{name}_curve_frac"] = round(phat, 6)
        out[f"{name}_ctrl_frac"] = round(qbar, 6)
        out[f"{name}_excess"] = round(excess, 6)
        out[f"{name}_ci_lo"] = round(ci_lo, 6)
        out[f"{name}_ci_hi"] = round(ci_hi, 6)
        out[f"{name}_z"] = round(z, 4)
        out[f"{name}_pval"] = float(f"{pval:.6g}")

    for t in (0, 1, 2):
        n, sm, ex, vr = strata[t]
        nm = f"v3_{t}" if t < 2 else "v3_ge2"
        stats_block(nm, n, sm, ex, vr)

    n_un = unmatched[0]
    sm_un = unmatched[1]
    q_un = unmatched_exp / n_un if n_un else 0.0
    ph_un = sm_un / n_un if n_un else 0.0
    un_ex = ph_un - q_un
    un_se = math.sqrt(ph_un * (1 - ph_un) / n_un) if n_un else 0.0
    un_z = ((sm_un - unmatched_exp) / math.sqrt(unmatched_var)
            if unmatched_var > 0 else 0.0)
    out["unmatched_n"] = n_un
    out["unmatched_smooth"] = sm_un
    out["unmatched_curve_frac"] = round(ph_un, 6)
    out["unmatched_ctrl_frac"] = round(q_un, 6)
    out["unmatched_excess"] = round(un_ex, 6)
    out["unmatched_ci_lo"] = round(un_ex - CI_Z * un_se, 6)
    out["unmatched_ci_hi"] = round(un_ex + CI_Z * un_se, 6)
    out["unmatched_z"] = round(un_z, 4)
    out["unmatched_pval"] = float(
        f"{math.erfc(abs(un_z) / math.sqrt(2.0)):.6g}")

    # Joint matched (v2 class, v3 class) secondary analysis.
    if joint_n:
        j_ph = joint_obs / joint_n
        j_q = joint_exp / joint_n
        j_ex = j_ph - j_q
        j_se = math.sqrt(j_ph * (1 - j_ph) / joint_n)
        j_z = ((joint_obs - joint_exp) / math.sqrt(joint_var)
               if joint_var > 0 else 0.0)
        out["joint_v2v3_n"] = joint_n
        out["joint_v2v3_excess"] = round(j_ex, 6)
        out["joint_v2v3_ci_lo"] = round(j_ex - CI_Z * j_se, 6)
        out["joint_v2v3_ci_hi"] = round(j_ex + CI_Z * j_se, 6)
        out["joint_v2v3_z"] = round(j_z, 4)

    # Pre-specified decision rule N-09405.
    v3_0 = strata[0]
    n0, s0, e0, var0 = v3_0
    p0 = s0 / n0 if n0 else 0.0
    q0 = e0 / n0 if n0 else 0.0
    ex0 = p0 - q0
    se0 = math.sqrt(p0 * (1 - p0) / n0) if n0 else 0.0
    lo0 = ex0 - CI_Z * se0
    hi0 = ex0 + CI_Z * se0
    out["v3_0_ci_lo_check"] = round(lo0, 6)

    material_unmatched = (un_ex - CI_Z * un_se) > 0.02
    all_strata_inside = True
    for t in (0, 1, 2):
        n, sm, ex, vr = strata[t]
        if n >= 300:
            ph = sm / n
            qb = ex / n
            se = math.sqrt(ph * (1 - ph) / n)
            elo = (ph - qb) - CI_Z * se
            ehi = (ph - qb) + CI_Z * se
            if not (elo >= -0.02 and ehi <= 0.02):
                all_strata_inside = False
    if lo0 > 0.02:
        verdict = "REFUTE"
    elif material_unmatched and all_strata_inside:
        verdict = "SUPPORT"
    elif not material_unmatched and all_strata_inside:
        verdict = "NEGATIVE"
    else:
        verdict = "INCONCLUSIVE"
    out["verdict"] = verdict
    out["material_unmatched"] = bool(material_unmatched)
    out["all_v3_strata_inside_equiv_margin"] = bool(all_strata_inside)
    out["ok"] = (len(primes) == N_PRIMES
                 and all_in_hasse
                 and cross_N_checked == 4000
                 and cross_N_ok == cross_N_checked
                 and cross_psi3_checked > 0
                 and cross_psi3_ok == cross_psi3_checked)
    out["support"] = (verdict == "SUPPORT")
    out["refute"] = (verdict == "REFUTE")

    print("T-10971 3-adic stratification exact-control smoothness census")
    print(f"primes={len(primes)} curves={out['curves_total']} "
          f"N_checks={cross_N_ok}/{cross_N_checked} "
          f"psi3_checks={cross_psi3_ok}/{cross_psi3_checked} "
          f"elapsed={elapsed:.2f}s verdict={verdict}")
    for key in ("unmatched", "v3_0", "v3_1", "v3_ge2", "joint_v2v3"):
        if f"{key}_excess" in out:
            print(f"{key:>10}: n={out.get(key+'_n', out.get('joint_v2v3_n'))} "
                  f"curve={out[key+'_curve_frac'] if key+'_curve_frac' in out else ''} "
                  f"excess={out[key+'_excess']:+.6f} "
                  f"CI=[{out[key+'_ci_lo']:+.6f},{out[key+'_ci_hi']:+.6f}] "
                  f"z={out.get(key+'_z','')}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
