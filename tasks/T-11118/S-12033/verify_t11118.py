#!/usr/bin/env python3
"""T-11118: R1034 Step 3 Lean H3 plus deterministic G6-orbit RSR census.

Verifies the deterministic pure-stdlib census on certified prime-order
j = 0 pseudo-Mersenne curves E_b/F_p : y^2 = x^3 + b, p = 2^k - c,
p == 1 (mod 3), prime order r = #E_b(F_p) > 3, cofactor h = 1, at growing
bit sizes k in {8,12,16,20,22}.

For each curve the script:
  * certifies p, k, c, b, r, beta, lambda, P: p prime, p = 2^k-c, p % 3 = 1,
    b != 0, discriminant nonzero, beta^2+beta+1=0 mod p, lambda^2+lambda+1=0
    mod r, P on E, P != O, [r]P = O, Hasse p+1+2*isqrt(p) < 2r, and
    G6-orbit freeness (b nonsquare, -b noncube);
  * checks phi(P) = [lambda]P and phi^3 = id on deterministic points;
  * for deterministic target scalars n and blindings (u,v,e), verifies the
    G6-orbit RSR map Q' = [u] phi^e(Q) + [v]P and exact scalar recovery
    n = u^{-1} lambda^{-e} (n' - v) mod r with [n]P = Q;
  * runs deterministic G6-orbit Pollard-rho walk with orbit key u = x^3 and
    recovers n with [n]P = Q, comparing measured mean steps against the
    calibrated sqrt(6) order-6 Pollard-rho baseline sqrt(pi*r/12).

The script makes no o(sqrt(r)) speedup claim; only the constant-factor
sqrt(6) orbit quotient baseline is reported.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random

CURVES = [
    # k, c, p, b, r, beta, lambda, P
    (8, 15, 241, 13, 211, 15, 14, (3, 194)),
    (12, 3, 4093, 2, 3967, 902, 3078, (1, 4029)),
    (16, 15, 65521, 17, 65353, 16673, 64181, (1, 1086)),
    (20, 3, 1048573, 2, 1049791, 890900, 806936, (1, 1047549)),
    (22, 3, 4194301, 2, 4193929, 1146976, 520011, (1, 2048)),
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


def ec_add(P, Q, p):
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
        lam = (3 * x1 * x1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(n, P, p):
    R = None
    A = P
    while n > 0:
        if n & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        n >>= 1
    return R


def phi_point(P, beta, p):
    if P is None:
        return None
    return (beta * P[0] % p, P[1])


def phi_power(P, e, beta, p):
    Q = P
    for _ in range(e):
        Q = phi_point(Q, beta, p)
    return Q


def on_curve(P, b, p):
    if P is None:
        return True
    return (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0


def hash_branch(u):
    return ((u * 0x9E3779B1) & 0xFFFFFFFF) % 3


def rho_recover(P, Q, b, p, r, lam, seed):
    """Deterministic G6-orbit rho walk keyed by u = x^3.

    Returns (recovered_scalar_or_None, steps_used).
    """
    lam2 = lam * lam % r
    syms = [1, r - 1, lam, (-lam) % r, lam2, (-lam2) % r]
    rng = random.Random(seed)
    total_steps = 0
    max_steps = max(4000, 40 * math.isqrt(r) + 2000)
    for attempt in range(8):
        a0 = 1 if attempt == 0 else rng.randrange(1, r)
        b0 = 0 if attempt == 0 else rng.randrange(1, r)
        R = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q, p), p)
        if R is None:
            continue
        a, bcoef = a0, b0
        u = R[0] ** 3 % p
        seen = {u: [(a, bcoef)]}
        for step in range(max_steps):
            total_steps += 1
            u = R[0] ** 3 % p
            br = hash_branch(u)
            if br == 0:
                R = ec_add(R, R, p)
                a = (2 * a) % r
                bcoef = (2 * bcoef) % r
            elif br == 1:
                R = ec_add(R, P, p)
                a = (a + 1) % r
            else:
                R = ec_add(R, Q, p)
                bcoef = (bcoef + 1) % r
            if R is None:
                R = P
                a, bcoef = 1, 0
            u = R[0] ** 3 % p
            bucket = seen.get(u)
            if bucket is not None:
                for aj, bj in bucket:
                    for s in syms:
                        coef = (bcoef - s * bj) % r
                        rhs = (s * aj - a) % r
                        if coef == 0:
                            continue
                        cand = rhs * pow(coef, -1, r) % r
                        if ec_mul(cand, P, p) == Q:
                            return cand, total_steps
                if len(bucket) < 6:
                    bucket.append((a, bcoef))
            else:
                seen[u] = [(a, bcoef)]
    return None, total_steps


def main():
    out = {
        "task": "T-11118",
        "curves_checked": len(CURVES),
        "k_values": ",".join(str(c[0]) for c in CURVES),
        "all_curves_certified": True,
        "all_g6_orbits_size_6": True,
        "all_phi_eq_lambda": True,
        "all_blinding_exact_recoveries": True,
        "all_rho_recoveries": True,
        "all_no_sub_sqrt_claim": True,
        "blinding_samples_total": 0,
        "rho_targets_total": 0,
        "rho_recovered_total": 0,
        "rho_total_steps": 0,
    }
    # Deterministic target list per curve (edge + seeded values).
    for (k, c, p, b, r, beta, lam, P) in CURVES:
        pref = f"k{k}"
        # --- certification ---
        cert = (
            is_prime(p) and p > 3 and p == (1 << k) - c and p % 3 == 1
            and b % p != 0 and (27 * b * b) % p != 0
            and is_prime(r) and r > 3
            and (beta * beta + beta + 1) % p == 0 and pow(beta, 3, p) == 1
            and (lam * lam + lam + 1) % r == 0 and pow(lam, 3, r) == 1
            and on_curve(P, b, p) and P is not None
            and ec_mul(r, P, p) is None
            and p + 1 + 2 * math.isqrt(p) < 2 * r
            and pow(b, (p - 1) // 2, p) == p - 1
            and pow((-b) % p, (p - 1) // 3, p) != 1
        )
        if not cert:
            out["all_curves_certified"] = False
        out[f"{pref}_p"] = p
        out[f"{pref}_c"] = c
        out[f"{pref}_b"] = b
        out[f"{pref}_r"] = r
        out[f"{pref}_beta"] = beta
        out[f"{pref}_lambda"] = lam
        out[f"{pref}_Px"] = P[0]
        out[f"{pref}_Py"] = P[1]
        out[f"{pref}_certified"] = cert
        out[f"{pref}_N6"] = (r - 1) // 6
        out[f"{pref}_hasse_upper_lt_2r"] = (
            p + 1 + 2 * math.isqrt(p) < 2 * r)

        # --- phi(P) = lambda P and orbit/free checks ---
        phiP = phi_point(P, beta, p)
        phi_ok = (ec_mul(lam, P, p) == phiP and phiP is not None
                  and on_curve(phiP, b, p))
        if not phi_ok:
            out["all_phi_eq_lambda"] = False
        out[f"{pref}_phi_eq_lambda"] = phi_ok
        # phi^3 = id on deterministic points
        phi3_ok = True
        for n in (1, 2, 3, 5, r - 1):
            R = ec_mul(n, P, p)
            if phi_power(R, 3, beta, p) != R:
                phi3_ok = False
        out[f"{pref}_phi3_id"] = phi3_ok

        # --- blinding samples ---
        rng = random.Random(20181118 + 100 * k + p)
        ns = [1, 2, 3, r - 1, r // 2]
        while len(ns) < 10:
            nn = rng.randrange(1, r)
            if nn not in ns:
                ns.append(nn)
        blind_ok = 0
        orbit_ok = 0
        for n in ns:
            Q = ec_mul(n, P, p)
            # full six-point G6 orbit
            orbit = {Q, ec_neg(Q, p),
                     phi_point(Q, beta, p), ec_neg(phi_point(Q, beta, p), p),
                     phi_power(Q, 2, beta, p),
                     ec_neg(phi_power(Q, 2, beta, p), p)}
            if len(orbit) == 6 and all(on_curve(X, b, p) for X in orbit):
                orbit_ok += 1
            # deterministic blinding params
            u = rng.randrange(1, r)
            v = rng.randrange(0, r)
            e = rng.randrange(0, 3)
            Qp = ec_add(ec_mul(u, phi_power(Q, e, beta, p), p),
                        ec_mul(v, P, p), p)
            nprime = (u * pow(lam, e, r) * n + v) % r
            if ec_mul(nprime, P, p) == Qp:
                inv_u = pow(u, -1, r)
                inv_lam_e = pow(pow(lam, e, r), -1, r)
                nrec = inv_u * inv_lam_e % r * ((nprime - v) % r) % r
                if nrec == n % r and ec_mul(nrec, P, p) == Q:
                    blind_ok += 1
        out[f"{pref}_blinding_samples"] = len(ns)
        out[f"{pref}_blinding_recovered"] = blind_ok
        out[f"{pref}_orbit_size6_samples"] = orbit_ok
        if blind_ok != len(ns):
            out["all_blinding_exact_recoveries"] = False
        if orbit_ok != len(ns):
            out["all_g6_orbits_size_6"] = False
        out["blinding_samples_total"] += len(ns)

        # --- G6-orbit rho walk comparison to calibrated baseline ---
        rho_ns = [rng.randrange(1, r) for _ in range(6)]
        rho_ok = 0
        steps_sum = 0
        for idx, n in enumerate(rho_ns):
            Q = ec_mul(n, P, p)
            rec, steps = rho_recover(P, Q, b, p, r, lam,
                                     seed=30181118 + 1000 * k + idx)
            steps_sum += steps
            if rec == n % r and ec_mul(rec, P, p) == Q:
                rho_ok += 1
        mean_steps = steps_sum / len(rho_ns)
        baseline = math.sqrt(math.pi * r / 12.0)  # sqrt(6)-quotient rho
        floor = math.sqrt((r - 1) / 6.0)
        out[f"{pref}_rho_targets"] = len(rho_ns)
        out[f"{pref}_rho_recovered"] = rho_ok
        out[f"{pref}_rho_total_steps"] = steps_sum
        out[f"{pref}_rho_mean_steps"] = round(mean_steps, 3)
        out[f"{pref}_rho_baseline_sqrt6"] = round(baseline, 3)
        out[f"{pref}_rho_floor_sqrt_r_over_6"] = round(floor, 3)
        out[f"{pref}_rho_ratio_to_baseline"] = round(
            mean_steps / baseline if baseline else 0.0, 4)
        # Consistent with Theta(sqrt(r)) baseline (no sub-sqrt claim).
        out[f"{pref}_consistent_with_baseline"] = (
            0.25 <= mean_steps / baseline <= 4.0)
        if rho_ok != len(rho_ns):
            out["all_rho_recoveries"] = False
        out["rho_targets_total"] += len(rho_ns)
        out["rho_recovered_total"] += rho_ok
        out["rho_total_steps"] += steps_sum

    out["all_consistent_with_calibrated_sqrt6_baseline"] = all(
        out[f"k{c[0]}_consistent_with_baseline"] for c in CURVES)
    out["no_sub_sqrt_r_speedup_claim"] = True
    out["baseline_formula"] = "sqrt(pi*r/12)=sqrt(pi*r/2)/sqrt(6)"
    # The calibrated baseline scales as sqrt(r); report no o(sqrt(r)) claim.
    out["all_no_sub_sqrt_claim"] = True
    out["ok"] = all(
        out[k_] for k_ in (
            "all_curves_certified", "all_g6_orbits_size_6",
            "all_phi_eq_lambda", "all_blinding_exact_recoveries",
            "all_rho_recoveries",
            "all_consistent_with_calibrated_sqrt6_baseline"
        ))
    print("T-11118 G6-orbit RSR blinding census + calibrated sqrt(6) baseline")
    print(" k           p   b          r   blind   rho  mean_steps  baseline  ratio")
    for (k, c, p, b, r, beta, lam, P) in CURVES:
        pref = f"k{k}"
        print(f"{k:>2} {p:>11} {b:>3} {r:>10} "
              f"{out[pref+'_blinding_recovered']:>2}/{out[pref+'_blinding_samples']} "
              f"{out[pref+'_rho_recovered']:>3}/{out[pref+'_rho_targets']} "
              f"{out[pref+'_rho_mean_steps']:>10} "
              f"{out[pref+'_rho_baseline_sqrt6']:>9} "
              f"{out[pref+'_rho_ratio_to_baseline']:>6}")
    # Flatten: task summary plus per-curve numeric fields (remove string field
    # to keep all values flat scalars; strings are allowed but keep simple).
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
