#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9018:
Anomalous curve density vs. Sato-Tate sqrt(p)/pi across
E_a : y^2 = x^3 + a*x + 1 over all primes p in [101, 509].

Part 1: For every prime p in [101, 509], sweep all nonsingular a in F_p
(4*a^3 + 27 != 0 mod p), compute #E_a(F_p) = p + 1 + sum_x legendre(x^3
+ a*x + 1, p) via a precomputed Legendre table in O(p^2), tally all
anomalous curves (#E_a = p, trace t = 1), and test whether the total
count lies in [0.55, 1.65] * sum_p sqrt(p)/pi.

Part 2: For the first 15 discovered anomalous curves (ordered by prime p,
then a), implement Smart's p-adic Hensel-lift attack over Z/p^2:
  - lift the point to Z/p^2 by Hensel-solving y (curve coefficients a,1
    kept as integers);
  - compute [p]P~ and [p]Q~ in Jacobian coordinates modulo p^2;
  - extract psi_p = (( -X*Z/Y mod p^2) / p) mod p;
  - recover k = psi_p([p]Q~) / psi_p([p]P~) mod p for 10 seeded random
    targets Q = [k]G per curve (150 solves), verifying [k_rec]G = Q.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no general ECDLP complexity or
cryptographic security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9018
P_MIN = 101
P_MAX = 509
TARGETS_PER_CURVE = 10
SMART_CURVES = 15
BAND_LOW = 0.55
BAND_HIGH = 1.65


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def legendre_table(p):
    exp = (p - 1) // 2
    leg = [0] * p
    for x in range(1, p):
        leg[x] = 1 if pow(x, exp, p) == 1 else -1
    return leg


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul_unreduced(k, P, p, a):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    m = k
    while m > 0:
        if m & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        m >>= 1
    return R


def jac_double(P, mod, A_t):
    X, Y, Z = P
    if Y == 0 or Z == 0:
        return (0, 1, 0)
    Y2 = Y * Y % mod
    S = (4 * X * Y2) % mod
    Z2 = Z * Z % mod
    Z4 = Z2 * Z2 % mod
    M = (3 * X * X + A_t * Z4) % mod
    X3 = (M * M - 2 * S) % mod
    Y4 = Y2 * Y2 % mod
    Y3 = (M * (S - X3) - 8 * Y4) % mod
    Z3 = (2 * Y * Z) % mod
    return (X3, Y3, Z3)


def jac_add(P, Q, mod, A_t):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 == 0:
        return Q
    if Z2 == 0:
        return P
    Z1s = Z1 * Z1 % mod
    Z2s = Z2 * Z2 % mod
    U1 = X1 * Z2s % mod
    U2 = X2 * Z1s % mod
    S1 = Y1 * Z2s % mod * Z2 % mod
    S2 = Y2 * Z1s % mod * Z1 % mod
    H = (U2 - U1) % mod
    R = (S2 - S1) % mod
    if H == 0:
        if R == 0:
            return jac_double(P, mod, A_t)
        return (0, 1, 0)
    H2 = H * H % mod
    H3 = H2 * H % mod
    U1H2 = U1 * H2 % mod
    X3 = (R * R - H3 - 2 * U1H2) % mod
    Y3 = (R * (U1H2 - X3) - S1 * H3) % mod
    Z3 = H * Z1 % mod * Z2 % mod
    return (X3, Y3, Z3)


def jac_mul(k, P, mod, A_t):
    R = (0, 1, 0)
    Q = P
    m = k
    while m > 0:
        if m & 1:
            R = jac_add(R, Q, mod, A_t)
        Q = jac_double(Q, mod, A_t)
        m >>= 1
    return R


def lift_point(p, a, b, x, y, mod):
    """Hensel-lift a point from E(F_p) to Z/p^2 keeping a,b as integers."""
    A_t = a % mod
    B_t = b % mod
    x_t = x % mod
    rhs = (x_t * x_t % mod * x_t + A_t * x_t + B_t) % mod
    diff = (rhs - y * y) % mod
    if diff % p != 0:
        raise RuntimeError("point does not lift")
    d1 = (diff // p) % p
    inv_2y = pow((2 * y) % p, -1, p)
    y_t = (y + p * (d1 * inv_2y % p)) % mod
    if (y_t * y_t - rhs) % mod != 0:
        raise RuntimeError("Hensel lift failed")
    return (A_t, B_t, x_t, y_t)


def psi_smart(p, a, b, x, y):
    """Smart formal log extraction (t([p]P~)/p) mod p in Z/p^2."""
    mod = p * p
    A_t, _B_t, x_t, y_t = lift_point(p, a, b, x, y, mod)
    X, Y, Z = jac_mul(p, (x_t, y_t, 1), mod, A_t)
    if Y % p == 0:
        raise RuntimeError("Y divisible by p in Smart extraction")
    t_val = (-(X * Z % mod) * pow(Y, -1, mod)) % mod
    if t_val % p != 0:
        raise RuntimeError("formal parameter not divisible by p")
    return (t_val // p) % p


def main():
    t0 = time.perf_counter()
    violations = 0

    primes = [p for p in range(P_MIN, P_MAX + 1) if is_prime(p)]
    if not primes or primes[0] != P_MIN or primes[-1] != P_MAX:
        violations += 1

    total_curves = 0
    singular_skipped = 0
    anomalous = []
    expected_sum = 0.0
    per_prime_anom = []
    print(
        "| p | nonsingular curves | anomalous | sqrt(p)/pi |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|", file=sys.stderr)
    for p in primes:
        leg = legendre_table(p)
        x2 = [x * x % p for x in range(p)]
        x3 = [x2[x] * x % p for x in range(p)]
        expected_sum += math.sqrt(p) / math.pi
        anom_here = 0
        curves_here = 0
        for a in range(p):
            if (4 * pow(a, 3, p) + 27) % p == 0:
                singular_skipped += 1
                continue
            curves_here += 1
            total_curves += 1
            s = 0
            # #E = p + 1 + sum_x legendre(x^3 + a*x + 1)
            for x in range(p):
                s += leg[(x3[x] + a * x + 1) % p]
            order = p + 1 + s
            if order == p:
                anom_here += 1
                anomalous.append((p, a))
        per_prime_anom.append((p, curves_here, anom_here))
        if anom_here:
            print(
                f"| {p} | {curves_here} | {anom_here} | "
                f"{math.sqrt(p) / math.pi:.6f} |",
                file=sys.stderr,
            )

    total_anomalous = len(anomalous)
    ratio = (total_anomalous / expected_sum
             if expected_sum > 0 else 0.0)
    lower_bound = BAND_LOW * expected_sum
    upper_bound = BAND_HIGH * expected_sum
    density_band_ok = (lower_bound <= total_anomalous <= upper_bound)
    enough_anomalous = (total_anomalous >= SMART_CURVES)
    if not enough_anomalous:
        violations += 1

    # Part 2: Smart attack on first 15 anomalous curves, 10 targets each.
    smart_results = []
    smart_total_solved = 0
    smart_all_curves_certified = True
    for ci, (p, a) in enumerate(anomalous[:SMART_CURVES]):
        b = 1
        nonsing_ok = ((4 * pow(a, 3, p) + 27 * b * b) % p != 0)
        # For b=1, G=(0,1) is always a rational nonzero point.
        G = (0, 1)
        on_curve_ok = ((G[1] * G[1] -
                        (pow(G[0], 3, p) + a * G[0] + b)) % p == 0)
        pG_ok = (ec_mul_unreduced(p, G, p, a) is None)
        pm1G_ok = (ec_mul_unreduced(p - 1, G, p, a) == ec_neg(G, p))
        psiP = psi_smart(p, a, b, G[0], G[1])
        curve_ok = (nonsing_ok and on_curve_ok and pG_ok and pm1G_ok
                    and psiP != 0)
        if not curve_ok:
            smart_all_curves_certified = False
            violations += 1
        rng = random.Random(SEED * 100000 + ci * 1000 + p)
        solved = 0
        for trial in range(TARGETS_PER_CURVE):
            k_true = rng.randrange(1, p)
            Q = ec_mul_unreduced(k_true, G, p, a)
            if Q is None or (Q[1] % p == 0):
                violations += 1
                continue
            if (Q[1] * Q[1] -
                    (pow(Q[0], 3, p) + a * Q[0] + b)) % p != 0:
                violations += 1
                continue
            psiQ = psi_smart(p, a, b, Q[0], Q[1])
            k_rec = (psiQ * pow(psiP, -1, p)) % p if psiP else -1
            if (k_rec == k_true and
                    ec_mul_unreduced(k_rec, G, p, a) == Q):
                solved += 1
            else:
                violations += 1
        if solved != TARGETS_PER_CURVE:
            smart_all_curves_certified = False
        smart_total_solved += solved
        smart_results.append({
            "idx": ci, "p": p, "a": a, "psiP": psiP,
            "solved": solved, "curve_ok": curve_ok,
        })
        print(
            f"| Smart curve {ci}: p={p}, a={a}, G=(0,1) | "
            f"psi(P)={psiP}, solved={solved}/{TARGETS_PER_CURVE}, "
            f"order_p={pG_ok} |",
            file=sys.stderr,
        )

    smart_total_targets = SMART_CURVES * TARGETS_PER_CURVE
    smart_all_150_ok = (
        len(smart_results) == SMART_CURVES
        and smart_total_solved == smart_total_targets
        and smart_all_curves_certified
    )
    hypothesis_ok = density_band_ok and smart_all_150_ok
    computation_ok = (
        violations == 0
        and len(primes) > 0
        and total_curves > 0
        and enough_anomalous
        and smart_all_150_ok
    )
    out = {
        "task": "T-9018",
        "seed": SEED,
        "p_min": P_MIN,
        "p_max": P_MAX,
        "primes_total": len(primes),
        "first_prime": primes[0],
        "last_prime": primes[-1],
        "total_curves_scanned": total_curves,
        "singular_a_skipped": singular_skipped,
        "total_anomalous": total_anomalous,
        "expected_sum_sqrt_over_pi": round(expected_sum, 6),
        "band_low": round(lower_bound, 6),
        "band_high": round(upper_bound, 6),
        "empirical_ratio": round(ratio, 6),
        "density_band_ok": density_band_ok,
        "smart_curves_tested": len(smart_results),
        "smart_targets_per_curve": TARGETS_PER_CURVE,
        "smart_total_targets": smart_total_targets,
        "smart_total_solved": smart_total_solved,
        "smart_all_150_ok": smart_all_150_ok,
        "smart_all_curves_certified_ok": smart_all_curves_certified,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "computation_ok": computation_ok,
    }
    for i, item in enumerate(smart_results):
        out.update({
            f"s{i}_p": item["p"],
            f"s{i}_a": item["a"],
            f"s{i}_psiP": item["psiP"],
            f"s{i}_solved": item["solved"],
            f"s{i}_ok": item["curve_ok"],
        })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"| total curves scanned | {total_curves} |", file=sys.stderr)
    print(
        f"| total anomalous curves | {total_anomalous} |", file=sys.stderr)
    print(
        f"| sum sqrt(p)/pi | {expected_sum:.6f} |", file=sys.stderr)
    print(
        f"| band [0.55,1.65]*sum | [{lower_bound:.6f}, "
        f"{upper_bound:.6f}] |", file=sys.stderr)
    print(
        f"| empirical ratio | {ratio:.6f} |", file=sys.stderr)
    print(
        f"| Smart attack | {smart_total_solved}/{smart_total_targets} |",
        file=sys.stderr,
    )
    print(
        f"Completed T-9018 verification in {elapsed:.3f}s; "
        f"primes={len(primes)}, curves={total_curves}, "
        f"anomalous={total_anomalous}, ratio={ratio:.6f}, "
        f"smart={smart_total_solved}/{smart_total_targets}, "
        f"verdict={out['hypothesis_verdict']}, "
        f"computation_ok={computation_ok}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
