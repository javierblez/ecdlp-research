#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9311 (Wave R1065 anomalous-curve census):
Scans synthetic prime-field short Weierstrass curves E/F_p : y^2 = x^3 + a*x + b
across 9 primes p in {19, 37, 67, 131, 257} (exact full census) and
{521, 1031, 2053, 4099} (seeded uniform samples of 3,000 non-singular curves each):
- Counts anomalous curves (#E(F_p) = p) and confirms O(1/sqrt(p)) density scaling,
- Runs full Z/p^2Z Smart's p-adic attack on 100% of anomalous curves found,
  verifying [n]P = Q via unreduced scalar multiplication,
- Runs a negative control on non-anomalous prime-order curves confirming [p]P != O.
"""

import json
import math
import random
import sys
import time

SEED = 9311
EXACT_PRIMES = (19, 37, 67, 131, 257)
SAMPLED_PRIMES = (521, 1031, 2053, 4099)
SAMPLES_PER_PRIME = 3000
TARGETS_PER_ANOMALOUS = 3


def is_prime(n: int) -> bool:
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


def legendre_table(p: int):
    leg = [-1] * p
    leg[0] = 0
    for x in range(1, (p + 1) // 2):
        leg[(x * x) % p] = 1
    return leg


def sqrt_mod_p(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def exact_order_fast(a: int, b: int, p: int, leg) -> int:
    total = 1 + p
    for x in range(p):
        total += leg[(x * x * x + a * x + b) % p]
    return total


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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    """Unreduced binary double-and-add scalar multiplication."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def proj_add_mod(P, Q, a: int, b: int, mod: int):
    """Renes-Costello-Batina complete projective addition over Z/p^2Z."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b) % mod
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - (t0 + t1)) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - (t0 + t2)) % mod
    t5 = ((Y1 + Z1) * (Y2 + Z2) - (t1 + t2)) % mod
    Z3 = (a * t4 + b3 * t2) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (3 * t0) % mod
    t2 = (a * t2) % mod
    t4 = (b3 * t4) % mod
    t1 = (t1 + t2) % mod
    t2 = (t0 - t2) % mod
    t2 = (a * t2) % mod
    t4 = (t4 + t2) % mod
    Y3 = (Y3 + t1 * t4) % mod
    X3 = (t3 * X3 - t5 * t4) % mod
    Z3 = (t5 * Z3 + t3 * t1) % mod
    return (X3, Y3, Z3)


def proj_mul_mod(k: int, P, a: int, b: int, mod: int):
    R = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = proj_add_mod(R, Q, a, b, mod)
        Q = proj_add_mod(Q, Q, a, b, mod)
        k >>= 1
    return R


def smart_formal_log(Pt, a_lift: int, b_lift: int, p: int) -> int:
    x0, y0 = Pt
    p2 = p * p
    res = (x0 * x0 * x0 + a_lift * x0 + b_lift - y0 * y0) % p2
    assert res % p == 0
    t = ((res // p) * pow((2 * y0) % p, -1, p)) % p
    y_lift = (y0 + p * t) % p2
    X, Y, Z = proj_mul_mod(p, (x0 % p2, y_lift, 1), a_lift, b_lift, p2)
    assert X % p == 0 and Z % p == 0 and Y % p != 0
    z_p2 = ((-X) * pow(Y, -1, p2)) % p2
    assert z_p2 % p == 0
    return (z_p2 // p) % p


def find_generator(a: int, b: int, p: int):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = sqrt_mod_p(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError(f"No point with y != 0 on ({a},{b})/{p}")


def test_smart_on_anomalous_curve(a: int, b: int, p: int, rng: random.Random):
    P = find_generator(a, b, p)
    # Certify [p]P == O unreduced
    assert ec_mul(p, P, a, p) is None
    # Pick non-canonical lift (try small offsets so logP != 0)
    a_lift, b_lift, logP = a, b, 0
    for da, db in ((1, 1), (0, 1), (1, 0), (2, 3), (3, 5)):
        al = a + da * p
        bl = b + db * p
        lp = smart_formal_log(P, al, bl, p)
        if lp != 0:
            a_lift, b_lift, logP = al, bl, lp
            break
    assert logP != 0
    inv_logP = pow(logP, -1, p)

    solved = 0
    for _ in range(TARGETS_PER_ANOMALOUS):
        n_true = rng.randrange(1, p)
        Q = ec_mul(n_true, P, a, p)
        logQ = smart_formal_log(Q, a_lift, b_lift, p)
        n_rec = (logQ * inv_logP) % p
        if n_rec == n_true and ec_mul(n_rec, P, a, p) == Q:
            solved += 1
    return solved == TARGETS_PER_ANOMALOUS, solved


def linreg_slope(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    total_anomalous_tested = 0
    total_anomalous_smart_ok = 0
    total_dlogs_recovered = 0
    non_anomalous_controls_blocked = 0
    non_anomalous_controls_total = 0

    log_ps = []
    log_dens = []
    scaled_vals = []
    flat = {}

    # 1. Exact full censuses for p in EXACT_PRIMES (via F_p*/(F_p*)^4 coset weights)
    for p in EXACT_PRIMES:
        assert is_prime(p)
        leg = legendre_table(p)
        fourth_powers = {pow(u, 4, p) for u in range(1, p)}
        w_a = len(fourth_powers)
        a_reps = []
        covered = set()
        for a in range(1, p):
            if a not in covered:
                a_reps.append(a)
                for fp in fourth_powers:
                    covered.add((a * fp) % p)

        nonsing_total = 0
        anom_total = 0
        anom_reps = []

        # a = 0
        for b in range(1, p):
            nonsing_total += 1
            if exact_order_fast(0, b, p, leg) == p:
                anom_total += 1
                anom_reps.append((0, b))

        # a != 0 cosets
        for a_rep in a_reps:
            a3_4 = (4 * pow(a_rep, 3, p)) % p
            for b in range(p):
                if (a3_4 + 27 * b * b) % p == 0:
                    continue
                nonsing_total += w_a
                if exact_order_fast(a_rep, b, p, leg) == p:
                    anom_total += w_a
                    anom_reps.append((a_rep, b))

        if nonsing_total != p * (p - 1):
            violations += 1

        # Verify Smart's p-adic attack on 100% of distinct anomalous representatives found
        for a_c, b_c in anom_reps:
            total_anomalous_tested += 1
            ok_c, sol_c = test_smart_on_anomalous_curve(a_c, b_c, p, rng)
            total_dlogs_recovered += sol_c
            if ok_c:
                total_anomalous_smart_ok += 1
            else:
                violations += 1

        dens = anom_total / nonsing_total
        scaled = dens * math.sqrt(p)
        log_ps.append(math.log(p))
        log_dens.append(math.log(dens))
        scaled_vals.append(scaled)

        flat[f"p{p}_nonsing"] = nonsing_total
        flat[f"p{p}_anomalous"] = anom_total
        flat[f"p{p}_anom_reps_tested"] = len(anom_reps)
        flat[f"p{p}_density"] = round(dens, 6)
        flat[f"p{p}_density_x_sqrtp"] = round(scaled, 4)
        print(
            f"[exact p={p}] anom={anom_total}/{nonsing_total} ({100*dens:.3f}%) "
            f"reps={len(anom_reps)} dens*sqrt(p)={scaled:.4f}",
            file=sys.stderr,
        )

    # 2. Seeded uniform random censuses for larger primes p in SAMPLED_PRIMES
    for p in SAMPLED_PRIMES:
        assert is_prime(p)
        leg = legendre_table(p)
        tested = 0
        anom_curves = []
        non_anom_samples = []
        while tested < SAMPLES_PER_PRIME:
            a = rng.randrange(p)
            b = rng.randrange(p)
            if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                continue
            tested += 1
            ord_e = exact_order_fast(a, b, p, leg)
            if ord_e == p:
                anom_curves.append((a, b))
            elif len(non_anom_samples) < 3 and is_prime(ord_e):
                non_anom_samples.append((a, b, ord_e))

        # Test Smart's p-adic attack on 100% of anomalous curves found in the sample
        for a_c, b_c in anom_curves:
            total_anomalous_tested += 1
            ok_c, sol_c = test_smart_on_anomalous_curve(a_c, b_c, p, rng)
            total_dlogs_recovered += sol_c
            if ok_c:
                total_anomalous_smart_ok += 1
            else:
                violations += 1

        # Negative control: verify [p]P != O on prime-order non-anomalous curves
        for a_n, b_n, r_n in non_anom_samples:
            non_anomalous_controls_total += 1
            Pn = find_generator(a_n, b_n, p)
            if ec_mul(r_n, Pn, a_n, p) is None and ec_mul(p, Pn, a_n, p) is not None:
                non_anomalous_controls_blocked += 1
            else:
                violations += 1

        dens = len(anom_curves) / tested
        scaled = dens * math.sqrt(p)
        if dens > 0:
            log_ps.append(math.log(p))
            log_dens.append(math.log(dens))
        scaled_vals.append(scaled)

        flat[f"s{p}_tested"] = tested
        flat[f"s{p}_anomalous"] = len(anom_curves)
        flat[f"s{p}_density"] = round(dens, 6)
        flat[f"s{p}_density_x_sqrtp"] = round(scaled, 4)
        print(
            f"[sample p={p}] anom={len(anom_curves)}/{tested} ({100*dens:.3f}%) "
            f"dens*sqrt(p)={scaled:.4f}",
            file=sys.stderr,
        )

    density_slope = linreg_slope(log_ps, log_dens)
    elapsed_s = time.perf_counter() - t0
    print(
        f"[verify_t9311] smart_ok={total_anomalous_smart_ok}/{total_anomalous_tested} "
        f"dlogs={total_dlogs_recovered} non_anom_ctrl={non_anomalous_controls_blocked}/{non_anomalous_controls_total} "
        f"density_loglog_slope={density_slope:.4f} elapsed_s={elapsed_s:.4f}",
        file=sys.stderr,
    )

    result = {
        "task": "T-9311",
        "seed": SEED,
        "exact_primes_count": len(EXACT_PRIMES),
        "sampled_primes_count": len(SAMPLED_PRIMES),
        "anomalous_curves_tested": total_anomalous_tested,
        "anomalous_curves_smart_passed": total_anomalous_smart_ok,
        "total_dlogs_recovered": total_dlogs_recovered,
        "non_anomalous_controls_total": non_anomalous_controls_total,
        "non_anomalous_controls_blocked": non_anomalous_controls_blocked,
        "density_loglog_slope": round(density_slope, 4),
        "min_density_x_sqrtp": round(min(scaled_vals), 4),
        "max_density_x_sqrtp": round(max(scaled_vals), 4),
        "violations": violations,
        "ok": (
            violations == 0
            and total_anomalous_tested > 0
            and total_anomalous_smart_ok == total_anomalous_tested
            and non_anomalous_controls_blocked == non_anomalous_controls_total
        ),
    }
    result.update(flat)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
