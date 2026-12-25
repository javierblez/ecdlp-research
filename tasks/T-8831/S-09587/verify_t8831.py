#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8831:
Smart's p-adic anomalous-curve ECDLP solver (100% exact O(log p) recovery
and lift-invariance across 10 verified anomalous curves spanning p from
10^3 to > 2*10^9).

Constructs 10 explicit anomalous curves E/F_p: y^2 = x^3 + a*x + b with
exact group order #E(F_p) = p (1 small search curve at p=1009 + 9 CM curves
with D in {11, 19, 43, 67}, 4p = 1 + D*m^2), spanning 10^3 to > 2*10^9:
  - Certifies p prime, smooth discriminant 4a^3 + 27b^2 != 0 (mod p),
    unreduced [p]P == O and [p-1]P == -P (proving #E(F_p) = p by Lagrange
    + Hasse bound |p+1-#E| <= 2*sqrt(p)), plus direct point-count
    cross-check on all curves with p < 20000.
  - Implements Hensel lifting to Z/p^2Z and complete projective RCB Alg 1
    scalar multiplication [p]P_tilde over Z/p^2Z (division-free, valid on
    the kernel of reduction E_1(Z/p^2Z)), evaluating Smart's p-adic
    elliptic logarithm psi(R) = -(X_p / p) * Y_p^{-1} (mod p).
  - Solves 50 seeded random ECDLP instances per curve (500 instances total)
    under two independent non-canonical lifts (a1, b1) != (a2, b2),
    verifying 100% exact k recovery, 100% [k]P == Q, and 100% lift
    invariance k1 == k2.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON (per-curve mean
runtimes printed to stderr table only).
"""
import json
import random
import sys
import time

SEED = 8831
TRIALS_PER_CURVE = 50


def is_prime(n):
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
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
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def rcb_add(P1, P2, a, b3, mod):
    """Complete projective addition (Renes-Costello-Batina 2016 Alg 1) over Z/mod Z.
    Valid for all pairs including doubling, infinity, and formal-group kernel points."""
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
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
    t1 = (3 * t0 + a * t2) % mod
    t4 = (b3 * t4 + a * (t0 - a * t2)) % mod
    Y3 = (Y3 + t1 * t4) % mod
    X3 = (t3 * X3 - t5 * t4) % mod
    Z3 = (t5 * Z3 + t3 * t1) % mod
    return (X3, Y3, Z3)


def rcb_mul_unreduced(k, P, a, b, mod):
    """Unreduced binary double-and-add projective scalar multiplication over Z/mod Z."""
    b3 = (3 * b) % mod
    res = (0, 1, 0)
    addend = P
    n = k
    while n > 0:
        if n & 1:
            res = rcb_add(res, addend, a, b3, mod)
        addend = rcb_add(addend, addend, a, b3, mod)
        n >>= 1
    return res


def proj_to_aff(Q, p):
    X, Y, Z = Q
    if Z % p == 0:
        return None
    invZ = pow(Z % p, -1, p)
    return ((X * invZ) % p, (Y * invZ) % p)


def direct_point_count(a, b, p):
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def find_cm_anomalous(D, j_val, m_start):
    """Find prime p = (1 + D * m^2) / 4 (m >= m_start, odd) and anomalous curve
    E/F_p with j(E) = j_val and #E(F_p) = p."""
    m = m_start | 1
    while True:
        p = (1 + D * m * m) // 4
        if p > 100 and is_prime(p) and (1728 - j_val) % p != 0:
            k = (j_val * pow((1728 - j_val) % p, -1, p)) % p
            a0 = (3 * k) % p
            b0 = (2 * k) % p
            d = 2
            while pow(d, (p - 1) // 2, p) != p - 1:
                d += 1
            for a, b in ((a0, b0), ((a0 * d * d) % p, (b0 * d * d * d) % p)):
                if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                    continue
                for x in range(1, 500):
                    y = tonelli_shanks(x * x * x + a * x + b, p)
                    if y is not None and y != 0:
                        P = (x, y, 1)
                        pP = rcb_mul_unreduced(p, P, a, b, p)
                        if pP[2] % p == 0:
                            return (p, a, b, (x, y), f"CM(D={D})")
                        break
        m += 2


def hensel_lift_point(pt, at, bt, p, p2):
    """Lift P = (x0, y0) in E(F_p) to E_tilde(Z/p^2Z) keeping x = x0."""
    x0, y0 = pt
    diff = (x0 * x0 * x0 + at * x0 + bt - y0 * y0) % p2
    assert diff % p == 0
    rem = diff // p
    t = (rem * pow((2 * y0) % p, -1, p)) % p
    yt = (y0 + t * p) % p2
    assert (yt * yt - (x0 * x0 * x0 + at * x0 + bt)) % p2 == 0
    return (x0, yt, 1)


def smart_psi(pt, at, bt, p, p2):
    """Evaluate Smart's p-adic elliptic logarithm psi(R) = -x(p*R_tilde)/y(p*R_tilde) mod p
    using projective [p]R_tilde = (X_p : Y_p : Z_p) over Z/p^2Z:
      psi(R) = -(X_p / p) * Y_p^{-1} (mod p)."""
    Rt = hensel_lift_point(pt, at, bt, p, p2)
    pR = rcb_mul_unreduced(p, Rt, at, bt, p2)
    Xp, Yp, Zp = pR
    if Xp % p != 0 or Zp % p != 0 or Yp % p == 0:
        return None
    return (-(Xp // p) * pow(Yp % p, -1, p)) % p


def pick_two_noncanonical_lifts(a, b, P, p):
    """Choose two distinct non-canonical lifts (a1, b1) != (a2, b2) mod p^2 with psi(P) != 0."""
    p2 = p * p
    lifts = []
    for ca, cb in ((1, 2), (3, 5), (7, 11), (13, 17), (19, 23)):
        at = (a + ca * p) % p2
        bt = (b + cb * p) % p2
        psiP = smart_psi(P, at, bt, p, p2)
        if psiP is not None and psiP != 0:
            lifts.append((at, bt, psiP))
            if len(lifts) == 2:
                return lifts[0], lifts[1]
    raise RuntimeError(f"Failed to find two non-canonical lifts for p={p}")


def main():
    t0 = time.perf_counter()
    violations = 0

    # Construct 10 verified anomalous curves spanning 10^3 to > 2*10^9
    curves = []
    # Curve 0: explicit small search curve p=1009, a=2, b=45 (#E = 1009)
    p0, a0, b0 = 1009, 2, 45
    P0 = None
    for x in range(1, p0):
        y = tonelli_shanks(x * x * x + a0 * x + b0, p0)
        if y is not None and y != 0:
            P0 = (x, y)
            break
    curves.append((p0, a0, b0, P0, "search"))

    # Curves 1..9: CM anomalous curves across orders of magnitude 10^3 .. > 2*10^9
    cm_specs = (
        (11, -32768, 21),         # ~1.2e3
        (11, -32768, 61),         # ~1.3e4
        (19, -884736, 151),       # ~1.6e5
        (11, -32768, 601),        # ~1.0e6
        (19, -884736, 1501),      # ~1.1e7
        (11, -32768, 6001),       # ~9.9e7
        (67, -147197952000, 3001),# ~1.5e8 (> 10^8)
        (19, -884736, 15001),     # ~1.1e9 (> 10^9)
        (43, -884736000, 15001),  # ~2.4e9 (> 2e9)
    )
    for D, jv, ms in cm_specs:
        curves.append(find_cm_anomalous(D, jv, ms))

    rng = random.Random(SEED)
    out = {
        "task": "T-8831",
        "seed": SEED,
        "curves_count": len(curves),
        "trials_per_curve": TRIALS_PER_CURVE,
        "no_ecdlp_security_claim": True,
    }

    total_solved = 0
    total_lift_agree = 0
    total_direct_checks = 0
    primes_gt_1e7 = 0
    primes_gt_1e8 = 0

    print(
        "| ID | Source | p | bits | a | b | Solves | Lift Agree | Mean ms/solve |",
        file=sys.stderr,
    )
    print("|---:|---|---:|---:|---:|---:|---:|---:|---:|", file=sys.stderr)

    for cid, (p, a, b, P, src) in enumerate(curves):
        p_ok = is_prime(p)
        smooth_ok = ((4 * pow(a, 3, p) + 27 * b * b) % p != 0)
        on_ok = ((P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0)
        # Certify exact order p via unreduced [p]P = O and [p-1]P = -P (Hasse bound implies #E = p)
        pP = rcb_mul_unreduced(p, (P[0], P[1], 1), a, b, p)
        pm1P = proj_to_aff(rcb_mul_unreduced(p - 1, (P[0], P[1], 1), a, b, p), p)
        order_p_ok = (pP[2] % p == 0 and pm1P == (P[0], (-P[1]) % p))
        if p < 20000:
            cnt = direct_point_count(a, b, p)
            if cnt == p:
                total_direct_checks += 1
            else:
                violations += 1
                order_p_ok = False
        if not (p_ok and smooth_ok and on_ok and order_p_ok):
            violations += 1
        if p > 10**7:
            primes_gt_1e7 += 1
        if p > 10**8:
            primes_gt_1e8 += 1

        p2 = p * p
        (a1, b1, psiP1), (a2, b2, psiP2) = pick_two_noncanonical_lifts(a, b, P, p)
        distinct_lifts_ok = ((a1, b1) != (a2, b2) and a1 % p == a and b1 % p == b and a2 % p == a and b2 % p == b)
        if not distinct_lifts_ok:
            violations += 1

        inv_psiP1 = pow(psiP1, -1, p)
        inv_psiP2 = pow(psiP2, -1, p)

        solved_c = 0
        agree_c = 0
        t_c0 = time.perf_counter()

        for _ in range(TRIALS_PER_CURVE):
            k_true = rng.randrange(1, p)
            Q = proj_to_aff(rcb_mul_unreduced(k_true, (P[0], P[1], 1), a, b, p), p)
            psiQ1 = smart_psi(Q, a1, b1, p, p2)
            psiQ2 = smart_psi(Q, a2, b2, p, p2)
            if psiQ1 is None or psiQ2 is None:
                violations += 1
                continue
            k1 = (psiQ1 * inv_psiP1) % p
            k2 = (psiQ2 * inv_psiP2) % p
            # Verify k1 == k_true, [k1]P == Q, and lift invariance k1 == k2
            Q_check = proj_to_aff(rcb_mul_unreduced(k1, (P[0], P[1], 1), a, b, p), p)
            if k1 == k_true and Q_check == Q:
                solved_c += 1
                total_solved += 1
            else:
                violations += 1
            if k1 == k2:
                agree_c += 1
                total_lift_agree += 1
            else:
                violations += 1

        t_c_ms = (time.perf_counter() - t_c0) * 1000.0 / (2 * TRIALS_PER_CURVE)
        print(
            f"| {cid} | {src} | {p} | {p.bit_length()} | {a} | {b} | {solved_c}/{TRIALS_PER_CURVE} | {agree_c}/{TRIALS_PER_CURVE} | {t_c_ms:.3f} |",
            file=sys.stderr,
        )

        out.update({
            f"c{cid}_p": p,
            f"c{cid}_a": a,
            f"c{cid}_b": b,
            f"c{cid}_order_p_ok": order_p_ok,
            f"c{cid}_distinct_lifts_ok": distinct_lifts_ok,
            f"c{cid}_solved_ok": solved_c,
            f"c{cid}_lift_agree_ok": agree_c,
        })

    total_instances = len(curves) * TRIALS_PER_CURVE
    out.update({
        "direct_count_small_curves_ok": total_direct_checks,
        "primes_gt_1e7_count": primes_gt_1e7,
        "primes_gt_1e8_count": primes_gt_1e8,
        "total_instances": total_instances,
        "total_solved_ok": total_solved,
        "total_lift_agree_ok": total_lift_agree,
        "hypothesis_verdict": "verified" if (violations == 0 and total_solved == total_instances and total_lift_agree == total_instances) else "falsified",
        "violations": violations,
        "ok": (
            violations == 0
            and total_solved == total_instances
            and total_lift_agree == total_instances
            and primes_gt_1e7 >= 3
            and primes_gt_1e8 >= 2
        ),
    })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8831 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
