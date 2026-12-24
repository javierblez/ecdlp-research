#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7861 (Mont-BatchInv.1 / R987).

Verifies:
1. Two-pass Montgomery batch inversion across batch sizes n = 1..64 over 5 synthetic
   prime fields F_p: exact match against pow(x, -1, p), exact 1 inversion + 3*(n-1) muls,
   and exact prefix-suffix product equivalence.
2. Modular inverse uniqueness p | (x*u1 - 1) and p | (x*u2 - 1) => p | (u1 - u2) across
   prime and composite moduli.
3. Exact cost inequalities mont_batch_strictly_cheaper (I + 3(n-1)M < n*I) and
   affine-vs-projective crossover (I + 3(n-1)M + 2nM < 12nM <-> I < (7n+3)M) across
   batch sizes and I/M ratios, plus batched affine elliptic-curve additions matching
   individual affine additions on a synthetic curve.

Emits flat timing-free ECDLP_RESULT_JSON. No named curves; no o(sqrt(r)) claim.
"""
import json


def mont_batch_inv(xs, p: int):
    """Exact 2-pass Montgomery batch inversion returning (invs, mul_count, inv_count)."""
    n = len(xs)
    if n == 0:
        return [], 0, 0
    prefs = [0] * n
    prefs[0] = xs[0] % p
    muls = 0
    for i in range(1, n):
        prefs[i] = (prefs[i - 1] * xs[i]) % p
        muls += 1
    inv_acc = pow(prefs[-1], -1, p)
    invs = 1
    out = [0] * n
    for i in range(n - 1, 0, -1):
        out[i] = (inv_acc * prefs[i - 1]) % p
        inv_acc = (inv_acc * xs[i]) % p
        muls += 2
    out[0] = inv_acc
    return out, muls, invs


def ec_add(P, Q, A: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def main():
    violations = 0
    primes = [101, 257, 1009, 65537, 2147483647]
    batch_tests = 0
    elements_inverted = 0

    # 1. Montgomery batch inversion exactness & exact 1 I + 3(n-1) M operation count
    for p in primes:
        for n in range(1, 65):
            xs = [((i * 37 + 13) % (p - 1)) + 1 for i in range(1, n + 1)]
            invs, muls, inv_cnt = mont_batch_inv(xs, p)
            batch_tests += 1
            if inv_cnt != 1 or muls != 3 * (n - 1):
                violations += 1
            for x, u in zip(xs, invs):
                elements_inverted += 1
                if (x * u) % p != 1 or u != pow(x, -1, p):
                    violations += 1

    # 2. Modular inverse uniqueness across prime & composite moduli
    uniqueness_checks = 0
    for m in [12, 15, 35, 101, 257]:
        for x in range(1, m):
            if pow(x, 1, m) == 0:
                continue
            try:
                u0 = pow(x, -1, m)
            except ValueError:
                continue
            for k1 in (-2, 0, 3):
                for k2 in (-1, 2, 5):
                    u1 = u0 + k1 * m
                    u2 = u0 + k2 * m
                    uniqueness_checks += 1
                    if (x * u1 - 1) % m != 0 or (x * u2 - 1) % m != 0 or (u1 - u2) % m != 0:
                        violations += 1

    # 3. Cost inequalities & exact affine-projective crossover
    crossover_checks = 0
    for n in range(1, 65):
        for M in (1, 2):
            for I in range(1, 160, 3):
                crossover_checks += 1
                if n >= 2 and 3 * M < I:
                    if not (I + 3 * (n - 1) * M < n * I):
                        violations += 1
                lhs = (I + 3 * (n - 1) * M + 2 * n * M) < (12 * n * M)
                rhs = I < (7 * n + 3) * M
                if lhs != rhs:
                    violations += 1

    # 4. Batched parallel affine EC addition vs individual EC addition on synthetic curve
    p_ec, A_ec, B_ec = 1009, 1, 8
    P0 = (1, 162)
    pts = [P0]
    for _ in range(31):
        pts.append(ec_add(pts[-1], P0, A_ec, p_ec))
    Q_step = pts[17]
    # Filter distinct x-coordinates for pure affine addition batch
    batch_pts = [pt for pt in pts if pt is not None and pt[0] != Q_step[0]]
    diffs = [(Q_step[0] - pt[0]) % p_ec for pt in batch_pts]
    invs, _, _ = mont_batch_inv(diffs, p_ec)
    ec_batch_checks = 0
    for pt, inv_d in zip(batch_pts, invs):
        lam = ((Q_step[1] - pt[1]) * inv_d) % p_ec
        x3 = (lam * lam - pt[0] - Q_step[0]) % p_ec
        y3 = (lam * (pt[0] - x3) - pt[1]) % p_ec
        if (x3, y3) != ec_add(pt, Q_step, A_ec, p_ec):
            violations += 1
        ec_batch_checks += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "batch_tests": batch_tests,
        "elements_inverted": elements_inverted,
        "uniqueness_checks": uniqueness_checks,
        "crossover_checks": crossover_checks,
        "ec_batch_add_checks": ec_batch_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print(
        f"T-7861 Montgomery batch inversion verifier: {batch_tests} batches ({elements_inverted} elems), "
        f"{uniqueness_checks} uniqueness, {crossover_checks} crossover, {ec_batch_checks} EC batch adds, "
        f"violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
