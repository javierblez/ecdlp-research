#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9225 (ECDLP.R398.H3):
tangent-derivative identities for psi_3, phi_2, omega_2 and Schoof-style
division-polynomial recursion psi_1..psi_11 on NIST P-256.

Checks:
  - (f')^2 - 12*x*f = -psi_3,
  - (f')^2 - 8*x*f = phi_2,
  - f'*psi_3 - 8*f^2 = omega_2
at 100 deterministic x values in F_p, and evaluates the standard
division-polynomial recursion psi_1..psi_11 at 10 deterministic P-256
points (successive multiples of the generator) to verify
x([m]P) = x - psi_{m-1}*psi_{m+1}/psi_m^2 for all m=2..10.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9225
P256 = (1 << 256) - (1 << 224) + (1 << 192) + (1 << 96) - 1
A256 = (-3) % P256
B256 = 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
GX = 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
GY = 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
N_X_TESTS = 100
N_POINTS = 10


def on_curve(Pt, a, b, p):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def ec_add(P, Q, a, b, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, -1, p) % p
    else:
        m = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, Pt, a, b, p):
    R = None
    Q = Pt
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, b, p)
        Q = ec_add(Q, Q, a, b, p)
        k >>= 1
    return R


def eval_identities(a, b, x, p):
    f = (pow(x, 3, p) + a * x + b) % p
    fp = (3 * x * x + a) % p
    psi3 = (3 * pow(x, 4, p) + 6 * a * x * x + 12 * b * x - a * a) % p
    phi2 = (pow(x, 4, p) - 2 * a * x * x - 8 * b * x + a * a) % p
    omega2 = (pow(x, 6, p) + 5 * a * pow(x, 4, p) +
              20 * b * pow(x, 3, p) - 5 * a * a * x * x -
              4 * a * b * x - 8 * b * b - pow(a, 3, p)) % p
    id1 = ((fp * fp - 12 * x * f + psi3) % p == 0)
    id2 = ((fp * fp - 8 * x * f - phi2) % p == 0)
    id3 = ((fp * psi3 - 8 * f * f - omega2) % p == 0)
    return id1, id2, id3, f, fp, psi3, phi2, omega2


def division_values(x, y, a, b, p):
    """Evaluate psi_0..psi_11 at P=(x,y) via standard recursion."""
    psi = [0] * 12
    psi[0] = 0
    psi[1] = 1
    psi[2] = (2 * y) % p
    psi[3] = (3 * pow(x, 4, p) + 6 * a * x * x + 12 * b * x - a * a) % p
    omega2 = (pow(x, 6, p) + 5 * a * pow(x, 4, p) +
              20 * b * pow(x, 3, p) - 5 * a * a * x * x -
              4 * a * b * x - 8 * b * b - pow(a, 3, p)) % p
    psi[4] = (4 * y * omega2) % p
    inv_psi2 = pow(psi[2], -1, p)
    for n in range(2, 6):
        odd = 2 * n + 1
        psi[odd] = (psi[n + 2] * pow(psi[n], 3, p) -
                    psi[n - 1] * pow(psi[n + 1], 3, p)) % p
        even = 2 * n
        if even > 4:
            inner = (psi[n + 2] * psi[n - 1] * psi[n - 1] -
                     psi[n - 2] * psi[n + 1] * psi[n + 1]) % p
            psi[even] = (psi[n] * inv_psi2 % p) * inner % p
    return psi


def main():
    t0 = time.perf_counter()
    p = P256
    a = A256
    b = B256
    violations = 0
    G = (GX, GY)
    g_on_curve = on_curve(G, a, b, p)
    if not g_on_curve:
        violations += 1

    # 100 deterministic x values for the three polynomial identities.
    rng = random.Random(SEED)
    xs = [rng.randrange(0, p) for _ in range(N_X_TESTS)]
    id1_ok = 0
    id2_ok = 0
    id3_ok = 0
    for x in xs:
        id1, id2, id3, _, _, _, _, _ = eval_identities(a, b, x, p)
        if id1:
            id1_ok += 1
        else:
            violations += 1
        if id2:
            id2_ok += 1
        else:
            violations += 1
        if id3:
            id3_ok += 1
        else:
            violations += 1

    # 10 deterministic P-256 points: [i]G, i=1..10.
    pts = []
    cur = G
    for _ in range(N_POINTS):
        pts.append(cur)
        cur = ec_add(cur, G, a, b, p)
    points_ok = (len(pts) == N_POINTS and len(set(pts)) == N_POINTS
                 and all(on_curve(Pt, a, b, p) for Pt in pts))
    if not points_ok:
        violations += 1

    formula_checked = 0
    formula_ok = 0
    psi5_zero_checks = 0
    for Pt in pts:
        x, y = Pt
        psi = division_values(x, y, a, b, p)
        for m in range(2, 11):
            if psi[m] == 0:
                violations += 1
                continue
            x_pred = (x - psi[m - 1] * psi[m + 1] %
                      p * pow(psi[m] * psi[m] % p, -1, p)) % p
            Pm = ec_mul(m, Pt, a, b, p)
            formula_checked += 1
            if Pm is not None and Pm[0] == x_pred:
                formula_ok += 1
            else:
                violations += 1
        if psi[5] != 0:
            psi5_zero_checks += 1

    all_ok = (
        violations == 0
        and g_on_curve and points_ok
        and id1_ok == N_X_TESTS
        and id2_ok == N_X_TESTS
        and id3_ok == N_X_TESTS
        and formula_ok == N_POINTS * 9
        and formula_checked == N_POINTS * 9
    )
    out = {
        "task_id": "T-9225",
        "seed": SEED,
        "p256": str(p),
        "a256": -3,
        "p256_generator_on_curve_ok": g_on_curve,
        "x_tests": N_X_TESTS,
        "psi3_identity_ok": id1_ok,
        "phi2_identity_ok": id2_ok,
        "omega2_identity_ok": id3_ok,
        "points_checked": len(pts),
        "distinct_points_ok": len(set(pts)) == N_POINTS,
        "m_min": 2,
        "m_max": 10,
        "x_coord_formula_checked": formula_checked,
        "x_coord_formula_ok": formula_ok,
        "psi5_nonzero_points": psi5_zero_checks,
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9225 in {elapsed:.3f}s; identities={id1_ok}/{id2_ok}/"
        f"{id3_ok} of {N_X_TESTS}, points={len(pts)}, "
        f"formula={formula_ok}/{formula_checked}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
