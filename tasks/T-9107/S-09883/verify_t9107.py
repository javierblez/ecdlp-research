#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9107 (ECDLP.R388.H3):
General Semaev f_3 doubling degeneration and 3-torsion diagonal.

Across 5 prime-field curves E: y^2 = x^3 + 1 over primes p = 1 mod 3
with -4 a cube mod p (p = 1021,1051,1069,1093,1327):
  - scans all F_p roots of psi_3(x)=3x(x^3+4), checks
    f_3(x,x,x) = -psi_3(x) = 0, and for every root lifts y (all roots
    are square g(x)) and verifies 3P = O (for both signs of y);
  - samples 100 non-2-torsion points per curve and verifies exact
    x(2P) extraction from f_3(x,x,x3)=0:
      x3 = ((x^2-a)^2 - 8*b*x) / (4*(x^3+a*x+b))
    equals the group-law x-coordinate of 2P, and f_3(x,x,x3)=0;
  - checks the diagonal polynomial identity
    f_3(x,x,x3) == -4*g(x)*x3 + ((x^2-a)^2-8bx) on seeded samples.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9107
CURVES = (
    (1021, 0, 1),
    (1051, 0, 1),
    (1069, 0, 1),
    (1093, 0, 1),
    (1327, 0, 1),
)
POINTS_PER_CURVE = 100


def is_prime_trial(n):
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


def sqrt_table(p):
    sq = [None] * p
    for y in range(p):
        v = y * y % p
        if sq[v] is None:
            sq[v] = y
    return sq


def ec_add(P, Q, a, p):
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


def ec_mul(k, P, a, p):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    m = k
    while m > 0:
        if m & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        m >>= 1
    return R


def f3(a, b, x1, x2, x3, p):
    return ((x1 - x2) ** 2 * x3 * x3
            - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3
            + (x1 * x2 - a) ** 2
            - 4 * b * (x1 + x2)) % p


def psi3(a, b, x, p):
    return (3 * pow(x, 4, p) + 6 * a * x * x + 12 * b * x - a * a) % p


def main():
    t0 = time.perf_counter()
    violations = 0
    total_roots = 0
    total_root_3P = 0
    total_dbl_points = 0
    total_dbl_ok = 0
    total_diag_samples = 0
    total_diag_ok = 0
    records = []
    for idx, (p, a, b) in enumerate(CURVES):
        prime_ok = is_prime_trial(p)
        p_mod3_ok = (p % 3 == 1)
        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
        sq = sqrt_table(p)
        g = [(pow(x, 3, p) + a * x + b) % p for x in range(p)]
        # Find all F_p-roots of f3(x,x,x) = -psi3(x) = 0.
        roots = []
        for x in range(p):
            val_f3_diag = f3(a, b, x, x, x, p)
            val_psi = psi3(a, b, x, p)
            if (val_f3_diag + val_psi) % p != 0:
                violations += 1
            if val_psi == 0:
                roots.append(x)
        # For every root, find y (must lift on these curves) and check 3P=O.
        root_3p_ok = 0
        all_roots_lift = True
        for x in roots:
            y = sq[g[x]]
            if y is None:
                all_roots_lift = False
                violations += 1
                continue
            P = (x, y)
            if (P[1] * P[1] - g[x]) % p != 0:
                violations += 1
            if ec_mul(3, P, a, p) is None:
                root_3p_ok += 1
            else:
                violations += 1
            if ec_mul(3, (x, (-y) % p), a, p) is None:
                root_3p_ok += 1
            else:
                violations += 1
        # Sample non-2-torsion points and check x(2P) extraction.
        pts = []
        for x in range(p):
            if g[x] == 0:
                continue
            y = sq[g[x]]
            if y is None:
                continue
            pts.append((x, y))
            pts.append((x, (p - y) % p))
        rng = random.Random(SEED * 1000 + idx * 19 + p)
        seen = set()
        samples = []
        while len(samples) < POINTS_PER_CURVE:
            P = pts[rng.randrange(len(pts))]
            if P not in seen:
                seen.add(P)
                samples.append(P)
        dbl_ok = 0
        for P in samples:
            x, y = P
            gx = g[x]
            num = ((x * x - a) ** 2 - 8 * b * x) % p
            den = (4 * gx) % p
            x3 = num * pow(den, -1, p) % p
            if f3(a, b, x, x, x3, p) != 0:
                violations += 1
                continue
            P2 = ec_add(P, P, a, p)
            if P2 is not None and P2[0] == x3:
                dbl_ok += 1
            else:
                violations += 1
        # Check diagonal formula on random (x,x3) samples.
        diag_ok = 0
        for _ in range(POINTS_PER_CURVE):
            x = rng.randrange(p)
            x3 = rng.randrange(p)
            lhs = f3(a, b, x, x, x3, p)
            rhs = ((-4 * g[x] * x3) + ((x * x - a) ** 2 - 8 * b * x)) % p
            if lhs == rhs:
                diag_ok += 1
            else:
                violations += 1
        local_ok = (prime_ok and p_mod3_ok and disc != 0
                    and len(roots) > 0 and all_roots_lift
                    and root_3p_ok == 2 * len(roots)
                    and dbl_ok == POINTS_PER_CURVE
                    and diag_ok == POINTS_PER_CURVE)
        if not local_ok:
            violations += 1
        total_roots += len(roots)
        total_root_3P += root_3p_ok
        total_dbl_points += len(samples)
        total_dbl_ok += dbl_ok
        total_diag_samples += POINTS_PER_CURVE
        total_diag_ok += diag_ok
        records.append((p, a, b, len(roots), root_3p_ok,
                        dbl_ok, diag_ok, local_ok))

    hyp_ok = (
        violations == 0 and len(records) == 5
        and total_roots >= 5
        and total_root_3P == 2 * total_roots
        and total_dbl_ok == total_dbl_points
        and total_diag_ok == total_diag_samples
    )
    out = {
        "task": "T-9107",
        "seed": SEED,
        "curves_total": 5,
        "points_per_curve": POINTS_PER_CURVE,
        "all_prime_mod3_ok": all(is_prime_trial(c[0]) and c[0] % 3 == 1
                                 for c in CURVES),
        "all_discriminants_nonzero_ok": all(
            (4 * pow(c[1], 3, c[0]) + 27 * c[2] * c[2]) % c[0] != 0
            for c in CURVES),
        "total_psi3_roots": total_roots,
        "total_root_3P_checks_ok": total_root_3P,
        "total_doubling_points": total_dbl_points,
        "total_doubling_recovery_ok": total_dbl_ok,
        "total_diag_identity_samples": total_diag_samples,
        "total_diag_identity_ok": total_diag_ok,
        "all_3torsion_diagonal_ok": total_root_3P == 2 * total_roots,
        "all_x2P_recovery_ok": total_dbl_ok == total_dbl_points,
        "all_diag_formula_ok": total_diag_ok == total_diag_samples,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "computation_ok": violations == 0,
        "hypothesis_verdict": "verified" if hyp_ok else "falsified",
        "ok": hyp_ok,
    }
    for i, rec in enumerate(records):
        p, a, b, nr, r3, db, dg, ok = rec
        out.update({
            f"p{i}": p,
            f"roots{i}": nr,
            f"root3P_ok{i}": r3,
            f"dbl_ok{i}": db,
            f"diag_ok{i}": dg,
            f"ok{i}": ok,
        })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print("| p | psi3 roots | 3P=O checks | x(2P) recovery | "
          "diag identity | ok |", file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---|", file=sys.stderr)
    for rec in records:
        p, a, b, nr, r3, db, dg, ok = rec
        print(f"| {p} | {nr} | {r3}/{2*nr} | {db}/{POINTS_PER_CURVE} | "
              f"{dg}/{POINTS_PER_CURVE} | {ok} |", file=sys.stderr)
    print(f"Completed T-9107 in {elapsed:.3f}s; roots={total_roots}, "
          f"3P={total_root_3P}/{2*total_roots}, dbl={total_dbl_ok}/"
          f"{total_dbl_points}, diag={total_diag_ok}/{total_diag_samples}, "
          f"verdict={out['hypothesis_verdict']}, violations={violations}",
          file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if hyp_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
