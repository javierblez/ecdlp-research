#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8428 (ECDLP.R371.H1):
Joye-Quisquater projective Hessian addition preservation and group-law checks.

Over p in {1009, 2029} with d=5 and H_d: X^3+Y^3+Z^3 = 3*d*X*Y*Z mod p,
for each prime:
  - generates 200 deterministic random projective points on H_d (brute root
    search in one coordinate), excluding the identity O=(1:-1:0);
  - verifies the Joye-Quisquater addition formula preserves H_d for every
    arithmetic operation performed;
  - verifies neutral element O=(1:-1:0) on 200 random points;
  - verifies negation -(X:Y:Z)=(Y:X:Z): P+(-P)=O on 200 random points;
  - verifies commutativity P+Q=Q+P on 200 random pairs;
  - verifies associativity (P+Q)+R=P+(Q+R) on 200 random triples, resampling
    rare degeneracies where the addition formula would be applied to equal
    projective points (including P=Q etc.; the separate doubling formula is
    not defined when both inputs coincide); exclusion count is reported.

All equalities are checked in projective space (canonical scaling by the
first nonzero coordinate).  Emits flat timing-free scalar
ECDLP_RESULT_JSON.  Experimental finite check only; no ECDLP complexity or
security claim.
"""
import json
import random

CASES = [(1009, 5), (2029, 5)]
NUM_POINTS = 200
NUM_PAIRS = 200
NUM_TRIPLES = 200
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def is_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def canon(P, p):
    if P == (0, 0, 0):
        return None
    for c in P:
        if c % p != 0:
            inv = pow(c, -1, p)
            return tuple((u * inv) % p for u in P)
    return None


def on_hessian(P, p, d):
    X, Y, Z = P
    return (X ** 3 + Y ** 3 + Z ** 3 - 3 * d * X * Y * Z) % p == 0


def add_jq(P, Q, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    X3 = (Y1 * Y1 * X2 * Z2 - Y2 * Y2 * X1 * Z1) % p
    Y3 = (X1 * X1 * Y2 * Z2 - X2 * X2 * Y1 * Z1) % p
    Z3 = (Z1 * Z1 * X2 * Y2 - Z2 * Z2 * X1 * Y1) % p
    return (X3, Y3, Z3)


def neg_hessian(P, p):
    X, Y, Z = P
    return (Y % p, X % p, Z % p)


def find_random_points(p, d, count, seed):
    rng = random.Random(seed)
    pts = []
    seen = set()
    O = canon((1, p - 1, 0), p)
    while len(pts) < count:
        x = rng.randrange(p)
        y = rng.randrange(p)
        found = None
        rhs0 = (x * x * x + y * y * y) % p
        for z in range(p):
            if (z * z * z - 3 * d * x * y * z + rhs0) % p == 0:
                found = (x, y, z)
                break
        if found is None:
            continue
        # Use generic affine points with Z != 0 and X^3 != Y^3 so the addition
        # formula applies to inverse pairs without the all-zero output.
        if found[2] % p == 0 or (found[0] ** 3 - found[1] ** 3) % p == 0:
            continue
        c = canon(found, p)
        if c is None or c == O or c in seen:
            continue
        seen.add(c)
        pts.append(c)
    return pts


def main():
    violations = 0
    out = {
        "task_id": "T-8428",
        "theorem": "ECDLP.R371.H1",
        "points_per_prime": NUM_POINTS,
        "pairs_per_prime": NUM_PAIRS,
        "triples_per_prime": NUM_TRIPLES,
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    total_pres_checks = 0
    total_pres_ok = 0
    assoc_total = 0
    assoc_ok_total = 0
    assoc_resampled_total = 0
    all_prime_ok = True
    all_points_on_curve = True
    all_neutral_ok = True
    all_inverse_ok = True
    all_comm_ok = True
    all_assoc_ok = True
    all_pres_ok = True

    for cidx, (p, d) in enumerate(CASES):
        prime_ok = is_prime(p)
        all_prime_ok = all_prime_ok and prime_ok
        if not prime_ok:
            violations += 1
        pts = find_random_points(p, d, NUM_POINTS, 842800 + p)
        if len(pts) != NUM_POINTS or not all(on_hessian(P, p, d) for P in pts):
            all_points_on_curve = False
            violations += 1
        O = canon((1, p - 1, 0), p)
        neutral_ok = 0
        for P in pts:
            R1 = add_jq(P, O, p)
            R2 = add_jq(O, P, p)
            total_pres_checks += 2
            if on_hessian(R1, p, d) and on_hessian(R2, p, d):
                total_pres_ok += 2
            else:
                all_pres_ok = False
                violations += 1
            if canon(R1, p) == canon(P, p) and canon(R2, p) == canon(P, p):
                neutral_ok += 1
            else:
                violations += 1
        inverse_ok = 0
        for P in pts:
            Pneg = neg_hessian(P, p)
            R = add_jq(P, Pneg, p)
            total_pres_checks += 1
            if on_hessian(R, p, d):
                total_pres_ok += 1
            else:
                all_pres_ok = False
                violations += 1
            if canon(R, p) == O:
                inverse_ok += 1
            else:
                violations += 1
        rng = random.Random(842820 + p)
        comm_ok = 0
        comm_attempts = 0
        while comm_ok < NUM_PAIRS:
            comm_attempts += 1
            P = pts[rng.randrange(NUM_POINTS)]
            Q = pts[rng.randrange(NUM_POINTS)]
            if canon(P, p) == canon(Q, p):
                continue
            Rpq = add_jq(P, Q, p)
            Rqp = add_jq(Q, P, p)
            if canon(Rpq, p) is None:
                continue
            total_pres_checks += 2
            if on_hessian(Rpq, p, d) and on_hessian(Rqp, p, d):
                total_pres_ok += 2
            else:
                all_pres_ok = False
                violations += 1
            if canon(Rpq, p) == canon(Rqp, p):
                comm_ok += 1
            else:
                violations += 1
        assoc_ok = 0
        assoc_attempts = 0
        assoc_resampled = 0
        while assoc_ok < NUM_TRIPLES:
            assoc_attempts += 1
            P = pts[rng.randrange(NUM_POINTS)]
            Q = pts[rng.randrange(NUM_POINTS)]
            R = pts[rng.randrange(NUM_POINTS)]
            cP, cQ, cR = canon(P, p), canon(Q, p), canon(R, p)
            if len({cP, cQ, cR}) < 3:
                assoc_resampled += 1
                continue
            PQ = add_jq(P, Q, p)
            QR = add_jq(Q, R, p)
            cPQ = canon(PQ, p)
            cQR = canon(QR, p)
            if cPQ is None or cQR is None or cPQ == cR or cQR == cP:
                assoc_resampled += 1
                continue
            L = add_jq(PQ, R, p)
            Rt = add_jq(P, QR, p)
            total_pres_checks += 4
            for Res in (PQ, QR, L, Rt):
                if on_hessian(Res, p, d):
                    total_pres_ok += 1
                else:
                    all_pres_ok = False
                    violations += 1
            cL, cRt = canon(L, p), canon(Rt, p)
            if cL is None or cRt is None:
                assoc_resampled += 1
                continue
            if cL == cRt:
                assoc_ok += 1
            else:
                violations += 1
        all_neutral_ok = all_neutral_ok and neutral_ok == NUM_POINTS
        all_inverse_ok = all_inverse_ok and inverse_ok == NUM_POINTS
        all_comm_ok = all_comm_ok and comm_ok == NUM_PAIRS
        all_assoc_ok = all_assoc_ok and assoc_ok == NUM_TRIPLES
        assoc_total += NUM_TRIPLES
        assoc_ok_total += assoc_ok
        assoc_resampled_total += assoc_resampled

        prefix = f"p{p}"
        out[f"{prefix}_prime_ok"] = prime_ok
        out[f"{prefix}_d"] = d
        out[f"{prefix}_points_on_curve_ok"] = (
            len(pts) == NUM_POINTS and all(on_hessian(P, p, d) for P in pts)
        )
        out[f"{prefix}_neutral_ok"] = neutral_ok
        out[f"{prefix}_neutral_total"] = NUM_POINTS
        out[f"{prefix}_inverse_ok"] = inverse_ok
        out[f"{prefix}_commutativity_ok"] = comm_ok
        out[f"{prefix}_commutativity_total"] = NUM_PAIRS
        out[f"{prefix}_associativity_ok"] = assoc_ok
        out[f"{prefix}_associativity_total"] = NUM_TRIPLES
        out[f"{prefix}_associativity_degenerate_resampled"] = assoc_resampled

    out["all_primes_ok"] = all_prime_ok
    out["all_points_on_hessian_ok"] = all_points_on_curve
    out["all_neutral_law_ok"] = all_neutral_ok
    out["all_inverse_law_ok"] = all_inverse_ok
    out["all_commutativity_ok"] = all_comm_ok
    out["all_associativity_ok"] = all_assoc_ok
    out["curve_preservation_checks_ok"] = total_pres_ok
    out["curve_preservation_checks_total"] = total_pres_checks
    out["all_curve_preservation_ok"] = all_pres_ok and total_pres_ok == total_pres_checks
    out["associativity_ok_total"] = assoc_ok_total
    out["associativity_total"] = assoc_total
    out["associativity_degenerate_resampled_total"] = assoc_resampled_total
    hypothesis_ok = (
        violations == 0
        and all_prime_ok
        and all_points_on_curve
        and all_pres_ok
        and total_pres_ok == total_pres_checks
        and all_neutral_ok
        and all_inverse_ok
        and all_comm_ok
        and all_assoc_ok
    )
    out["ok"] = hypothesis_ok
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8428 Joye-Quisquater Hessian addition preservation and group-law verifier.")
    print(f"curve preservation: {total_pres_ok}/{total_pres_checks}, associativity: {assoc_ok_total}/{assoc_total}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
