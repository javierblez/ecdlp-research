#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8429 (ECDLP.R371.H2):
d-independent projective Hessian doubling preservation and scalar consistency.

Over all pairs p in {1009, 2029, 4099}, d in {2, 5, 11} on
H_d: X^3 + Y^3 + Z^3 = 3*d*X*Y*Z mod p:
  - verifies d^3 != 1 (mod p) nonsingular Hessian;
  - computes exact group order N = |H_d(F_p)| by exhaustive affine point
    counting plus the three points at infinity (p == 1 mod 3);
  - for 200 deterministic random affine points per (p,d):
      * verifies the task's d-independent doubling map
        (Y(Z^3-X^3), X(Y^3-Z^3), Z(X^3-Y^3)) lies on H_d;
      * verifies it agrees projectively with the unified Joye-Quisquater /
        Farashahi-Joye addition formula specialized to P+P:
          X3 = Y2 Z2 Z1^2 - X1 Y1 X2^2
          Y3 = X2 Y2 Y1^2 - X1 Z1 Z2^2
          Z3 = X2 Z2 X1^2 - Y1 Z1 Y2^2
        evaluated at P1=P2=P (which algebraically equals the doubling map);
      * verifies exact scalar order [N]P = O and [N-1]P = -P using
        double-and-add with the doubling map and addition formula.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only;
no ECDLP complexity or cryptographic security claim.
"""
import json
import random

PRIMES = (1009, 2029, 4099)
DS = (2, 5, 11)
NUM_POINTS = 200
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


def double_map(P, p):
    X, Y, Z = P
    X2 = (Y * (pow(Z, 3, p) - pow(X, 3, p))) % p
    Y2 = (X * (pow(Y, 3, p) - pow(Z, 3, p))) % p
    Z2 = (Z * (pow(X, 3, p) - pow(Y, 3, p))) % p
    return (X2, Y2, Z2)


def unified_add(P, Q, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    X3 = (Y2 * Z2 * Z1 * Z1 - X1 * Y1 * X2 * X2) % p
    Y3 = (X2 * Y2 * Y1 * Y1 - X1 * Z1 * Z2 * Z2) % p
    Z3 = (X2 * Z2 * X1 * X1 - Y1 * Z1 * Y2 * Y2) % p
    return (X3, Y3, Z3)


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


def group_add(P, Q, p):
    O = canon((1, p - 1, 0), p)
    cP, cQ = canon(P, p), canon(Q, p)
    if cP == O:
        return Q
    if cQ == O:
        return P
    if cP == canon(neg_hessian(Q, p), p):
        return (1, p - 1, 0)
    if cP == cQ:
        return double_map(P, p)
    U = unified_add(P, Q, p)
    if canon(U, p) is not None:
        return U
    # Rare unified-formula exceptional pair (e.g. 3-torsion shift): use the
    # differential addition formula fallback.
    return add_jq(P, Q, p)


def scalar_mul(k, P, p):
    O = (1, p - 1, 0)
    acc = O
    for bit in bin(k)[2:]:
        acc = double_map(acc, p)
        if bit == "1":
            acc = group_add(acc, P, p)
    return acc


def hessian_order(p, d, cubes):
    count = 0
    R = range(p)
    for x in R:
        cx = cubes[x]
        c3 = (3 * d * x) % p
        count += sum(1 for y in R if (cx + cubes[y] + 1 - c3 * y) % p == 0)
    # p == 1 mod 3: three distinct points at infinity with Z=0.
    return count + 3


def find_points(p, d, count, seed):
    rng = random.Random(seed)
    pts = []
    seen = set()
    O = canon((1, p - 1, 0), p)
    while len(pts) < count:
        x = rng.randrange(p)
        y = rng.randrange(p)
        rhs0 = (x * x * x + y * y * y) % p
        found = None
        for z in range(p):
            if (z * z * z - 3 * d * x * y * z + rhs0) % p == 0:
                found = (x, y, z)
                break
        if found is None:
            continue
        if found[2] % p == 0:
            continue
        c = canon(found, p)
        if c is None or c == O or c in seen:
            continue
        D = canon(double_map(c, p), p)
        if D is None:
            continue
        seen.add(c)
        pts.append(c)
    return pts


def main():
    violations = 0
    out = {
        "task_id": "T-8429",
        "theorem": "ECDLP.R371.H2",
        "points_per_case": NUM_POINTS,
        "cases_tested": len(PRIMES) * len(DS),
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_orders_ok = True
    all_doubling_ok = True
    all_scalar_ok = True
    all_nminus1_ok = True
    all_points_on_curve = True
    total_order_checks = 0
    total_order_ok = 0
    total_doubling = 0
    total_doubling_ok = 0
    total_scalar = 0
    total_scalar_ok = 0
    total_nm1 = 0
    total_nm1_ok = 0

    for p in PRIMES:
        prime_ok = is_prime(p)
        if not prime_ok or p % 3 != 1:
            violations += 1
        cubes = [pow(x, 3, p) for x in range(p)]
        for d in DS:
            smooth = (pow(d, 3, p) - 1) % p != 0
            if not smooth:
                violations += 1
            N = hessian_order(p, d, cubes)
            total_order_checks += 1
            if N > 0:
                total_order_ok += 1
            else:
                all_orders_ok = False
                violations += 1
            pts = find_points(p, d, NUM_POINTS, 842900 + p * 100 + d)
            if len(pts) != NUM_POINTS or not all(on_hessian(P, p, d) for P in pts):
                all_points_on_curve = False
                violations += 1
            O = canon((1, p - 1, 0), p)
            doubling_ok = 0
            doubling_total = 0
            scalar_ok = 0
            scalar_total = 0
            nm1_ok = 0
            nm1_total = 0
            for P in pts:
                D = double_map(P, p)
                U = unified_add(P, P, p)
                doubling_total += 1
                total_doubling += 1
                if (
                    on_hessian(D, p, d)
                    and on_hessian(U, p, d)
                    and canon(D, p) == canon(U, p)
                ):
                    doubling_ok += 1
                    total_doubling_ok += 1
                else:
                    all_doubling_ok = False
                    violations += 1
                PN = scalar_mul(N, P, p)
                scalar_total += 1
                total_scalar += 1
                if canon(PN, p) == O:
                    scalar_ok += 1
                    total_scalar_ok += 1
                else:
                    all_scalar_ok = False
                    violations += 1
                PNm1 = scalar_mul(N - 1, P, p)
                nm1_total += 1
                total_nm1 += 1
                if canon(PNm1, p) == canon(neg_hessian(P, p), p):
                    nm1_ok += 1
                    total_nm1_ok += 1
                else:
                    all_nminus1_ok = False
                    violations += 1

            prefix = f"p{p}_d{d}"
            out[f"{prefix}_prime_ok"] = prime_ok
            out[f"{prefix}_smooth_d3_ne_1_ok"] = smooth
            out[f"{prefix}_order_N"] = N
            out[f"{prefix}_doubling_matches_unified_P_plus_P_ok"] = doubling_ok
            out[f"{prefix}_doubling_total"] = doubling_total
            out[f"{prefix}_scalar_N_P_eq_O_ok"] = scalar_ok
            out[f"{prefix}_scalar_N_total"] = scalar_total
            out[f"{prefix}_scalar_Nm1_P_eq_negP_ok"] = nm1_ok

    out["all_orders_positive_ok"] = all_orders_ok
    out["order_checks_ok"] = total_order_ok
    out["order_checks_total"] = total_order_checks
    out["all_points_on_hessian_ok"] = all_points_on_curve
    out["all_doubling_unified_P_plus_P_ok"] = all_doubling_ok
    out["doubling_checks_ok"] = total_doubling_ok
    out["doubling_checks_total"] = total_doubling
    out["all_scalar_N_P_eq_O_ok"] = all_scalar_ok
    out["scalar_N_checks_ok"] = total_scalar_ok
    out["scalar_N_checks_total"] = total_scalar
    out["all_scalar_Nm1_P_eq_negP_ok"] = all_nminus1_ok
    out["scalar_Nm1_checks_ok"] = total_nm1_ok
    out["scalar_Nm1_checks_total"] = total_nm1
    out["ok"] = (
        violations == 0
        and all_orders_ok
        and all_points_on_curve
        and all_doubling_ok
        and all_scalar_ok
        and all_nminus1_ok
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8429 Hessian doubling preservation + unified P+P + [N]P=O verifier.")
    print(f"doubling: {total_doubling_ok}/{total_doubling}, [N]P=O: {total_scalar_ok}/{total_scalar}, [N-1]P=-P: {total_nm1_ok}/{total_nm1}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
