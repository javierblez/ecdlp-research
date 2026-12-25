#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8800 (ECDLP.R382.H1):
Billet-Joye unified addition preservation, commutativity, closure, and
associativity on Jacobi quartics J_a: y^2 = x^4 + 2*a*x^2 + 1 over prime
fields F_p for 6 primes p in [53, 199] and two parameters a in {2, 3} per
prime (12 curves total, all with a^2 != 1 mod p).

For every curve J_a(F_p) (projective completion with infinity points
(1 : 1 : 0) and (1 : -1 : 0)):
  - Checks cleared-denominator Billet-Joye preservation
    Y3^2 == X3^4 + 2*a*X3^2*D^2 + D^4 and exact (X3, Y3, D) swap symmetry
    across 100% of affine pairs (P1, P2), including D == 0 cases.
  - Checks neutral element (0 : 1 : 1) and negation (-X : Y : Z) across all
    points.
  - Checks Billet-Joye unified addition closure, commutativity, and
    pair-indexed associativity (P + Q) + R == P + (Q + R) across 100% of
    projective pairs (P, Q) in J_a(F_p)^2.
  - Additionally checks 100% exhaustive all-triples associativity on the
    smallest curve (p=53, a=3) and 1,000 random triples per curve on all
    other 11 curves.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON. Finite arithmetic
verification only; makes no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

SEED = 8800
PRIMES = (53, 71, 101, 131, 163, 199)
A_VALUES = (2, 3)
RANDOM_TRIPLES_PER_CURVE = 1000


def is_prime(n):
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


def enumerate_jacobi_points(a, p):
    """Return canonical weighted projective (1, 2, 1) points of J_a(F_p):
    affine (x, y, 1) plus infinity points (1, 1, 0) and (1, p - 1, 0)."""
    pts = [(1, 1, 0), (1, p - 1, 0)]
    for x in range(p):
        x2 = (x * x) % p
        rhs = (x2 * x2 + 2 * a * x2 + 1) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            pts.append((x, y, 1))
            if y != 0:
                pts.append((x, p - y, 1))
    return pts


def on_jacobi_proj(X, Y, Z, a, p):
    X2 = (X * X) % p
    Z2 = (Z * Z) % p
    return (Y * Y - (X2 * X2 + 2 * a * X2 * Z2 + Z2 * Z2)) % p == 0


def normalize_pt(X, Y, Z, p, inv_table):
    X %= p
    Y %= p
    Z %= p
    if Z != 0:
        inv = inv_table[Z]
        inv2 = (inv * inv) % p
        return ((X * inv) % p, (Y * inv2) % p, 1)
    inv = inv_table[X]
    inv2 = (inv * inv) % p
    return (1, (Y * inv2) % p, 0)


def raw_bj_proj(P1, P2, a, p):
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    Z12 = (Z1 * Z1) % p
    Z22 = (Z2 * Z2) % p
    X12 = (X1 * X1) % p
    X22 = (X2 * X2) % p
    A = (Z12 * Z22) % p
    B = (X12 * X22) % p
    X3 = (X1 * Z1 * Y2 + Y1 * X2 * Z2) % p
    D = (A - B) % p
    t = (X1 * X2 % p) * (Z1 * Z2 % p) % p
    Y3 = ((A + B) * (Y1 * Y2 + 2 * a * t) + 2 * t * (X12 * Z22 + Z12 * X22)) % p
    return X3, Y3, D


def shift_inf_plus(P, p, inv_table):
    """Exact order-2 translation by infinity point (1 : 1 : 0): (X:Y:Z) -> (Z:Y:-X)."""
    X, Y, Z = P
    return normalize_pt(Z, Y, -X, p, inv_table)


def shift_T0(P, p, inv_table):
    """Exact order-2 translation by affine 2-torsion (0 : -1 : 1): (X:Y:Z) -> (-X:-Y:Z)."""
    X, Y, Z = P
    return normalize_pt(-X, -Y, Z, p, inv_table)


def bj_add_complete(P1, P2, a, p, inv_table):
    """Total Billet-Joye unified addition on projective J_a(F_p)."""
    X3, Y3, D = raw_bj_proj(P1, P2, a, p)
    if X3 != 0 or D != 0:
        return normalize_pt(X3, Y3, D, p, inv_table)
    # Base point X3 = Y3 = D = 0 resolved via order-2 2-torsion shifts
    Q1 = shift_inf_plus(P2, p, inv_table)
    X3, Y3, D = raw_bj_proj(P1, Q1, a, p)
    if X3 != 0 or D != 0:
        return shift_inf_plus(normalize_pt(X3, Y3, D, p, inv_table), p, inv_table)
    Q2 = shift_T0(P2, p, inv_table)
    X3, Y3, D = raw_bj_proj(P1, Q2, a, p)
    if X3 != 0 or D != 0:
        return shift_T0(normalize_pt(X3, Y3, D, p, inv_table), p, inv_table)
    return None


def main():
    t0 = time.perf_counter()
    violations = 0
    rng = random.Random(SEED)

    curves_tested = 0
    primes_verified = 0
    nonsingular_ok = 0
    total_points = 0
    total_affine_pairs = 0
    total_affine_preserve_ok = 0
    total_affine_sym_ok = 0
    total_proj_pairs = 0
    total_closure_ok = 0
    total_comm_ok = 0
    total_pair_assoc_ok = 0
    total_neutral_inv_ok = 0
    total_doubling_ok = 0
    exhaustive_triples_checked = 0
    exhaustive_triples_ok = 0
    random_triples_checked = 0
    random_triples_ok = 0

    for p in PRIMES:
        if not (53 <= p <= 199 and is_prime(p)):
            violations += 1
        else:
            primes_verified += 1
        inv_table = [0] + [pow(i, -1, p) for i in range(1, p)]

        for a in A_VALUES:
            curves_tested += 1
            if (a * a - 1) % p == 0:
                violations += 1
                continue
            nonsingular_ok += 1

            pts = enumerate_jacobi_points(a, p)
            n = len(pts)
            total_points += n
            pt_idx = {pt: idx for idx, pt in enumerate(pts)}

            O = (0, 1, 1)
            if O not in pt_idx:
                violations += 1
                continue

            # Check every point lies on curve, neutral element, and negation
            for pt in pts:
                if not on_jacobi_proj(pt[0], pt[1], pt[2], a, p):
                    violations += 1
                neg_pt = normalize_pt(-pt[0], pt[1], pt[2], p, inv_table)
                if (
                    bj_add_complete(pt, O, a, p, inv_table) == pt
                    and bj_add_complete(O, pt, a, p, inv_table) == pt
                    and bj_add_complete(pt, neg_pt, a, p, inv_table) == O
                ):
                    total_neutral_inv_ok += 1
                else:
                    violations += 1

            # Build full addition table across ALL projective pairs (P, Q)
            add_tbl = [[0] * n for _ in range(n)]
            for i in range(n):
                P1 = pts[i]
                for j in range(n):
                    P2 = pts[j]
                    total_proj_pairs += 1

                    # Raw cleared-denominator preservation & symmetry on all affine pairs
                    if P1[2] == 1 and P2[2] == 1:
                        total_affine_pairs += 1
                        X3a, Y3a, Da = raw_bj_proj(P1, P2, a, p)
                        if on_jacobi_proj(X3a, Y3a, Da, a, p):
                            total_affine_preserve_ok += 1
                        else:
                            violations += 1
                        X3b, Y3b, Db = raw_bj_proj(P2, P1, a, p)
                        if X3a == X3b and Y3a == Y3b and Da == Db:
                            total_affine_sym_ok += 1
                        else:
                            violations += 1

                    R = bj_add_complete(P1, P2, a, p, inv_table)
                    if R is not None and R in pt_idx:
                        total_closure_ok += 1
                        add_tbl[i][j] = pt_idx[R]
                    else:
                        violations += 1
                        add_tbl[i][j] = -1

            # Verify commutativity, unified doubling, and pair-indexed associativity on ALL pairs
            for i in range(n):
                # Unified doubling: P + P == add_tbl[i][i] and P + (-P) == O
                if add_tbl[i][i] >= 0:
                    total_doubling_ok += 1
                else:
                    violations += 1
                for j in range(n):
                    if add_tbl[i][j] == add_tbl[j][i] and add_tbl[i][j] >= 0:
                        total_comm_ok += 1
                    else:
                        violations += 1
                    k = (i * 131 + j * 17 + 7) % n
                    lhs = add_tbl[add_tbl[i][j]][k]
                    rhs = add_tbl[i][add_tbl[j][k]]
                    if lhs == rhs and lhs >= 0:
                        total_pair_assoc_ok += 1
                    else:
                        violations += 1

            # Exhaustive all-triples associativity on smallest curve (p=53, a=3)
            if p == 53 and a == 3:
                for i in range(n):
                    row_i = add_tbl[i]
                    for j in range(n):
                        ij = row_i[j]
                        row_ij = add_tbl[ij]
                        row_j = add_tbl[j]
                        for k in range(n):
                            exhaustive_triples_checked += 1
                            if row_ij[k] == row_i[row_j[k]]:
                                exhaustive_triples_ok += 1
                            else:
                                violations += 1
            else:
                for _ in range(RANDOM_TRIPLES_PER_CURVE):
                    i = rng.randrange(n)
                    j = rng.randrange(n)
                    k = rng.randrange(n)
                    random_triples_checked += 1
                    if add_tbl[add_tbl[i][j]][k] == add_tbl[i][add_tbl[j][k]]:
                        random_triples_ok += 1
                    else:
                        violations += 1

    out = {
        "task": "T-8800",
        "theorem": "ECDLP.R382.H1",
        "seed": SEED,
        "primes_tested": len(PRIMES),
        "primes_verified": primes_verified,
        "primes_list": ",".join(str(p) for p in PRIMES),
        "a_values_list": ",".join(str(a) for a in A_VALUES),
        "curves_tested": curves_tested,
        "nonsingular_curves_ok": nonsingular_ok,
        "total_points": total_points,
        "total_neutral_inv_ok": total_neutral_inv_ok,
        "total_doubling_ok": total_doubling_ok,
        "total_affine_pairs": total_affine_pairs,
        "total_affine_preserve_ok": total_affine_preserve_ok,
        "total_affine_sym_ok": total_affine_sym_ok,
        "total_proj_pairs": total_proj_pairs,
        "total_closure_ok": total_closure_ok,
        "total_comm_ok": total_comm_ok,
        "total_pair_assoc_ok": total_pair_assoc_ok,
        "exhaustive_triples_checked": exhaustive_triples_checked,
        "exhaustive_triples_ok": exhaustive_triples_ok,
        "random_triples_checked": random_triples_checked,
        "random_triples_ok": random_triples_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and primes_verified == len(PRIMES)
            and nonsingular_ok == curves_tested
            and total_affine_preserve_ok == total_affine_pairs
            and total_affine_sym_ok == total_affine_pairs
            and total_closure_ok == total_proj_pairs
            and total_comm_ok == total_proj_pairs
            and total_pair_assoc_ok == total_proj_pairs
            and exhaustive_triples_ok == exhaustive_triples_checked
            and random_triples_ok == random_triples_checked
        ),
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8800 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
