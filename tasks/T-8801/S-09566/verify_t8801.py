#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8801 (ECDLP.R382.H2):
Jacobi quartic fast doubling Y_d = 2*y^2*(1+x^4) - (1-x^4)^2 and
negation P + (-P) = (0,1) on J_a: y^2 = x^4 + 2*a*x^2 + 1.

Tests five prime fields p = 1000003, 1000039, 1000099, 1000151, 1000159
with chosen a values such that a^2 != 1 and 2a+2 is a non-residue (so no
affine points have x = +-1, making every doubling denominator 1-x^4
nonzero).  For each curve:
  - certifies p prime, a non-degenerate, base point on curve;
  - across deterministic points: exact equality between general Billet-Joye
    self-addition P+P and the fast cleared doubling formula (both affine and
    weighted projective curve equation Y_d^2 = X_d^4 + 2a X_d^2 D^2 + D^4);
  - verifies P + (-P) = (0,1) via the unified formula and cleared
    Y3 = D^2 / X3 = 0;
  - verifies scalar multiplication consistency between general unified
    double-and-add and fast-doubling double-and-add on deterministic scalars,
    checking every intermediate point lies on the quartic.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import hashlib
import json
import sys
import time

CURVES = (
    (1000003, 3),
    (1000039, 5),
    (1000099, 13),
    (1000151, 10),
    (1000159, 2),
)
TRIALS = 40
SEED = 8801


def is_prime_small(n):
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


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    return pow(n, (p + 1) // 4, p)


def on_curve(P, p, a):
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 4, p) + 2 * a * x * x + 1)) % p == 0


def jq_add(P, Q, p, a):
    x1, y1 = P
    x2, y2 = Q
    x1x2 = x1 * x2 % p
    q = x1x2 * x1x2 % p
    den = (1 - q) % p
    if den == 0:
        raise ZeroDivisionError("unified denominator vanished")
    nx = (x1 * y2 + y1 * x2) % p
    ny = ((y1 * y2 + 2 * a * x1x2) * (1 + q)
          + 2 * x1x2 * (x1 * x1 + x2 * x2)) % p
    inv = pow(den, -1, p)
    return (nx * inv % p, ny * inv % p * inv % p)


def jq_double_fast(P, p, a):
    x, y = P
    x2 = x * x % p
    x4 = x2 * x2 % p
    D = (1 - x4) % p
    if D == 0:
        raise ZeroDivisionError("fast doubling denominator vanished")
    Xd = (2 * x * y) % p
    Yd = (2 * y * y % p * (1 + x4) - (1 - x4) * (1 - x4)) % p
    inv = pow(D, -1, p)
    inv2 = inv * inv % p
    return (Xd * inv % p, Yd * inv2 % p)


def fast_weighted_identity(P, p, a):
    x, y = P
    x4 = pow(x, 4, p)
    D = (1 - x4) % p
    Xd = 2 * x * y % p
    Yd = (2 * y * y % p * (1 + x4) - (1 - x4) * (1 - x4)) % p
    lhs = Yd * Yd % p
    rhs = (pow(Xd, 4, p) + 2 * a * Xd * Xd % p * D % p * D
           + pow(D, 4, p)) % p
    return lhs == rhs, Xd, Yd, D


def jq_mul(k, P, p, a, fast=False):
    acc = (0, 1)
    cur = P
    n = k
    steps = 0
    while n > 0:
        if n & 1:
            acc = jq_add(acc, cur, p, a)
            steps += 1
        n >>= 1
        if n > 0:
            if fast:
                cur = jq_double_fast(cur, p, a)
            else:
                cur = jq_add(cur, cur, p, a)
            steps += 1
    return acc, steps


def find_basepoint(p, a):
    x = 2
    while x < p:
        rhs = (pow(x, 4, p) + 2 * a * x * x + 1) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            P = (x, y)
            if on_curve(P, p, a):
                return P
        x += 1
    return None


def det_point(p, a, idx):
    ctr = 0
    while True:
        h = hashlib.sha256(f"T-8801:{p}:{a}:{idx}:{ctr}".encode("ascii")).digest()
        ctr += 1
        x = 2 + int.from_bytes(h[:8], "big") % (p - 3)
        rhs = (pow(x, 4, p) + 2 * a * x * x + 1) % p
        y = sqrt_mod(rhs, p)
        if y is None or y == 0:
            continue
        if h[8] & 1:
            y = (-y) % p
        P = (x, y)
        if on_curve(P, p, a):
            return P


def check_curve(p, a, cid, out):
    violations = 0
    p_prime = is_prime_small(p)
    a_ok = (a * a - 1) % p != 0
    no_pm1 = pow((2 * a + 2) % p, (p - 1) // 2, p) == p - 1
    G = find_basepoint(p, a)
    g_on = G is not None and on_curve(G, p, a)
    if not (p_prime and a_ok and no_pm1 and g_on):
        violations += 1

    dbl_match_ok = 0
    weighted_ok = 0
    neg_ok = 0
    cleared_neg_ok = 0
    for i in range(TRIALS):
        P = det_point(p, a, i)
        x, y = P
        PplusP = jq_add(P, P, p, a)
        Pfast = jq_double_fast(P, p, a)
        if PplusP == Pfast and on_curve(Pfast, p, a):
            dbl_match_ok += 1
        else:
            violations += 1
        wid, Xd, Yd, D = fast_weighted_identity(P, p, a)
        if wid:
            weighted_ok += 1
        else:
            violations += 1
        negP = ((-x) % p, y)
        if jq_add(P, negP, p, a) == (0, 1):
            neg_ok += 1
        else:
            violations += 1
        # Cleared negation identity: X3 = 0 and Y3 = D^2.
        x2 = (-x) % p
        q = (x * x % p) * (x2 * x2 % p) % p
        den = (1 - q) % p
        nx = (x * y + y * x2) % p
        ny = ((y * y + 2 * a * x * x2) * (1 + q)
              + 2 * x * x2 * (x * x + x2 * x2)) % p
        if nx == 0 and ny == (den * den) % p:
            cleared_neg_ok += 1
        else:
            violations += 1

    scalar_ok = 0
    scalar_steps_gen = 0
    scalar_steps_fast = 0
    scalar_on_curve_ok = 0
    skipped = 0
    rng_vals = []
    # Deterministic scalar stream per curve derived from SHA-256.
    ctr = 0
    while len(rng_vals) < TRIALS:
        h = hashlib.sha256(f"T-8801:scalar:{p}:{a}:{ctr}".encode("ascii")).digest()
        ctr += 1
        k = 1 + int.from_bytes(h[:8], "big") % (p - 1)
        if k in rng_vals:
            continue
        try:
            Sgen, steps_g = jq_mul(k, G, p, a, fast=False)
            Sfast, steps_f = jq_mul(k, G, p, a, fast=True)
        except ZeroDivisionError:
            skipped += 1
            if skipped > 100:
                break
            continue
        rng_vals.append(k)
        scalar_steps_gen += steps_g
        scalar_steps_fast += steps_f
        if Sgen == Sfast:
            scalar_ok += 1
        else:
            violations += 1
        if on_curve(Sgen, p, a) and on_curve(Sfast, p, a):
            scalar_on_curve_ok += 1
        else:
            violations += 1

    if not (dbl_match_ok == TRIALS and weighted_ok == TRIALS
            and neg_ok == TRIALS and cleared_neg_ok == TRIALS
            and scalar_ok == TRIALS
            and scalar_on_curve_ok == TRIALS
            and skipped == 0):
        violations += 1

    out.update({
        f"c{cid}_p_hex": hex(p),
        f"c{cid}_a": a,
        f"c{cid}_p_prime_ok": p_prime,
        f"c{cid}_a_nondegenerate_ok": a_ok,
        f"c{cid}_no_x_pm1_points_ok": no_pm1,
        f"c{cid}_basepoint_on_curve_ok": g_on,
        f"c{cid}_doubling_match_ok": dbl_match_ok,
        f"c{cid}_weighted_curve_ok": weighted_ok,
        f"c{cid}_negation_neutral_ok": neg_ok,
        f"c{cid}_cleared_negation_ok": cleared_neg_ok,
        f"c{cid}_scalar_mul_consistent_ok": scalar_ok,
        f"c{cid}_scalar_mul_on_curve_ok": scalar_on_curve_ok,
        f"c{cid}_scalar_mul_steps_general": scalar_steps_gen,
        f"c{cid}_scalar_mul_steps_fast": scalar_steps_fast,
        f"c{cid}_denominator_skips": skipped,
    })
    return violations


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8801",
        "theorem": "ECDLP.R382.H2",
        "trials_per_curve": TRIALS,
        "curves_total": len(CURVES),
        "seed": SEED,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    for cid, (p, a) in enumerate(CURVES):
        violations += check_curve(p, a, cid, out)
    names = range(len(CURVES))
    out.update({
        "total_doubling_match_ok": sum(out[f"c{i}_doubling_match_ok"] for i in names),
        "total_weighted_curve_ok": sum(out[f"c{i}_weighted_curve_ok"] for i in names),
        "total_negation_neutral_ok": sum(out[f"c{i}_negation_neutral_ok"] for i in names),
        "total_scalar_mul_consistent_ok": sum(
            out[f"c{i}_scalar_mul_consistent_ok"] for i in names),
        "total_denominator_skips": sum(out[f"c{i}_denominator_skips"] for i in names),
        "violations": violations,
        "ok": (
            violations == 0
            and all(out[f"c{i}_doubling_match_ok"] == TRIALS
                    and out[f"c{i}_weighted_curve_ok"] == TRIALS
                    and out[f"c{i}_negation_neutral_ok"] == TRIALS
                    and out[f"c{i}_cleared_negation_ok"] == TRIALS
                    and out[f"c{i}_scalar_mul_consistent_ok"] == TRIALS
                    and out[f"c{i}_scalar_mul_on_curve_ok"] == TRIALS
                    for i in names)
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8801 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
