#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8802 (ECDLP.R382.H3):
Birational map from J_a : y^2 = x^4 + 2*a*x^2 + 1 to
E : v^2 = (u+2a)(u-2)(u+2), discriminant 256*(a^2-1)^2, and group/ECDLP
transfer on five prime fields.

Map: phi(x,y) = (2*(y+1)/x^2, 4*(y+1+a*x^2)/x^3) for x != 0.
Special points: (0,1) -> infinity; (0,-1) -> (-2a,0); the two points at
infinity of J_a map to (2,0) and (-2,0).

For each of five prime curves:
  - certifies p prime, a^2 != 1 and nonzero discriminant;
  - computes exact point counts |J_a(F_p)| = |E(F_p)| by Legendre sums;
  - enumerates all points of both groups and verifies phi is an exact
    bijection, with inverse map round-tripping on every point;
  - verifies exact cubic discriminant 256(a^2-1)^2;
  - verifies explicit Billet-Joye quartic addition maps to Weierstrass
    addition on generic pairs;
  - verifies discrete-log / scalar-multiplication transfer
    phi([k]G) = [k]phi(G) on deterministic scalar trials using explicit
    quartic unified double-and-add and independent Weierstrass arithmetic.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import hashlib
import json
import sys
import time

CURVES = (
    (100003, 3),
    (100019, 2),
    (100043, 2),
    (100103, 4),
    (100151, 6),
)
TRIALS = 40
PAIR_TRIALS = 100
SEED = 8802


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


def on_quartic(P, p, a):
    if P is None or isinstance(P[0], str):
        return True
    x, y = P
    return (y * y - (pow(x, 4, p) + 2 * a * x * x + 1)) % p == 0


def cubic_rhs(u, p, a):
    return ((u + 2 * a) % p * ((u - 2) % p) * ((u + 2) % p)) % p


def on_weierstrass(P, p, a):
    if P is None:
        return True
    u, v = P
    return (v * v - cubic_rhs(u, p, a)) % p == 0


def enumerate_quartic(p, a):
    pts = []
    for x in range(p):
        rhs = (pow(x, 4, p) + 2 * a * x * x + 1) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            pts.append((x, y))
            if y != 0:
                pts.append((x, p - y))
    return pts


def enumerate_weierstrass(p, a):
    pts = []
    for u in range(p):
        v = sqrt_mod(cubic_rhs(u, p, a), p)
        if v is not None:
            pts.append((u, v))
            if v != 0:
                pts.append((u, p - v))
    return pts


def phi_quartic_to_weierstrass(P, p, a):
    if P is None:
        return None
    if isinstance(P[0], str):
        return (2 % p, 0) if P[0] == "inf1" else ((-2) % p, 0)
    x, y = P
    if x == 0:
        if y % p == 1:
            return None
        return ((-2 * a) % p, 0)
    x2 = x * x % p
    x3 = x2 * x % p
    u = (2 * (y + 1) % p) * pow(x2, -1, p) % p
    v = (4 * (y + 1 + a * x2) % p) * pow(x3, -1, p) % p
    return (u, v)


def phi_inverse(W, p, a):
    if W is None:
        return (0, 1)
    u, v = W
    if v == 0:
        if u == (-2 * a) % p:
            return (0, p - 1)
        if u == 2 % p:
            return ("inf1",)
        if u == (-2) % p:
            return ("inf2",)
        return None
    x = (2 * ((u + 2 * a) % p) % p) * pow(v, -1, p) % p
    inv2 = (p + 1) // 2
    y = (u * x % p * x % p * inv2 - 1) % p
    return (x, y)


def w_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    u1, v1 = P
    u2, v2 = Q
    if u1 == u2:
        if (v1 + v2) % p == 0:
            return None
        # Cubic u^3 + 2a u^2 - 4u - 8a.
        m = ((3 * u1 * u1 + 4 * a * u1 - 4) * pow(2 * v1 % p, -1, p)) % p
    else:
        m = ((v2 - v1) * pow((u2 - u1) % p, -1, p)) % p
    u3 = (m * m - 2 * a - u1 - u2) % p
    v3 = (m * (u1 - u3) - v1) % p
    return (u3, v3)


def w_mul(k, P, p, a):
    acc = None
    cur = P
    n = k
    while n > 0:
        if n & 1:
            acc = w_add(acc, cur, p, a)
        n >>= 1
        if n > 0:
            cur = w_add(cur, cur, p, a)
    return acc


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


def jq_mul(k, P, p, a):
    acc = (0, 1)
    cur = P
    n = k
    while n > 0:
        if n & 1:
            acc = jq_add(acc, cur, p, a)
        n >>= 1
        if n > 0:
            cur = jq_add(cur, cur, p, a)
    return acc


def check_curve(p, a, cid, out):
    violations = 0
    p_prime = is_prime_small(p)
    disc = (256 * (a * a - 1) * (a * a - 1)) % p
    disc_nonzero = disc != 0
    if not (p_prime and disc_nonzero):
        violations += 1

    qpts = enumerate_quartic(p, a)
    epts = enumerate_weierstrass(p, a)
    q_count = len(qpts) + 2
    e_count = len(epts) + 1
    counts_ok = q_count == e_count
    if not counts_ok:
        violations += 1

    qpoints = [("inf1",), ("inf2",)] + qpts
    image = set()
    map_on_curve_ok = 0
    for P in qpoints:
        W = phi_quartic_to_weierstrass(P, p, a)
        if W is None or on_weierstrass(W, p, a):
            image.add(W)
            map_on_curve_ok += 1
        else:
            violations += 1
    e_set = set(epts) | {None}
    bijection_ok = (len(image) == len(qpoints)
                    and len(image) == e_count
                    and image == e_set)
    if not bijection_ok:
        violations += 1

    inverse_ok = 0
    for W in (list(e_set)):
        Pj = phi_inverse(W, p, a)
        if Pj is not None and phi_quartic_to_weierstrass(Pj, p, a) == W:
            inverse_ok += 1
        else:
            violations += 1
    inverse_all_ok = inverse_ok == len(e_set)
    if not inverse_all_ok:
        violations += 1

    # Generic homomorphism through explicit Billet-Joye addition.
    affine_pool = [P for P in qpts if P[0] != 0]
    hom_ok = 0
    pairs_done = 0
    pair_attempts = 0
    while pairs_done < PAIR_TRIALS and pair_attempts < 5000:
        pair_attempts += 1
        h = hashlib.sha256(
            f"T-8802:pair:{p}:{a}:{pair_attempts}".encode("ascii")).digest()
        P = affine_pool[int.from_bytes(h[:8], "big") % len(affine_pool)]
        Q = affine_pool[int.from_bytes(h[8:16], "big") % len(affine_pool)]
        try:
            S = jq_add(P, Q, p, a)
        except ZeroDivisionError:
            continue
        if S[0] == 0:
            # Sum at x=0 is handled by special map, still check map equality.
            pass
        Wsum = w_add(phi_quartic_to_weierstrass(P, p, a),
                     phi_quartic_to_weierstrass(Q, p, a), p, a)
        if phi_quartic_to_weierstrass(S, p, a) == Wsum:
            hom_ok += 1
        else:
            violations += 1
        pairs_done += 1
    if pairs_done != PAIR_TRIALS:
        violations += 1

    # Scalar multiplication / discrete-log transport.
    # Find a base point G on J from E point with v != 0 via inverse map.
    G = None
    phiG = None
    for W in epts:
        if W[1] != 0:
            Pj = phi_inverse(W, p, a)
            if Pj is not None and not isinstance(Pj[0], str) and Pj[0] != 0:
                G = Pj
                phiG = W
                break
    g_on = G is not None and on_quartic(G, p, a)
    if not g_on:
        violations += 1

    scalar_ok = 0
    scalar_on_curve_ok = 0
    skipped = 0
    trial = 0
    ctr = 0
    while trial < TRIALS and ctr < 10000:
        h = hashlib.sha256(
            f"T-8802:scalar:{p}:{a}:{ctr}".encode("ascii")).digest()
        ctr += 1
        k = 1 + int.from_bytes(h[:8], "big") % (p - 1)
        try:
            QJ = jq_mul(k, G, p, a)
        except ZeroDivisionError:
            skipped += 1
            continue
        QW = w_mul(k, phiG, p, a)
        if phi_quartic_to_weierstrass(QJ, p, a) == QW:
            scalar_ok += 1
        else:
            violations += 1
        if on_quartic(QJ, p, a):
            scalar_on_curve_ok += 1
        else:
            violations += 1
        trial += 1

    if not (hom_ok == PAIR_TRIALS and scalar_ok == TRIALS
            and scalar_on_curve_ok == TRIALS):
        violations += 1

    out.update({
        f"c{cid}_p_hex": hex(p),
        f"c{cid}_a": a,
        f"c{cid}_p_prime_ok": p_prime,
        f"c{cid}_discriminant_hex": hex(disc),
        f"c{cid}_discriminant_nonzero_ok": disc_nonzero,
        f"c{cid}_quartic_points_total": q_count,
        f"c{cid}_weierstrass_points_total": e_count,
        f"c{cid}_exact_point_counts_equal_ok": counts_ok,
        f"c{cid}_map_on_curve_ok": map_on_curve_ok,
        f"c{cid}_full_bijection_ok": bijection_ok,
        f"c{cid}_inverse_all_points_ok": inverse_all_ok,
        f"c{cid}_homomorphism_pairs_ok": hom_ok,
        f"c{cid}_homomorphism_pairs_total": PAIR_TRIALS,
        f"c{cid}_scalar_transport_ok": scalar_ok,
        f"c{cid}_scalar_transport_total": TRIALS,
        f"c{cid}_scalar_on_curve_ok": scalar_on_curve_ok,
        f"c{cid}_denominator_skips": skipped,
    })
    return violations, len(qpts), len(epts)


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8802",
        "theorem": "ECDLP.R382.H3",
        "curves_total": len(CURVES),
        "pair_trials_per_curve": PAIR_TRIALS,
        "scalar_trials_per_curve": TRIALS,
        "seed": SEED,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    for cid, (p, a) in enumerate(CURVES):
        v, _, _ = check_curve(p, a, cid, out)
        violations += v
    names = range(len(CURVES))
    out.update({
        "total_exact_point_counts_equal_ok": sum(
            out[f"c{i}_exact_point_counts_equal_ok"] for i in names),
        "total_full_bijection_ok": sum(
            out[f"c{i}_full_bijection_ok"] for i in names),
        "total_homomorphism_pairs_ok": sum(
            out[f"c{i}_homomorphism_pairs_ok"] for i in names),
        "total_scalar_transport_ok": sum(
            out[f"c{i}_scalar_transport_ok"] for i in names),
        "total_denominator_skips": sum(
            out[f"c{i}_denominator_skips"] for i in names),
        "violations": violations,
        "ok": (
            violations == 0
            and all(out[f"c{i}_exact_point_counts_equal_ok"]
                    and out[f"c{i}_full_bijection_ok"]
                    and out[f"c{i}_inverse_all_points_ok"]
                    and out[f"c{i}_homomorphism_pairs_ok"] == PAIR_TRIALS
                    and out[f"c{i}_scalar_transport_ok"] == TRIALS
                    and out[f"c{i}_scalar_on_curve_ok"] == TRIALS
                    for i in names)
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8802 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
