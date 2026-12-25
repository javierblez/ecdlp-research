#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9136 (ECDLP.R391.H1):
bidirectional birational map between complete Edwards
x^2 + y^2 = 1 + d x^2 y^2 and Montgomery
4 v^2 = (1 - d) u^3 + 2(1 + d) u^2 + (1 - d) u.

For 5 small prime fields with complete Edwards d (nonsquare):
  - enumerates all points on E_d and its Montgomery model,
  - verifies the birational map is a bijection with exact inverse on
    all points (handling identity/infinity and 2-torsion special points),
  - verifies group-law preservation on seeded pairs using complete
    Edwards addition and Montgomery-Weierstrass addition.
Also verifies exact Ed448 (d=-39081, p=2^448-2^224-1) point mapping,
inverse roundtrip, and seeded group-law preservation.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9136
SMALL_CURVES = ((1009, 11), (1013, 2), (1019, 2), (1021, 2), (1031, 7))
PAIRS_SMALL = 100
PAIRS_ED448 = 50
ED448_P = (1 << 448) - (1 << 224) - 1
ED448_D = (-39081) % ED448_P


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


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
             47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_table(p):
    sq = [None] * p
    for y in range(p):
        v = y * y % p
        if sq[v] is None:
            sq[v] = y
    return sq


def edwards_add(P, Q, d, p):
    x1, y1 = P
    x2, y2 = Q
    den1 = (1 + d * x1 * x2 * y1 * y2) % p
    den2 = (1 - d * x1 * x2 * y1 * y2) % p
    if den1 == 0 or den2 == 0:
        return None
    x3 = (x1 * y2 + y1 * x2) * pow(den1, -1, p) % p
    y3 = (y1 * y2 - x1 * x2) * pow(den2, -1, p) % p
    return (x3, y3)


def mont_params(d, p):
    inv = pow((1 - d) % p, -1, p)
    A = 2 * (1 + d) % p * inv % p
    B = 4 * inv % p
    return A, B


def mont_on_curve(u, v, A, B, p):
    return (B * v * v - (pow(u, 3, p) + A * u * u + u)) % p == 0


def phi_to_mont(P, d, p):
    if P is None:
        return None
    x, y = P
    if x == 0 and y == 1 % p:
        return None
    if x == 0 and y == p - 1:
        return (0, 0)
    u = (1 + y) % p * pow((1 - y) % p, -1, p) % p
    v = u * pow(x, -1, p) % p
    return (u, v)


def psi_to_edwards(Q, d, p):
    if Q is None:
        return (0, 1)
    u, v = Q
    if u == 0 and v == 0:
        return (0, p - 1)
    x = u * pow(v, -1, p) % p
    y = (u - 1) % p * pow((u + 1) % p, -1, p) % p
    return (x, y)


def mont_to_weier(Q, A, B, p):
    if Q is None:
        return None
    u, v = Q
    return (B * u % p, B * B % p * v % p)


def weier_add(P, Q, a2, a4, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - a2 - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def enumerate_edwards(p, d, sq):
    pts = []
    for x in range(p):
        den = (1 - d * x * x) % p
        num = (1 - x * x) % p
        if den == 0:
            continue
        rhs = num * pow(den, -1, p) % p
        y = sq[rhs]
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (p - y) % p))
    return pts


def enumerate_mont(A, B, p, sq):
    invB = pow(B, -1, p)
    pts = [None]
    for u in range(p):
        rhs = (pow(u, 3, p) + A * u * u + u) % p
        v2 = rhs * invB % p
        v = sq[v2]
        if v is None:
            continue
        pts.append((u, v))
        if v != 0:
            pts.append((u, (p - v) % p))
    return pts


def ed448_point_sample(rng, count):
    p = ED448_P
    d = ED448_D
    pts = [(0, 1), (0, p - 1)]
    seen = set(pts)
    guard = 0
    while len(pts) < count and guard < count * 100:
        guard += 1
        x = rng.randrange(p)
        den = (1 - d * x * x) % p
        if den == 0:
            continue
        rhs = (1 - x * x) % p * pow(den, -1, p) % p
        if rhs == 0:
            y = 0
        elif legendre(rhs, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            if (y * y) % p != rhs:
                continue
            if rng.randrange(2):
                y = (p - y) % p
        else:
            continue
        P = (x, y)
        if P not in seen:
            seen.add(P)
            pts.append(P)
    return pts


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task_id": "T-9136",
        "seed": SEED,
        "small_curves_total": len(SMALL_CURVES),
        "ed448_samples": 0,
        "ed448_pairs_checked": 0,
        "ed448_pairs_ok": 0,
        "all_small_primes_ok": True,
        "all_small_d_nonsquare_ok": True,
        "all_small_bijection_ok": True,
        "all_small_inverse_ok": True,
        "all_small_group_law_ok": True,
        "all_ed448_mapping_ok": True,
        "all_ed448_inverse_ok": True,
        "all_ed448_group_law_ok": True,
        "ed448_p_prime_ok": False,
        "ed448_d_valid_ok": False,
        "total_small_pairs_ok": 0,
        "total_small_pairs_checked": 0,
        "no_ecdlp_security_claim": True,
    }
    print("| p | d | #E_d | #M | bijection | inverse | group law |",
          file=sys.stderr)
    print("|---:|---:|---:|---:|---|---|---|", file=sys.stderr)

    for idx, (p, d) in enumerate(SMALL_CURVES):
        prime_ok = is_prime_trial(p)
        d_ok = (d % p != 0 and d % p != 1 and legendre(d, p) == -1)
        sq = sqrt_table(p)
        pts = enumerate_edwards(p, d, sq)
        A, B = mont_params(d, p)
        mpts = enumerate_mont(A, B, p, sq)
        # Bijection and inverse roundtrip on all points.
        mapped = [phi_to_mont(P, d, p) for P in pts]
        image_ok = True
        for Q in mapped:
            if Q is not None and not mont_on_curve(Q[0], Q[1], A, B, p):
                image_ok = False
                violations += 1
        bijection_ok = (len(mapped) == len(pts) and
                        set(mapped) == set(mpts))
        if not bijection_ok:
            violations += 1
        inverse_ok = True
        for P, Q in zip(pts, mapped):
            if Q is not None and psi_to_edwards(Q, d, p) != P:
                inverse_ok = False
                violations += 1
        for Q in mpts:
            P = psi_to_edwards(Q, d, p)
            if phi_to_mont(P, d, p) != Q:
                inverse_ok = False
                violations += 1

        # Group-law preservation on seeded pairs using Montgomery-Weierstrass.
        a2 = A * B % p
        a4 = B * B % p
        rng = random.Random(SEED * 1000 + idx * 17 + p)
        checked = 0
        pair_ok = 0
        # Include special-point pairs explicitly.
        special_pairs = [((0, 1), (0, 1)), ((0, 1), (0, p - 1)),
                         ((0, p - 1), (0, p - 1))]
        for _ in range(PAIRS_SMALL):
            if special_pairs and _ < len(special_pairs):
                P1, P2 = special_pairs[_]
            else:
                P1 = pts[rng.randrange(len(pts))]
                P2 = pts[rng.randrange(len(pts))]
            S = edwards_add(P1, P2, d, p)
            if S is None:
                continue
            qP1 = phi_to_mont(P1, d, p)
            qP2 = phi_to_mont(P2, d, p)
            qS = phi_to_mont(S, d, p)
            lhs = mont_to_weier(qS, A, B, p)
            rhs = weier_add(mont_to_weier(qP1, A, B, p),
                            mont_to_weier(qP2, A, B, p), a2, a4, p)
            checked += 1
            if lhs == rhs:
                pair_ok += 1
            else:
                violations += 1
        local_ok = (prime_ok and d_ok and image_ok and bijection_ok and
                    inverse_ok and checked == PAIRS_SMALL and
                    pair_ok == checked)
        if not local_ok:
            violations += 1
        out["all_small_primes_ok"] &= prime_ok
        out["all_small_d_nonsquare_ok"] &= d_ok
        out["all_small_bijection_ok"] &= bijection_ok
        out["all_small_inverse_ok"] &= inverse_ok
        out["all_small_group_law_ok"] &= (pair_ok == checked)
        out["total_small_pairs_ok"] += pair_ok
        out["total_small_pairs_checked"] += checked
        out.update({
            f"p{idx}": p,
            f"d{idx}": d,
            f"domain_points{idx}": len(pts),
            f"mont_points{idx}": len(mpts),
            f"bijection_ok{idx}": bijection_ok,
            f"inverse_ok{idx}": inverse_ok,
            f"pairs_checked{idx}": checked,
            f"pairs_ok{idx}": pair_ok,
            f"ok{idx}": local_ok,
        })
        print(f"| {p} | {d} | {len(pts)} | {len(mpts)} | {bijection_ok} | "
              f"{inverse_ok} | {pair_ok}/{checked} |", file=sys.stderr)

    # Ed448 sampled equivalence and group law.
    p = ED448_P
    d = ED448_D
    ed_p_ok = (p == (1 << 448) - (1 << 224) - 1 and is_probable_prime(p))
    ed_d_ok = (d == (-39081) % p and legendre(d, p) == -1 and d != 0 and d != 1)
    if not (ed_p_ok and ed_d_ok):
        violations += 1
    out["ed448_p_prime_ok"] = ed_p_ok
    out["ed448_d_valid_ok"] = ed_d_ok
    A, B = mont_params(d, p)
    rng = random.Random(SEED * 7 + 448)
    pts = ed448_point_sample(rng, 80)
    mapping_ok = True
    inverse_ok_ed = True
    for P in pts:
        Q = phi_to_mont(P, d, p)
        if Q is not None and not mont_on_curve(Q[0], Q[1], A, B, p):
            mapping_ok = False
            violations += 1
        if Q is not None and psi_to_edwards(Q, d, p) != P:
            inverse_ok_ed = False
            violations += 1
        if P != (0, p - 1) and Q is not None:
            pass
    # Check special points map/inverse.
    if phi_to_mont((0, 1), d, p) is not None or \
            phi_to_mont((0, p - 1), d, p) != (0, 0) or \
            psi_to_edwards(None, d, p) != (0, 1) or \
            psi_to_edwards((0, 0), d, p) != (0, p - 1):
        mapping_ok = False
        inverse_ok_ed = False
        violations += 1
    a2 = A * B % p
    a4 = B * B % p
    checked_ed = 0
    pair_ok_ed = 0
    attempts = 0
    while checked_ed < PAIRS_ED448 and attempts < 500:
        attempts += 1
        P1 = pts[rng.randrange(len(pts))]
        P2 = pts[rng.randrange(len(pts))]
        S = edwards_add(P1, P2, d, p)
        if S is None:
            continue
        q1 = phi_to_mont(P1, d, p)
        q2 = phi_to_mont(P2, d, p)
        qs = phi_to_mont(S, d, p)
        lhs = mont_to_weier(qs, A, B, p)
        rhs = weier_add(mont_to_weier(q1, A, B, p),
                        mont_to_weier(q2, A, B, p), a2, a4, p)
        checked_ed += 1
        if lhs == rhs:
            pair_ok_ed += 1
        else:
            violations += 1
    if mapping_ok is False:
        out["all_ed448_mapping_ok"] = False
    if inverse_ok_ed is False:
        out["all_ed448_inverse_ok"] = False
    if pair_ok_ed != checked_ed or checked_ed != PAIRS_ED448:
        out["all_ed448_group_law_ok"] = False
        violations += 1
    out["ed448_samples"] = len(pts)
    out["ed448_pairs_checked"] = checked_ed
    out["ed448_pairs_ok"] = pair_ok_ed
    out["ed448_p"] = str(p)
    out["ed448_d"] = str(d)

    all_ok = (
        violations == 0
        and out["all_small_primes_ok"]
        and out["all_small_d_nonsquare_ok"]
        and out["all_small_bijection_ok"]
        and out["all_small_inverse_ok"]
        and out["all_small_group_law_ok"]
        and mapping_ok and inverse_ok_ed
        and out["all_ed448_group_law_ok"]
        and out["total_small_pairs_ok"] == len(SMALL_CURVES) * PAIRS_SMALL
        and checked_ed == PAIRS_ED448 and pair_ok_ed == PAIRS_ED448
        and ed_p_ok and ed_d_ok
    )
    out["violations"] = violations
    out["hypothesis_verdict"] = "verified" if all_ok else "falsified"
    out["ok"] = all_ok
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9136 in {elapsed:.3f}s; small pairs="
        f"{out['total_small_pairs_ok']}/{out['total_small_pairs_checked']}, "
        f"Ed448 pairs={pair_ok_ed}/{checked_ed}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
