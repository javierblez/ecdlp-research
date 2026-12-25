#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8704 (ECDLP.R379.H3):
Birational map phi(x,y) = (a*b/(x*y), a*b*(b+a*x*y)/(x^2*y)) from
H_{a,b}: a*x*(y^2-1)=b*y*(x^2-1) to E_{a,b}: v^2=u*(u+a^2)*(u+b^2),
with a=3,b=7, p in {1009,2029}.  Verifies:
  - |H_projective(F_p)| = |H_affine|+3 = |E(F_p)| and phi extends to a
    bijection (H identity -> E infinity; three H infinity points ->
    (0,0), (-a^2,0), (-b^2,0));
  - phi(P+Q) = phi(P)+phi(Q) on >=200 deterministic non-exceptional
    affine Huff pairs per prime.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

PRIMES = (1009, 2029)
A = 3
B = 7
PAIRS_PER_PRIME = 200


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


def sqrt_table(p):
    sq = {}
    for y in range(p):
        sq.setdefault((y * y) % p, y)
    return sq


def roots(val, p, sq):
    val %= p
    if val not in sq:
        return []
    y = sq[val]
    return [y] if y == 0 else [y, p - y]


def enumerate_huff_affine(p, a, b, sq):
    pts = set()
    for x in range(p):
        qa = (a * x) % p
        qb = (-b * (x * x - 1)) % p
        qc = (-a * x) % p
        if qa == 0:
            if qb == 0:
                for y in range(p):
                    pts.add((x, y))
            else:
                pts.add((x, 0))
            continue
        disc = (qb * qb - 4 * qa * qc) % p
        inv2a = pow((2 * qa) % p, -1, p)
        for sr in roots(disc, p, sq):
            y = ((-qb + sr) * inv2a) % p
            if (a * x * (y * y - 1) - b * y * (x * x - 1)) % p == 0:
                pts.add((x, y))
    return sorted(pts)


def enumerate_weierstrass(p, a, b, sq):
    pts = {None}
    a2 = a * a % p
    b2 = b * b % p
    for u in range(p):
        rhs = (u * (u + a2) % p * (u + b2)) % p
        for v in roots(rhs, p, sq):
            pts.add((u, v))
    return pts


def huff_add(P, Q, p, a, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    Dx = (1 + x1 * x2) * (1 - y1 * y2) % p
    Dy = (1 - x1 * x2) * (1 + y1 * y2) % p
    if Dx == 0 or Dy == 0:
        return None
    X = (x1 + x2) * (1 + y1 * y2) % p
    Y = (y1 + y2) * (1 + x1 * x2) % p
    return (X * pow(Dx, -1, p) % p, Y * pow(Dy, -1, p) % p)


def phi_huff_affine(P, p, a, b):
    x, y = P
    if x == 0 and y == 0:
        return None
    u = (a * b) % p * pow((x * y) % p, -1, p) % p
    v = (a * b) % p * ((b + a * x * y) % p) % p
    v = v * pow((x * x % p) * y % p, -1, p) % p
    return (u, v)


def on_E(P, p, a, b):
    if P is None:
        return True
    u, v = P
    a2 = a * a % p
    b2 = b * b % p
    return (v * v - u * (u + a2) % p * (u + b2)) % p == 0


def ec_add(P, Q, p, a, b):
    if P is None:
        return Q
    if Q is None:
        return P
    u1, v1 = P
    u2, v2 = Q
    A2 = (a * a + b * b) % p
    B2 = (a * a % p) * (b * b % p) % p
    if u1 == u2:
        if (v1 + v2) % p == 0:
            return None
        lam = (3 * u1 * u1 + 2 * A2 * u1 + B2) % p
        lam = lam * pow((2 * v1) % p, -1, p) % p
    else:
        lam = (v2 - v1) % p * pow((u2 - u1) % p, -1, p) % p
    u3 = (lam * lam - A2 - u1 - u2) % p
    v3 = (lam * (u1 - u3) - v1) % p
    return (u3, v3)


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8704",
        "theorem": "ECDLP.R379.H3",
        "a": A,
        "b": B,
        "pairs_per_prime": PAIRS_PER_PRIME,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    total_pairs = 0
    total_hom_ok = 0
    total_count_ok = 0
    total_bijection_ok = 0

    for idx, p in enumerate(PRIMES):
        prefix = f"p{p}"
        p_ok = is_prime(p)
        if not p_ok:
            violations += 1
        sq = sqrt_table(p)
        H_aff = enumerate_huff_affine(p, A, B, sq)
        E_set = enumerate_weierstrass(p, A, B, sq)
        N = len(E_set)
        H_proj = len(H_aff) + 3
        count_ok = (H_proj == N)
        if count_ok:
            total_count_ok += 1
        else:
            violations += 1

        # Extend phi to all H_projective points:
        # identity (0,0) -> E infinity None;
        # infinity points -> E 2-torsion (0,0), (-a^2,0), (-b^2,0).
        images = []
        affine_on_E_ok = 0
        for P in H_aff:
            Q = phi_huff_affine(P, p, A, B)
            images.append(Q)
            if on_E(Q, p, A, B):
                affine_on_E_ok += 1
            else:
                violations += 1
        if affine_on_E_ok != len(H_aff):
            violations += 1
        inf_images = (
            (0, 0),
            ((-A * A) % p, 0),
            ((-B * B) % p, 0),
        )
        for Q in inf_images:
            images.append(Q)
            if not on_E(Q, p, A, B):
                violations += 1
        bijection_ok = (
            len(images) == N
            and len(set(images)) == N
            and set(images) == E_set
        )
        if bijection_ok:
            total_bijection_ok += 1
        else:
            violations += 1

        # Homomorphism phi(P+Q) = phi(P)+phi(Q) on affine pairs.
        rng = random.Random(870400 + idx)
        hom_ok = 0
        skipped = 0
        attempts = 0
        while hom_ok < PAIRS_PER_PRIME and attempts < 20000:
            attempts += 1
            P = rng.choice(H_aff)
            Q = rng.choice(H_aff)
            R = huff_add(P, Q, p, A, B)
            if R is None:
                skipped += 1
                continue
            phiP = phi_huff_affine(P, p, A, B)
            phiQ = phi_huff_affine(Q, p, A, B)
            phiR = phi_huff_affine(R, p, A, B)
            if phiR == ec_add(phiP, phiQ, p, A, B) and on_E(phiR, p, A, B):
                hom_ok += 1
            else:
                violations += 1
        if hom_ok != PAIRS_PER_PRIME:
            violations += 1

        out.update({
            f"{prefix}_prime_ok": p_ok,
            f"{prefix}_H_affine_points": len(H_aff),
            f"{prefix}_H_projective_points": H_proj,
            f"{prefix}_E_projective_points": N,
            f"{prefix}_count_equality_ok": count_ok,
            f"{prefix}_phi_image_bijection_ok": bijection_ok,
            f"{prefix}_phi_affine_on_E_ok": affine_on_E_ok,
            f"{prefix}_pairs_tested": hom_ok,
            f"{prefix}_pairs_skipped_exceptional": skipped,
            f"{prefix}_homomorphism_ok": hom_ok,
        })
        total_pairs += PAIRS_PER_PRIME
        total_hom_ok += hom_ok
        if not (p_ok and count_ok and bijection_ok
                and hom_ok == PAIRS_PER_PRIME):
            violations += 1

    out.update({
        "total_pairs": total_pairs,
        "total_hom_ok": total_hom_ok,
        "total_count_equality_ok": total_count_ok,
        "total_bijection_ok": total_bijection_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and total_pairs == 2 * PAIRS_PER_PRIME
            and total_hom_ok == total_pairs
            and total_count_ok == 2
            and total_bijection_ok == 2
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8704 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
