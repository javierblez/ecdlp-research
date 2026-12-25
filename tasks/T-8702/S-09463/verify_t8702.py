#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8702 (ECDLP.R379.H1):
Unified Huff addition preservation and group-law axioms on
  H_{a, b}: a*x*(y^2 - 1) = b*y*(x^2 - 1)
over p in {1009, 2029} with a = 3, b = 7:
  - Enumerates all affine points of H_{3, 7}(F_p)
  - Verifies cleared-denominator H1 identity on 1,000 seeded pairs per prime
    (2,000 total, including denominator-zero pairs)
  - Verifies associativity, commutativity, neutral element (0, 0), negation
    (-x, -y), and affine curve closure on 200 triples per prime (400 total)
"""

import json
import random
import sys
import time

SEED = 8702
PRIMES = (1009, 2029)
A = 3
B = 7
TRIPLES_PER_PRIME = 200
CLEARED_PAIRS_PER_PRIME = 1000


def is_prime(n: int) -> bool:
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


def build_sqrt_table(p: int):
    tab = {}
    for r in range(p):
        tab.setdefault((r * r) % p, r)
    return tab


def on_huff(pt, p: int, a: int, b: int) -> bool:
    x, y = pt
    return (a * x * (y * y - 1) - b * y * (x * x - 1)) % p == 0


def enumerate_huff_affine(p: int, a: int, b: int, sq_tab):
    """Enumerate all affine points (x, y) in F_p^2 on a*x*(y^2 - 1) = b*y*(x^2 - 1)."""
    pts = [(0, 0)]
    inv2a = pow((2 * a) % p, -1, p)
    for x in range(1, p):
        # a*x*y^2 - b*(x^2 - 1)*y - a*x = 0
        lin = (b * (x * x - 1)) % p
        disc = (lin * lin + 4 * a * a % p * x % p * x) % p
        if disc not in sq_tab:
            continue
        r = sq_tab[disc]
        inv_2ax = (inv2a * pow(x, -1, p)) % p
        y1 = ((lin + r) * inv_2ax) % p
        pts.append((x, y1))
        if r != 0:
            y2 = ((lin - r) * inv_2ax) % p
            pts.append((x, y2))
    return pts


def huff_add_components(p1, p2, p: int):
    x1, y1 = p1
    x2, y2 = p2
    x1x2 = (x1 * x2) % p
    y1y2 = (y1 * y2) % p
    x3 = ((x1 + x2) * (1 + y1y2)) % p
    dx = ((1 + x1x2) * (1 - y1y2)) % p
    y3 = ((y1 + y2) * (1 + x1x2)) % p
    dy = ((1 - x1x2) * (1 + y1y2)) % p
    return x3, dx, y3, dy


def huff_add_affine(p1, p2, p: int):
    x3, dx, y3, dy = huff_add_components(p1, p2, p)
    if dx == 0 or dy == 0:
        return None
    return ((x3 * pow(dx, -1, p)) % p, (y3 * pow(dy, -1, p)) % p)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    out = {
        "seed": SEED,
        "a": A,
        "b": B,
        "triples_per_prime": TRIPLES_PER_PRIME,
        "cleared_pairs_per_prime": CLEARED_PAIRS_PER_PRIME,
    }

    total_cleared_ok = 0
    total_triples = 0
    total_assoc_ok = 0
    total_comm_ok = 0
    total_id_ok = 0
    total_neg_ok = 0
    total_curve_ok = 0

    for p in PRIMES:
        prefix = f"p{p}"
        p_ok = is_prime(p)
        nonsing = (A % p != 0) and (B % p != 0) and ((A * A - B * B) % p != 0)
        if not (p_ok and nonsing):
            violations += 1

        sq_tab = build_sqrt_table(p)
        pts = enumerate_huff_affine(p, A, B, sq_tab)
        all_on_curve = all(on_huff(pt, p, A, B) for pt in pts)
        zero_on_curve = on_huff((0, 0), p, A, B)
        if not (all_on_curve and zero_on_curve):
            violations += 1

        # 1. Cleared-denominator H1 check on 1,000 seeded pairs (no skipping)
        cleared_ok = 0
        for _ in range(CLEARED_PAIRS_PER_PRIME):
            p1 = rng.choice(pts)
            p2 = rng.choice(pts)
            x3, dx, y3, dy = huff_add_components(p1, p2, p)
            lhs = (A * x3 % p * dx % p * (y3 * y3 - dy * dy)) % p
            rhs = (B * y3 % p * dy % p * (x3 * x3 - dx * dx)) % p
            if lhs == rhs:
                cleared_ok += 1
            else:
                violations += 1

        # 2. Associativity, commutativity, neutral (0,0), negation, curve closure on 200 triples
        id_pt = (0, 0)
        tested = 0
        skipped = 0
        assoc_ok = 0
        comm_ok = 0
        id_ok = 0
        neg_ok = 0
        curve_ok = 0
        attempts = 0
        while tested < TRIPLES_PER_PRIME and attempts < 20000:
            attempts += 1
            p1 = rng.choice(pts)
            p2 = rng.choice(pts)
            p3 = rng.choice(pts)
            p12 = huff_add_affine(p1, p2, p)
            p21 = huff_add_affine(p2, p1, p)
            p23 = huff_add_affine(p2, p3, p)
            if p12 is None or p21 is None or p23 is None:
                skipped += 1
                continue
            lhs = huff_add_affine(p12, p3, p)
            rhs = huff_add_affine(p1, p23, p)
            if lhs is None or rhs is None:
                skipped += 1
                continue
            neg_p1 = ((-p1[0]) % p, (-p1[1]) % p)
            p1_neg = huff_add_affine(p1, neg_p1, p)
            if p1_neg is None:
                skipped += 1
                continue

            tested += 1
            if lhs == rhs:
                assoc_ok += 1
            else:
                violations += 1
            if p12 == p21:
                comm_ok += 1
            else:
                violations += 1
            if (
                huff_add_affine(p1, id_pt, p) == p1
                and huff_add_affine(id_pt, p1, p) == p1
            ):
                id_ok += 1
            else:
                violations += 1
            if on_huff(neg_p1, p, A, B) and p1_neg == id_pt:
                neg_ok += 1
            else:
                violations += 1
            if all(on_huff(q, p, A, B) for q in (p12, p21, p23, lhs, rhs)):
                curve_ok += 1
            else:
                violations += 1

        if tested != TRIPLES_PER_PRIME:
            violations += 1

        out.update({
            f"{prefix}_is_prime": p_ok,
            f"{prefix}_nonsingular": nonsing,
            f"{prefix}_affine_points": len(pts),
            f"{prefix}_all_on_curve": all_on_curve,
            f"{prefix}_cleared_h1_ok": cleared_ok,
            f"{prefix}_triples_tested": tested,
            f"{prefix}_triples_skipped_exceptional": skipped,
            f"{prefix}_assoc_ok": assoc_ok,
            f"{prefix}_comm_ok": comm_ok,
            f"{prefix}_id_ok": id_ok,
            f"{prefix}_neg_ok": neg_ok,
            f"{prefix}_curve_ok": curve_ok,
        })

        total_cleared_ok += cleared_ok
        total_triples += tested
        total_assoc_ok += assoc_ok
        total_comm_ok += comm_ok
        total_id_ok += id_ok
        total_neg_ok += neg_ok
        total_curve_ok += curve_ok

    out.update({
        "total_cleared_h1_ok": total_cleared_ok,
        "total_triples_tested": total_triples,
        "total_assoc_ok": total_assoc_ok,
        "total_comm_ok": total_comm_ok,
        "total_id_ok": total_id_ok,
        "total_neg_ok": total_neg_ok,
        "total_curve_ok": total_curve_ok,
        "violations": violations,
    })

    elapsed = time.perf_counter() - t0
    print(f"T-8702 verification completed in {elapsed:.3f}s (violations={violations})", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
