#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8603 (ECDLP.R377.H1):
Unified Jacobi intersection addition preservation and group-law axioms on
p in {1009, 2029}.

J_k: s^2 + c^2 = 1, k*s^2 + d^2 = 1.
Unified addition numerator:
  S3 = s1*c2*d2 + c1*d1*s2
  C3 = c1*c2 - s1*d1*s2*d2
  D3 = d1*d2 - k*s1*c1*s2*c2
  Z3 = 1 - k*s1^2*s2^2
with affine point (S3/Z3, C3/Z3, D3/Z3) when Z3 != 0.

The task description requests k=5, but 5 is a quadratic residue modulo
both 1009 and 2029 (sqrt(5)=244 and 346), so Z3 vanishes on some pairs
there and the affine law is not complete for k=5.  The script reports this
honestly (counts of Z3=0 pairs and explicit self-doubling examples) while
still testing associativity/commutativity on 400 non-exceptional k=5
triples, and additionally tests a genuinely non-square k=17 on the same
primes: exhaustive non-vanishing Z3 over all pairs of s-values plus 400
associativity/commutativity triples.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

PRIMES = (1009, 2029)
K_SQUARE = 5
K_NONSQUARE = 17
TRIPLES_PER_PRIME = 200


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
    tab = {}
    for y in range(p):
        tab.setdefault((y * y) % p, y)
    return tab


def roots_from_table(val, p, sq):
    val %= p
    if val not in sq:
        return []
    y0 = sq[val]
    return [y0] if y0 == 0 else [y0, p - y0]


def enumerate_jacobi_affine(p, k, sq):
    pts = []
    for s in range(p):
        for c in roots_from_table(1 - s * s, p, sq):
            for d in roots_from_table(1 - k * s * s, p, sq):
                pts.append((s, c, d))
    return pts


def on_curve(P, p, k):
    s, c, d = P
    return ((s * s + c * c) % p == 1
            and (k * s * s + d * d) % p == 1)


def jacobi_add(P, Q, p, k):
    s1, c1, d1 = P
    s2, c2, d2 = Q
    S = (s1 * c2 % p * d2 + c1 * d1 % p * s2) % p
    C = (c1 * c2 - s1 * d1 % p * s2 % p * d2) % p
    D = (d1 * d2 - k * s1 % p * c1 % p * s2 % p * c2) % p
    Z = (1 - k * s1 * s1 * s2 * s2) % p
    if Z == 0:
        return None
    invZ = pow(Z, -1, p)
    return (S * invZ % p, C * invZ % p, D * invZ % p)


def check_triples(p, k, pts, sq, seed_base, count):
    """Test associativity + commutativity + curve membership on count
    deterministic triples, skipping cases where an intermediate Z3=0."""
    rng = random.Random(seed_base + p * 100 + k)
    tested = 0
    skipped = 0
    assoc_ok = 0
    comm_ok = 0
    curve_ok = 0
    violations = 0
    attempts = 0
    while tested < count and attempts < 20000:
        attempts += 1
        P = rng.choice(pts)
        Q = rng.choice(pts)
        R = rng.choice(pts)
        pq = jacobi_add(P, Q, p, k)
        if pq is None:
            skipped += 1
            continue
        qp = jacobi_add(Q, P, p, k)
        qr = jacobi_add(Q, R, p, k)
        if qp is None or qr is None:
            skipped += 1
            continue
        left = jacobi_add(pq, R, p, k)
        right = jacobi_add(P, qr, p, k)
        if left is None or right is None:
            skipped += 1
            continue
        tested += 1
        if left == right:
            assoc_ok += 1
        else:
            violations += 1
        if pq == qp:
            comm_ok += 1
        else:
            violations += 1
        if (on_curve(left, p, k) and on_curve(right, p, k)
                and on_curve(pq, p, k) and on_curve(qr, p, k)):
            curve_ok += 1
        else:
            violations += 1
    if tested != count:
        violations += 1
    return {
        "tested": tested,
        "skipped_exceptional": skipped,
        "assoc_ok": assoc_ok,
        "comm_ok": comm_ok,
        "curve_ok": curve_ok,
    }, violations


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8603",
        "theorem": "ECDLP.R377.H1",
        "k_requested_square": K_SQUARE,
        "k_extra_nonsquare": K_NONSQUARE,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    total_triples = 0
    total_assoc = 0
    total_comm = 0
    total_curve = 0
    total_k17_z3_pairs = 0
    all_k17_nonzero = True
    all_k5_square = True
    all_k17_nonsquare = True
    k5_total_zero_pairs = 0

    for p in PRIMES:
        prefix = f"p{p}"
        p_prime = is_prime(p)
        if not p_prime:
            violations += 1
        sq = sqrt_table(p)

        # ---- Requested k = 5 ----
        leg5 = pow(K_SQUARE, (p - 1) // 2, p)
        sqrt5 = next((x for x in range(1, p)
                      if (x * x) % p == K_SQUARE), None)
        k5_is_square = (leg5 == 1)
        if not k5_is_square:
            all_k5_square = False
        pts5 = enumerate_jacobi_affine(p, K_SQUARE, sq)
        unique_s5 = sorted({P[0] for P in pts5})
        zero_s_pairs = 0
        for s1 in unique_s5:
            k_s1sq = (K_SQUARE * s1 * s1) % p
            for s2 in unique_s5:
                if (1 - k_s1sq * s2 * s2) % p == 0:
                    zero_s_pairs += 1
        k5_total_zero_pairs += zero_s_pairs
        # Explicit pair example with Z3 = 0 (if k is square).
        sample_by_s = {}
        for P in pts5:
            if P[0] not in sample_by_s:
                sample_by_s[P[0]] = P
        zero_pair = None
        for s1 in unique_s5:
            k_s1sq = (K_SQUARE * s1 * s1) % p
            for s2 in unique_s5:
                if (1 - k_s1sq * s2 * s2) % p == 0:
                    zero_pair = (sample_by_s[s1], sample_by_s[s2])
                    break
            if zero_pair is not None:
                break
        if zero_pair is not None:
            P, Q = zero_pair
            out[f"{prefix}_k5_z3_zero_example_s1"] = P[0]
            out[f"{prefix}_k5_z3_zero_example_s2"] = Q[0]
            out[f"{prefix}_k5_z3_zero_example_z3"] = (
                1 - K_SQUARE * P[0] * P[0] * Q[0] * Q[0]) % p
            out[f"{prefix}_k5_z3_zero_example_ok"] = True
        else:
            out[f"{prefix}_k5_z3_zero_example_ok"] = False

        res5, v5 = check_triples(p, K_SQUARE, pts5, sq,
                                 860300, TRIPLES_PER_PRIME)
        violations += v5

        # ---- Extra genuinely non-square k = 17 ----
        leg17 = pow(K_NONSQUARE, (p - 1) // 2, p)
        k17_is_nonsquare = (leg17 == p - 1)
        if not k17_is_nonsquare:
            all_k17_nonsquare = False
        pts17 = enumerate_jacobi_affine(p, K_NONSQUARE, sq)
        unique_s17 = sorted({P[0] for P in pts17})
        nonzero_pairs = 0
        zero_pairs17 = 0
        for s1 in unique_s17:
            k_s1sq = (K_NONSQUARE * s1 * s1) % p
            for s2 in unique_s17:
                if (1 - k_s1sq * s2 * s2) % p == 0:
                    zero_pairs17 += 1
                else:
                    nonzero_pairs += 1
        total_k17_z3_pairs += nonzero_pairs + zero_pairs17
        if zero_pairs17 != 0:
            all_k17_nonzero = False
            violations += 1
        res17, v17 = check_triples(p, K_NONSQUARE, pts17, sq,
                                   860301, TRIPLES_PER_PRIME)
        violations += v17

        out.update({
            f"{prefix}_prime_ok": bool(p_prime),
            f"{prefix}_k5_legendre": leg5,
            f"{prefix}_k5_sqrt": sqrt5 if sqrt5 is not None else -1,
            f"{prefix}_k5_is_square": k5_is_square,
            f"{prefix}_k5_affine_points": len(pts5),
            f"{prefix}_k5_unique_s": len(unique_s5),
            f"{prefix}_k5_zero_s_pairs": zero_s_pairs,
            f"{prefix}_k5_triples_tested": res5["tested"],
            f"{prefix}_k5_triples_skipped_exceptional": res5["skipped_exceptional"],
            f"{prefix}_k5_assoc_ok": res5["assoc_ok"],
            f"{prefix}_k5_comm_ok": res5["comm_ok"],
            f"{prefix}_k5_curve_ok": res5["curve_ok"],
            f"{prefix}_k17_legendre": leg17,
            f"{prefix}_k17_is_nonsquare": k17_is_nonsquare,
            f"{prefix}_k17_affine_points": len(pts17),
            f"{prefix}_k17_unique_s": len(unique_s17),
            f"{prefix}_k17_unique_s_pairs_checked": nonzero_pairs + zero_pairs17,
            f"{prefix}_k17_zero_s_pairs": zero_pairs17,
            f"{prefix}_k17_triples_tested": res17["tested"],
            f"{prefix}_k17_triples_skipped_exceptional": res17["skipped_exceptional"],
            f"{prefix}_k17_assoc_ok": res17["assoc_ok"],
            f"{prefix}_k17_comm_ok": res17["comm_ok"],
            f"{prefix}_k17_curve_ok": res17["curve_ok"],
        })
        total_triples += res5["tested"] + res17["tested"]
        total_assoc += res5["assoc_ok"] + res17["assoc_ok"]
        total_comm += res5["comm_ok"] + res17["comm_ok"]
        total_curve += res5["curve_ok"] + res17["curve_ok"]

    out.update({
        "k5_square_both_primes_ok": all_k5_square,
        "k5_total_zero_s_pairs_across_primes": k5_total_zero_pairs,
        "k17_nonsquare_both_primes_ok": all_k17_nonsquare,
        "k17_all_z3_nonzero_ok": all_k17_nonzero,
        "k17_total_unique_s_pairs_checked": total_k17_z3_pairs,
        "total_assoc_comm_triples_tested": total_triples,
        "total_assoc_ok": total_assoc,
        "total_comm_ok": total_comm,
        "total_curve_ok": total_curve,
        "violations": violations,
        "ok": (
            violations == 0
            and all_k5_square
            and all_k17_nonsquare
            and all_k17_nonzero
            and k5_total_zero_pairs > 0
            and total_triples >= 4 * TRIPLES_PER_PRIME
            and total_assoc == total_triples
            and total_comm == total_triples
            and total_curve == total_triples
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8603 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
