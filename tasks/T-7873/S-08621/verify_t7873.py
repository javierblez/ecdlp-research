#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7873 (Shoup-GGM.1 / R988).

Verifies Shoup's Generic Group Model collision extraction, root uniqueness,
single-target Finset bound 2*|hitSet| <= q*(q-1), sub-1/2 success barrier,
and N-target union bound 2*|multiHitSet| <= N*q*(q-1) across prime orders r
in {101, 257, 1009} and N in {1, 2, 4, 8}.

Emits flat timing-free scalar ECDLP_RESULT_JSON. Model-scoped GGM barrier; no o(sqrt(r)) claim.
"""
import json
import random


def compute_hit_set(queries, r: int):
    """Exact set of secrets x in ZMod r triggering a non-trivial linear collision."""
    hits = set()
    q = len(queries)
    for i in range(q):
        a1, b1 = queries[i]
        for j in range(i + 1, q):
            a2, b2 = queries[j]
            if b1 != b2:
                x = ((a2 - a1) * pow((b1 - b2) % r, -1, r)) % r
                # Verify exact collision and uniqueness
                assert (a1 + b1 * x) % r == (a2 + b2 * x) % r
                hits.add(x)
    return hits


def main():
    violations = 0
    rng = random.Random(78732026)

    single_target_checks = 0
    sub_half_verified = 0
    multi_target_checks = 0
    multi_sub_half_verified = 0
    collision_extract_checks = 0

    for r in (101, 257, 1009):
        # 1. Single-target transcripts across query counts q
        for q in (2, 4, 8, 12, 16, 24, 32):
            queries = [(rng.randrange(r), rng.randrange(r)) for _ in range(q)]
            hits = compute_hit_set(queries, r)
            single_target_checks += 1
            if 2 * len(hits) > q * (q - 1):
                violations += 1
            if q * (q - 1) < r:
                if 2 * len(hits) >= r:
                    violations += 1
                else:
                    sub_half_verified += 1
            # Spot-check brute-force agreement for r = 101
            if r == 101:
                brute_hits = set()
                for x in range(r):
                    for i in range(q):
                        a1, b1 = queries[i]
                        v1 = (a1 + b1 * x) % r
                        for j in range(i + 1, q):
                            a2, b2 = queries[j]
                            if b1 != b2 and v1 == (a2 + b2 * x) % r:
                                brute_hits.add(x)
                if brute_hits != hits:
                    violations += 1
                collision_extract_checks += 1

        # 2. Multi-target N in {1, 2, 4, 8} transcripts
        for N in (1, 2, 4, 8):
            for q in (2, 4, 6, 8, 10):
                union_hits = set()
                for _ in range(N):
                    queries = [(rng.randrange(r), rng.randrange(r)) for _ in range(q)]
                    union_hits |= compute_hit_set(queries, r)
                multi_target_checks += 1
                if 2 * len(union_hits) > N * q * (q - 1):
                    violations += 1
                if N * q * (q - 1) < r:
                    if 2 * len(union_hits) >= r:
                        violations += 1
                    else:
                        multi_sub_half_verified += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": 3,
        "single_target_checks": single_target_checks,
        "sub_half_verified": sub_half_verified,
        "multi_target_checks": multi_target_checks,
        "multi_sub_half_verified": multi_sub_half_verified,
        "brute_force_hitset_matches": collision_extract_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7873 Shoup GGM verifier: single={single_target_checks} (sub_half={sub_half_verified}), "
        f"multi={multi_target_checks} (sub_half={multi_sub_half_verified}), "
        f"brute={collision_extract_checks}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
