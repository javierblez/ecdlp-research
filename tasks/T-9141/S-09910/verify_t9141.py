#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9141:
secp256k1 pseudo-Mersenne Solinas two-round folding (p = 2^256 - 2^32 - 977).

Tests:
  - 50,000 seeded random 512-bit products c = a * b with a, b in [0, p - 1];
  - Adversarial boundary cases: 0, 1, p - 1, p, p + 1, 2^256 - 1, 2^256,
    2*p - 1, 2*p, (p - 1)^2, (p - 1)*(p - 2), 2^512 - 1, plus a constructed
    product a*b (a, b < p) triggering 257-bit r2 >= 2^256.
  - Verifies 100% bit-exact equality against Python's c % p, 0 third-round
    overflows (r2 < 2*p on 100% of inputs), max bit-lengths after round 1 and
    round 2, fraction requiring final -p subtraction, and reports wall-clock
    timing comparison on stderr (keeping stdout ECDLP_RESULT_JSON timing-free
    and bit-for-bit deterministic).

No ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 9141
N_RANDOM = 50000
C = (1 << 32) + 977
P = (1 << 256) - C
MASK256 = (1 << 256) - 1


def solinas_2round_trace(c: int):
    """Two-round Solinas folding using only bit shifts, masks, additions, and
    multiplication by C = 2^32 + 977 (implemented via (hi << 32) + hi * 977),
    followed by at most 1 conditional subtraction of P.
    Returns (res, r1, r2, did_sub, needed_3rd_fold)."""
    # Round 1: c = lo + hi * 2^256 -> lo + hi * (2^32 + 977)
    hi1 = c >> 256
    r1 = (c & MASK256) + (hi1 << 32) + hi1 * 977

    # Round 2: r1 = lo2 + hi2 * 2^256 -> lo2 + hi2 * (2^32 + 977)
    hi2 = r1 >> 256
    r2 = (r1 & MASK256) + (hi2 << 32) + hi2 * 977

    did_sub = r2 >= P
    res = r2 - P if did_sub else r2
    needed_3rd = res >= P
    return res, r1, r2, did_sub, needed_3rd


def solinas_2round_fast(c: int) -> int:
    hi1 = c >> 256
    r1 = (c & MASK256) + (hi1 << 32) + hi1 * 977
    hi2 = r1 >> 256
    r2 = (r1 & MASK256) + (hi2 << 32) + hi2 * 977
    return r2 - P if r2 >= P else r2


def main() -> int:
    t_start = time.perf_counter()
    violations = 0

    # Verify secp256k1 prime identity
    if P != 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F:
        violations += 1

    # Generate 50,000 seeded random products a * b (0 <= a, b < P)
    rng = random.Random(SEED)
    rand_products = [rng.randrange(P) * rng.randrange(P) for _ in range(N_RANDOM)]

    # Construct adversarial product a*b with a, b < P that drives r2 >= 2^256:
    # For a = P - 1, b = P - 1 - k (0 <= k < C^2 - 1):
    #   r1 = 2^256*(C - 1) + (2^256 - C^2 + 1 + k), so r2 = p + 1 + k.
    # Choosing k = C gives r2 = 2^256 + 1 (257 bits, yet strictly < 2*P).
    adv_a = P - 1
    adv_b = P - 1 - C
    adv_prod = adv_a * adv_b

    edge_cases = [
        ("zero", 0),
        ("one", 1),
        ("p_minus_1", P - 1),
        ("p", P),
        ("p_plus_1", P + 1),
        ("pow2_256_minus_1", (1 << 256) - 1),
        ("pow2_256", 1 << 256),
        ("two_p_minus_1", 2 * P - 1),
        ("two_p", 2 * P),
        ("p_minus_1_sq", (P - 1) * (P - 1)),
        ("p_minus_1_times_p_minus_2", (P - 1) * (P - 2)),
        ("adv_257bit_product", adv_prod),
        ("pow2_512_minus_1", (1 << 512) - 1),
    ]

    # Exact trace across 50,000 random products
    rand_match = 0
    rand_max_r1 = 0
    rand_max_r2 = 0
    rand_sub_count = 0
    rand_3rd_count = 0
    rand_r2_ge_2_256 = 0

    for c in rand_products:
        res, r1, r2, did_sub, needed_3rd = solinas_2round_trace(c)
        ref = c % P
        if res == ref and 0 <= res < P:
            rand_match += 1
        else:
            violations += 1
        if r1 > rand_max_r1:
            rand_max_r1 = r1
        if r2 > rand_max_r2:
            rand_max_r2 = r2
        if did_sub:
            rand_sub_count += 1
        if needed_3rd:
            rand_3rd_count += 1
            violations += 1
        if r2 >= (1 << 256):
            rand_r2_ge_2_256 += 1

    # Exact trace across adversarial edge cases
    edge_match = 0
    edge_max_r1 = 0
    edge_max_r2 = 0
    edge_sub_count = 0
    edge_3rd_count = 0
    edge_r2_ge_2_256 = 0
    edge_rows = []

    for name, c in edge_cases:
        res, r1, r2, did_sub, needed_3rd = solinas_2round_trace(c)
        ref = c % P
        ok_case = (res == ref) and (0 <= res < P) and (not needed_3rd)
        if ok_case:
            edge_match += 1
        else:
            violations += 1
        if r1 > edge_max_r1:
            edge_max_r1 = r1
        if r2 > edge_max_r2:
            edge_max_r2 = r2
        if did_sub:
            edge_sub_count += 1
        if needed_3rd:
            edge_3rd_count += 1
            violations += 1
        if r2 >= (1 << 256):
            edge_r2_ge_2_256 += 1
        edge_rows.append((name, c.bit_length(), r1.bit_length(), r2.bit_length(), did_sub, r2 >= (1 << 256), ok_case))

    # Wall-clock timing comparison on the 50,000 random products (stderr only!)
    t1 = time.perf_counter()
    acc_sol = 0
    for c in rand_products:
        acc_sol ^= solinas_2round_fast(c)
    t_solinas = time.perf_counter() - t1

    t2 = time.perf_counter()
    acc_mod = 0
    for c in rand_products:
        acc_mod ^= (c % P)
    t_mod = time.perf_counter() - t2

    if acc_sol != acc_mod:
        violations += 1

    # Analytical worst-case over ALL c in [0, 2^512 - 1]
    r1_theoretical_max = ((1 << 256) - 1) * (C + 1)
    r2_theoretical_max = (1 << 256) + C * C - C - 1
    r2_below_2p_proved = (r2_theoretical_max < 2 * P)
    if not r2_below_2p_proved:
        violations += 1

    total_tested = N_RANDOM + len(edge_cases)
    total_matched = rand_match + edge_match
    total_sub = rand_sub_count + edge_sub_count
    total_3rd = rand_3rd_count + edge_3rd_count
    overall_max_r1 = max(rand_max_r1, edge_max_r1)
    overall_max_r2 = max(rand_max_r2, edge_max_r2)

    hyp_ok = (
        violations == 0
        and total_matched == total_tested
        and total_3rd == 0
        and r2_below_2p_proved
    )

    out = {
        "task": "T-9141",
        "seed": SEED,
        "random_products_tested": N_RANDOM,
        "random_products_matched": rand_match,
        "edge_cases_tested": len(edge_cases),
        "edge_cases_matched": edge_match,
        "total_tested": total_tested,
        "total_matched": total_matched,
        "match_rate_pct": round(100.0 * total_matched / total_tested, 6),
        "third_round_overflows": total_3rd,
        "random_max_r1_bits": rand_max_r1.bit_length(),
        "random_max_r2_bits": rand_max_r2.bit_length(),
        "edge_max_r1_bits": edge_max_r1.bit_length(),
        "edge_max_r2_bits": edge_max_r2.bit_length(),
        "overall_max_r1_bits": overall_max_r1.bit_length(),
        "overall_max_r2_bits": overall_max_r2.bit_length(),
        "theoretical_max_r1_bits": r1_theoretical_max.bit_length(),
        "theoretical_max_r2_bits": r2_theoretical_max.bit_length(),
        "theoretical_r2_strictly_lt_2p": r2_below_2p_proved,
        "random_sub_p_count": rand_sub_count,
        "random_sub_p_frac": round(rand_sub_count / N_RANDOM, 8),
        "edge_sub_p_count": edge_sub_count,
        "edge_sub_p_frac": round(edge_sub_count / len(edge_cases), 6),
        "total_sub_p_count": total_sub,
        "total_sub_p_frac": round(total_sub / total_tested, 8),
        "random_r2_ge_2_256_count": rand_r2_ge_2_256,
        "edge_r2_ge_2_256_count": edge_r2_ge_2_256,
        "adv_product_r2_bits": edge_rows[-2][3],
        "pow2_512_m1_r1_bits": edge_rows[-1][2],
        "pow2_512_m1_r2_bits": edge_rows[-1][3],
        "p_m1_sq_r1_bits": edge_rows[9][2],
        "p_m1_sq_r2_bits": edge_rows[9][3],
        "xor_checksum_hex": hex(acc_sol),
        "hypothesis_verdict": "verified" if hyp_ok else "falsified",
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": hyp_ok,
    }

    elapsed = time.perf_counter() - t_start
    print("| case | c_bits | r1_bits | r2_bits | sub_p | r2>=2^256 | exact |", file=sys.stderr)
    print("|---|---:|---:|---:|---|---|---|", file=sys.stderr)
    for name, cb, r1b, r2b, sp, ge256, okc in edge_rows:
        print(f"| {name} | {cb} | {r1b} | {r2b} | {sp} | {ge256} | {okc} |", file=sys.stderr)
    print(
        f"Random ({N_RANDOM}): match={rand_match}/{N_RANDOM}, max_r1={rand_max_r1.bit_length()}b, "
        f"max_r2={rand_max_r2.bit_length()}b, sub_p={rand_sub_count}, 3rd_fold={rand_3rd_count}",
        file=sys.stderr,
    )
    print(
        f"Timing (50k random): solinas_2round={t_solinas*1000:.2f}ms vs builtin_mod={t_mod*1000:.2f}ms "
        f"(ratio={t_solinas/t_mod:.2f}x), total_elapsed={elapsed:.3f}s, verdict={out['hypothesis_verdict']}",
        file=sys.stderr,
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON: {compact}")
    return 0 if hyp_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
