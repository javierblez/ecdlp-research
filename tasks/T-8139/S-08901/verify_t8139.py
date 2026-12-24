#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8139 (ECDLP.R353.H2):
Bezout CRT secret-key recovery from small-subgroup ECDH residues.

Across 50 deterministic 256-bit secret keys k, computes residues r_i = k mod m_i
for 30 small pairwise-coprime subgroup orders m_i (product > 2^256), reconstructs
k via iterative CRT using modular inverses (Bezout coefficients), and verifies all
residue congruences and exact recovery. Emits flat timing-free scalar JSON.
No named curve parameters and no o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json
import math


SMALL_PRIMES = [
    1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061,
    1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123,
    1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
]
TRIALS = 50


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def det_256(tag: str, idx: int) -> int:
    h = hashlib.sha256(f"T-8139:{tag}:{idx}".encode()).digest()
    return int.from_bytes(h, "big")


def iterative_crt(residues, moduli):
    """Iterative CRT: x ≡ residues[i] mod moduli[i] for pairwise coprime moduli."""
    x = 0
    M = 1
    bezout_checks = 0
    for r_i, m_i in zip(residues, moduli):
        # solve x + M*t ≡ r_i (mod m_i): t = (r_i - x) * M^{-1} mod m_i
        inv = pow(M % m_i, -1, m_i)
        # verify Bezout identity u*M + v*m_i = 1 with u = inv, v = (1-inv*M)//m_i
        u = inv
        v = (1 - u * M) // m_i
        assert u * M + v * m_i == 1
        bezout_checks += 1
        t = ((r_i - x) % m_i) * inv % m_i
        x = x + M * t
        M = M * m_i
        x %= M
    return x, M, bezout_checks


def main():
    violations = 0
    primes_ok = all(is_prime(m) for m in SMALL_PRIMES)
    pairwise_coprime = all(
        math.gcd(SMALL_PRIMES[i], SMALL_PRIMES[j]) == 1
        for i in range(len(SMALL_PRIMES))
        for j in range(i + 1, len(SMALL_PRIMES))
    )
    if not (primes_ok and pairwise_coprime):
        violations += 1
    product = 1
    for m in SMALL_PRIMES:
        product *= m
    product_bits = product.bit_length()
    if product <= (1 << 256):
        violations += 1

    exact_recoveries = 0
    residue_checks = 0
    bezout_checks_total = 0
    for idx in range(TRIALS):
        k = det_256("secret_key", idx)
        residues = [k % m for m in SMALL_PRIMES]
        k_rec, M, bez = iterative_crt(residues, SMALL_PRIMES)
        bezout_checks_total += bez
        if M == product and k_rec == k:
            exact_recoveries += 1
        else:
            violations += 1
        if all(k_rec % m == r for m, r in zip(SMALL_PRIMES, residues)):
            residue_checks += 1
        else:
            violations += 1
        # also verify pairwise residue consistency: (k - k_rec) % product == 0
        if (k - k_rec) % product == 0:
            residue_checks += 1
        else:
            violations += 1

    out = {
        "task": "T-8139",
        "ok": violations == 0 and exact_recoveries == TRIALS,
        "violations": violations,
        "trials": TRIALS,
        "small_subgroup_orders": len(SMALL_PRIMES),
        "all_orders_prime": primes_ok,
        "pairwise_coprime": pairwise_coprime,
        "product_bits": product_bits,
        "product_exceeds_256_bits": product > (1 << 256),
        "exact_256bit_recoveries": exact_recoveries,
        "residue_consistency_checks": residue_checks,
        "bezout_identity_checks": bezout_checks_total,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8139 Bezout CRT secret-key recovery verifier: 50 x 256-bit keys via 30 small coprime orders.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
