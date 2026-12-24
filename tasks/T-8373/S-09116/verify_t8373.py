#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8373 (ECDLP.R369.H1):
Boneh-Boyen short-signature signing/exponent verification and cross-signature
relations over the BLS12-381 scalar field Fr (task-allowed concrete scalar
field, r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001).

For 30 deterministic messages m_i = SHA-256("T-8373:msg:i") mod r and a
deterministic secret x in [1,r-1]:
  - computes s_i = (x + m_i)^(-1) mod r (Boneh-Boyen signature exponent);
  - verifies s_i*(x + m_i) = 1 (mod r) and its rearrangement
    s_i*x + s_i*m_i = 1 (mod r) for 30/30 messages;
  - verifies the cross-signature identity
    (s_2 - s_1) + s_1*s_2*(m_2 - m_1) = 0 (mod r)
    for all 435 unordered pairs of the 30 signatures;
  - verifies that tampering s_i -> s_i + 1 fails exponent verification for
    each of the 30 signatures.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Scalar-field algebra only;
no pairing, general o(sqrt(r)) ECDLP, or cryptographic security claim.
"""
import hashlib
import json

Z = -0xD201000000010000
R = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
NUM_MESSAGES = 30
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def det_mod(label, mod_val):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return int.from_bytes(h, "big") % mod_val


def main():
    violations = 0
    r_prime = is_probable_prime(R)
    cyclotomic_ok = (R == Z**4 - Z**2 + 1)
    # Deterministic secret key x in [1, r-1].
    x = 1 + det_mod("T-8373:secret:x", R - 1)
    if not (r_prime and cyclotomic_ok and 1 <= x < R):
        violations += 1

    messages = []
    signatures = []
    for i in range(NUM_MESSAGES):
        m = det_mod(f"T-8373:msg:{i}", R)
        # Ensure x + m is nonzero mod r; deterministic fallback if needed.
        while (x + m) % R == 0:
            m = (m + 1) % R
        s = pow((x + m) % R, -1, R)
        messages.append(m)
        signatures.append(s)

    signatures_verified_ok = 0
    rearrangement_ok = 0
    tampered_rejected_ok = 0
    for i in range(NUM_MESSAGES):
        m = messages[i]
        s = signatures[i]
        t = (x + m) % R
        if (s * t) % R == 1:
            signatures_verified_ok += 1
        else:
            violations += 1
        if ((s * x + s * m - 1) % R) == 0:
            rearrangement_ok += 1
        else:
            violations += 1
        # Tampered signature s' = s + 1 must fail s'*(x+m) = 1 mod r
        # (since (s+1)t = 1 + t and t != 0 mod r).
        if ((s + 1) * t) % R != 1:
            tampered_rejected_ok += 1
        else:
            violations += 1

    cross_ok = 0
    cross_total = 0
    for i in range(NUM_MESSAGES):
        for j in range(i + 1, NUM_MESSAGES):
            cross_total += 1
            s1, s2 = signatures[i], signatures[j]
            m1, m2 = messages[i], messages[j]
            lhs = ((s2 - s1) + s1 * s2 * (m2 - m1)) % R
            if lhs == 0:
                cross_ok += 1
            else:
                violations += 1

    out = {
        "task_id": "T-8373",
        "theorem": "ECDLP.R369.H1",
        "scalar_field": "BLS12-381 Fr",
        "r_bits": R.bit_length(),
        "r_probable_prime": r_prime,
        "r_equals_z4_minus_z2_plus_1": cyclotomic_ok,
        "messages": NUM_MESSAGES,
        "signatures_verified_ok": signatures_verified_ok,
        "verification_rearrangement_ok": rearrangement_ok,
        "tampered_signatures_rejected_ok": tampered_rejected_ok,
        "cross_signature_pairs_tested": cross_total,
        "cross_signature_relations_ok": cross_ok,
        "named_curve_allowed_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and signatures_verified_ok == NUM_MESSAGES
            and rearrangement_ok == NUM_MESSAGES
            and tampered_rejected_ok == NUM_MESSAGES
            and cross_total == NUM_MESSAGES * (NUM_MESSAGES - 1) // 2
            and cross_ok == cross_total
        ),
    }
    print("T-8373 Boneh-Boyen scalar signing/verification verifier on BLS12-381 Fr: 30 messages.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
