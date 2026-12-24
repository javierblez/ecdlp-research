#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8397 (ECDLP.R404J0.H1):
pseudo-Mersenne two-stage reduction congruence and tight 0 <= S2 < 2p bound
modulo p_secp = 2^256 - 2^32 - 977.

Tests 1000 deterministic random 512-bit integers X = x0 + x1*2^256:
  y = x0 + c*x1,  y = s0 + s1*2^256,  S2 = s0 + c*s1
with c = 2^32 + 977, B = 2^256, p = B - c:
  - checks 0 <= s0 < B, 0 <= s1 <= c;
  - checks S2 ≡ X (mod p);
  - checks 0 <= S2 < 2p;
  - checks conditional subtraction S2 -> S2-p if needed gives exact X mod p.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

B = 1 << 256
C = (1 << 32) + 977
P = B - C
NUM_TESTS = 1000


def det_512(label):
    chunks = []
    ctr = 0
    while len(chunks) * 32 < 64:
        chunks.append(hashlib.sha256(f"{label}:{ctr}".encode("ascii")).digest())
        ctr += 1
    return int.from_bytes(b"".join(chunks)[:64], "big")


def main():
    violations = 0
    exact_mod_ok = 0
    range_ok = 0
    stage_split_ok = 0
    s1_bound_ok = 0
    need_sub_p = 0
    max_s2_over_p = 0.0
    for i in range(NUM_TESTS):
        X = det_512(f"T-8397:X:{i}")
        x0 = X % B
        x1 = X // B
        y = x0 + C * x1
        s0 = y % B
        s1 = y // B
        if 0 <= s0 < B and 0 <= s1 <= C and x0 + C * x1 == s0 + s1 * B:
            stage_split_ok += 1
        else:
            violations += 1
        if 0 <= s1 <= C:
            s1_bound_ok += 1
        S2 = s0 + C * s1
        if (X - S2) % P == 0:
            exact_mod_ok += 1
        else:
            violations += 1
        if 0 <= S2 < 2 * P:
            range_ok += 1
        else:
            violations += 1
        max_s2_over_p = max(max_s2_over_p, S2 / P)
        red = S2 - P if S2 >= P else S2
        if S2 >= P:
            need_sub_p += 1
        if red == X % P and 0 <= red < P:
            pass
        else:
            violations += 1

    out = {
        "task_id": "T-8397",
        "theorem": "ECDLP.R404J0.H1",
        "modulus": "secp256k1 p = 2^256 - 2^32 - 977",
        "p_bits": P.bit_length(),
        "c": C,
        "tests": NUM_TESTS,
        "stage_split_checks_ok": stage_split_ok,
        "s1_le_c_ok": s1_bound_ok,
        "congruence_mod_p_ok": exact_mod_ok,
        "s2_in_0_2p_ok": range_ok,
        "max_s2_over_p": round(max_s2_over_p, 6),
        "conditional_subtractions": need_sub_p,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and stage_split_ok == NUM_TESTS
            and s1_bound_ok == NUM_TESTS
            and exact_mod_ok == NUM_TESTS
            and range_ok == NUM_TESTS
        ),
    }
    print("T-8397 pseudo-Mersenne two-stage reduction verifier modulo secp256k1 p: 1000 tests.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
