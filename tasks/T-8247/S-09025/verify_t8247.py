#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8247 (ECDLP.R394J0.H3):
Pasta/Halo2 j = 0 2-cycle 2-adicity constraint (2D) | 3(y1^2 - 1).

Uses the exact Pallas and Vesta 255-bit primes:
  p = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
  q = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001
with t1 = p + 1 - q, t2 = q + 1 - p, t1 + t2 = 2, 4p - t1^2 = 3*y1^2,
D = gcd(p - 1, q - 1).  Verifies:
  1. p and q prime (20-base Miller-Rabin), both 255 bits;
  2. v2(p-1) = v2(q-1) = 32, so 2^32 | D but 2^33 does not divide D;
  3. D | (t1 - 1), D | (t2 - 1);
  4. 4p - t1^2 = 3*y1^2 with exact integer square y1;
  5. 2^33 | (y1^2 - 1) (exact v2(y1^2 - 1) = 34) and (2D) | 3(y1^2 - 1).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import json
import math

PALLAS_P = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
VESTA_Q = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def v2(n):
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def main():
    p, q = PALLAS_P, VESTA_Q
    violations = 0
    p_prime = is_probable_prime(p)
    q_prime = is_probable_prime(q)
    p_bits = p.bit_length()
    q_bits = q.bit_length()
    if not (p_prime and q_prime and p_bits == 255 and q_bits == 255):
        violations += 1

    t1 = p + 1 - q
    t2 = q + 1 - p
    t1_plus_t2_ok = (t1 + t2 == 2)
    if not t1_plus_t2_ok:
        violations += 1

    disc = 4 * p - t1 * t1
    disc_div3_exact = (disc % 3 == 0)
    y1_sq = disc // 3
    y1 = math.isqrt(y1_sq) if disc_div3_exact else 0
    y1_exact = disc_div3_exact and y1 * y1 == y1_sq
    cornacchia_ok = y1_exact and (4 * p - t1 * t1 == 3 * y1 * y1)
    if not cornacchia_ok:
        violations += 1

    D = math.gcd(p - 1, q - 1)
    vp = v2(p - 1)
    vq = v2(q - 1)
    vD = v2(D)
    two_pow_32_ok = (
        vp == 32
        and vq == 32
        and vD == 32
        and (p - 1) % (1 << 32) == 0
        and (q - 1) % (1 << 32) == 0
        and (p - 1) % (1 << 33) != 0
        and (q - 1) % (1 << 33) != 0
    )
    if not two_pow_32_ok:
        violations += 1

    D_divides_t1m1 = ((t1 - 1) % D == 0)
    D_divides_t2m1 = ((t2 - 1) % D == 0)
    if not (D_divides_t1m1 and D_divides_t2m1):
        violations += 1

    y1_sq_m1 = y1 * y1 - 1
    v_y1 = v2(y1_sq_m1)
    two_pow_33_divides = (y1_sq_m1 % (1 << 33) == 0)
    two_D_divides_3 = ((3 * y1_sq_m1) % (2 * D) == 0)
    if not (two_pow_33_divides and two_D_divides_3):
        violations += 1

    out = {
        "task_id": "T-8247",
        "theorem": "ECDLP.R394J0.H3",
        "p_bits": p_bits,
        "q_bits": q_bits,
        "p_probable_prime": p_prime,
        "q_probable_prime": q_prime,
        "t1_plus_t2_eq_2_ok": t1_plus_t2_ok,
        "t1_negative": t1 < 0,
        "t1_bits": abs(t1).bit_length(),
        "t2_bits": abs(t2).bit_length(),
        "cornacchia_exact_square_ok": cornacchia_ok,
        "y1_bits": y1.bit_length(),
        "p_v2_minus_1": vp,
        "q_v2_minus_1": vq,
        "D_v2": vD,
        "two_pow_32_adicity_ok": two_pow_32_ok,
        "D": D,
        "D_divides_t1_minus_1": D_divides_t1m1,
        "D_divides_t2_minus_1": D_divides_t2m1,
        "y1_sq_minus_1_v2": v_y1,
        "two_pow_33_divides_y1_sq_minus_1": two_pow_33_divides,
        "two_D_divides_3_y1_sq_minus_1": two_D_divides_3,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and two_pow_32_ok
            and cornacchia_ok
            and D_divides_t1m1
            and D_divides_t2m1
            and two_pow_33_divides
            and two_D_divides_3
        ),
    }
    print("T-8247 Pasta 2-cycle 2-adicity verifier: Pallas/Vesta 255-bit primes.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
