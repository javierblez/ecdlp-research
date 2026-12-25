#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8658:
Exact Barrett modular reduction for secp256k1 prime p and group order n.

For modulus m in {p, n} with b=2^256 and mu=floor(2^512 / m):
  q1 = x >> 255
  q2 = q1 * mu
  q  = q2 >> 257
  r0 = x - q * m
verify 0 <= r0 < 3*m, reduce r0 by at most 2 conditional subtractions of m,
record the exact subtraction-count histogram (0,1,2), and confirm 100%
bit-exact agreement with x % m across 10,000 deterministic random products
a*b (0 <= a,b < m) plus all extremal inputs
{0, m-1, m, 2m-1, (m-1)^2, m^2-1}.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental arithmetic
check only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random

P = (1 << 256) - (1 << 32) - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
P_HEX = hex(P)
N_HEX = hex(N)
BITS = 256
RANDOM_PAIRS = 10000


def barrett(x, m, mu):
    q1 = x >> (BITS - 1)
    q2 = q1 * mu
    q = q2 >> (BITS + 1)
    r0 = x - q * m
    r = r0
    subs = 0
    while r >= m:
        r -= m
        subs += 1
    return r, r0, subs


def run_modulus(name, m, seed):
    mu = (1 << (2 * BITS)) // m
    rng = random.Random(seed)
    hist = {0: 0, 1: 0, 2: 0}
    random_ok = 0
    stress = [
        0,
        m - 1,
        m,
        2 * m - 1,
        (m - 1) * (m - 1),
        m * m - 1,
    ]
    stress_ok = 0
    raw_lt3m_ok = 0
    raw_nonneg_ok = 0
    violations = 0

    def check(x):
        nonlocal raw_lt3m_ok, raw_nonneg_ok, violations
        r, r0, subs = barrett(x, m, mu)
        if 0 <= r0 < 3 * m:
            raw_lt3m_ok += 1
        if r0 >= 0:
            raw_nonneg_ok += 1
        if not (0 <= r0 < 3 * m):
            violations += 1
        if subs not in (0, 1, 2):
            violations += 1
        else:
            hist[subs] += 1
        if r == x % m and 0 <= r < m:
            return True
        violations += 1
        return False

    for _ in range(RANDOM_PAIRS):
        a = rng.randrange(0, m)
        b = rng.randrange(0, m)
        if check(a * b):
            random_ok += 1

    for x in stress:
        if check(x):
            stress_ok += 1

    return {
        f"{name}_hex": hex(m),
        f"{name}_barrett_mu_bits": mu.bit_length(),
        f"{name}_random_pairs": RANDOM_PAIRS,
        f"{name}_random_exact_ok": random_ok,
        f"{name}_stress_cases": len(stress),
        f"{name}_stress_exact_ok": stress_ok,
        f"{name}_raw_in_range_ok": raw_lt3m_ok,
        f"{name}_raw_nonnegative_ok": raw_nonneg_ok,
        f"{name}_sub0_count": hist[0],
        f"{name}_sub1_count": hist[1],
        f"{name}_sub2_count": hist[2],
        f"{name}_ok": (
            random_ok == RANDOM_PAIRS
            and stress_ok == len(stress)
            and raw_lt3m_ok == RANDOM_PAIRS + len(stress)
            and raw_nonneg_ok == RANDOM_PAIRS + len(stress)
        ),
    }, violations


def main():
    out = {
        "task": "T-8658",
        "curve": "secp256k1",
        "word_bits": BITS,
        "barrett_shift_q1": BITS - 1,
        "barrett_shift_q2": BITS + 1,
        "p_hex": P_HEX,
        "n_hex": N_HEX,
        "no_security_claim": True,
    }
    violations = 0
    res_p, vp = run_modulus("p", P, 865801)
    res_n, vn = run_modulus("n", N, 865802)
    out.update(res_p)
    out.update(res_n)
    violations += vp + vn
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and out["p_ok"]
        and out["n_ok"]
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
