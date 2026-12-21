#!/usr/bin/env python3
"""T-2762 (J0-Dichotomy.3) pure-Python stdlib verifier: 30-prime census contrasting
15 primes p = 2 mod 3 (100% supersingular, k=2) vs 15 primes p = 1 mod 3 (0% supersingular, exact phi)."""
import json, time

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5)+1):
        if n % d == 0: return False
    return True

def main():
    t0 = time.time()
    p_mod2 = [p for p in range(101, 600) if is_prime(p) and p % 3 == 2][:15]
    p_mod1 = [p for p in range(101, 600) if is_prime(p) and p % 3 == 1][:15]
    assert len(p_mod2) == 15 and len(p_mod1) == 15
    ss_count_mod2 = 0
    for p in p_mod2:
        cnt = 1
        for x in range(p):
            rhs = (x * x * x + 7) % p
            if rhs == 0: cnt += 1
            elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
        if cnt == p + 1:
            ss_count_mod2 += 1
    assert ss_count_mod2 == 15
    ss_count_mod1 = 0
    endo_verified = 0
    for p in p_mod1:
        cnt = 1
        for x in range(p):
            rhs = (x * x * x + 7) % p
            if rhs == 0: cnt += 1
            elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
        if cnt == p + 1:
            ss_count_mod1 += 1
        # Verify order-3 endomorphism beta
        for g in range(2, p):
            beta = pow(g, (p - 1) // 3, p)
            if beta != 1 and (beta * beta + beta + 1) % p == 0:
                endo_verified += 1
                break
    assert ss_count_mod1 == 0 and endo_verified == 15
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "task": "T-2762",
        "primes_mod2_tested": 15,
        "supersingular_in_mod2": ss_count_mod2,
        "primes_mod1_tested": 15,
        "supersingular_in_mod1": ss_count_mod1,
        "ordinary_endo_verified": endo_verified,
        "elapsed_sec": round(time.time() - t0, 2),
        "no_sub_sqrt_claim": True,
    }))

if __name__ == "__main__":
    main()
