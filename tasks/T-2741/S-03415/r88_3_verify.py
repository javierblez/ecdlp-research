#!/usr/bin/env python3
"""T-2741 (Sextic-CM.3) pure-Python stdlib verifier: Pseudo-Mersenne j=0 sextic-twist
order census across 12 primes p = 2^k - c (p = 1 mod 3)."""
import json, math, time

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p):
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R

def main():
    t0 = time.time()
    # 12 pseudo-Mersenne primes p = 2^k - c with p = 1 mod 3
    primes = []
    for k in range(11, 16):
        for c in range(1, 200):
            p = (1 << k) - c
            if p % 3 == 1 and is_prime(p):
                primes.append((p, k, c))
                if len(primes) >= 12:
                    break
        if len(primes) >= 12:
            break
    assert len(primes) == 12
    total_twists = 0
    prime_order_twists = 0
    for p, k, c in primes:
        # Find primitive root g mod p so b = g^0..g^5 gives all 6 sextic twists!
        facs = []
        rem = p - 1; d = 2
        while d * d <= rem:
            if rem % d == 0:
                facs.append(d)
                while rem % d == 0: rem //= d
            d += 1
        if rem > 1: facs.append(rem)
        g = 2
        while any(pow(g, (p - 1) // q, p) == 1 for q in facs):
            g += 1
        orders = []
        for i in range(6):
            b = pow(g, i, p)
            # Exact point count for p <= 2^15
            cnt = 1
            for x in range(p):
                rhs = (x * x * x + b) % p
                if rhs == 0: cnt += 1
                elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
            orders.append(cnt)
            total_twists += 1
            if is_prime(cnt):
                prime_order_twists += 1
        traces = [p + 1 - ord_i for ord_i in orders]
        assert sum(traces) == 0
        assert sum(orders) == 6 * (p + 1)
        assert sum(t * t for t in traces) == 12 * p
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "task": "T-2741",
        "pseudo_mersenne_primes": len(primes),
        "total_sextic_twists_certified": total_twists,
        "prime_order_twists": prime_order_twists,
        "all_sum_and_sq_identities_exact": True,
        "elapsed_sec": round(time.time() - t0, 2),
        "no_sub_sqrt_claim": True,
    }))

if __name__ == "__main__":
    main()
