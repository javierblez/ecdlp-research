#!/usr/bin/env python3
"""T-2754 (PM-Arith.3) pure-Python stdlib verifier: Benchmark pseudo-Mersenne 2^k - c folding
vs Montgomery REDC across k in {32, 44, 52, 64} (100,000 field muls per modulus, 100% bit-exact)."""
import json, random, time

MODULI = [
    (32, 5),   # 2^32 - 5 = 4294967291 (prime, = 1 mod 3)
    (44, 17),  # 2^44 - 17 (prime, = 1 mod 3? check!)
    (52, 47),  # 2^52 - 47
    (64, 59),  # 2^64 - 59
]

def is_prime(n):
    if n < 2: return False
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
        if n == a: return True
        if n % a == 0: return False
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in [2, 3, 5, 7, 11, 13, 17]:
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1: break
        else: return False
    return True

def main():
    t_start = time.time()
    rng = random.Random(2754)
    # Find smallest c with p = 2^k - c prime and p = 1 mod 3 for each k
    chosen = []
    for k in [32, 44, 52, 64]:
        for c in range(1, 500):
            p = (1 << k) - c
            if p % 3 == 1 and is_prime(p):
                chosen.append((k, c, p))
                break
    assert len(chosen) == 4
    results = {}
    N_MULS = 100000
    for k, c, p in chosen:
        mask = (1 << k) - 1
        R = 1 << k
        R_mask = R - 1
        p_inv_neg = (-pow(p, -1, R)) & R_mask
        # Generate pairs
        xs = [rng.randrange(p) for _ in range(256)]
        ys = [rng.randrange(p) for _ in range(256)]
        xs_m = [(x * R) % p for x in xs]
        ys_m = [(y * R) % p for y in ys]
        # Verify 256/256 bit-exactness first
        for i in range(256):
            prod = xs[i] * ys[i]
            # Pseudo-Mersenne fold
            t1 = (prod & mask) + c * (prod >> k)
            t2 = (t1 & mask) + c * (t1 >> k)
            while t2 >= p: t2 -= p
            assert t2 == prod % p
            # Montgomery REDC
            T = xs_m[i] * ys_m[i]
            m = (T * p_inv_neg) & R_mask
            U = (T + m * p) >> k
            if U >= p: U -= p
            assert U == ((xs[i] * ys[i]) * R) % p
        # Benchmark 100,000 muls
        t0 = time.perf_counter()
        acc_pm = 0
        for i in range(N_MULS):
            prod = xs[i & 255] * ys[(i * 7) & 255]
            t1 = (prod & mask) + c * (prod >> k)
            t2 = (t1 & mask) + c * (t1 >> k)
            if t2 >= p: t2 -= p
            if t2 >= p: t2 -= p
            acc_pm ^= t2
        dt_pm = time.perf_counter() - t0

        t0 = time.perf_counter()
        acc_mont = 0
        for i in range(N_MULS):
            T = xs_m[i & 255] * ys_m[(i * 7) & 255]
            m = (T * p_inv_neg) & R_mask
            U = (T + m * p) >> k
            if U >= p: U -= p
            acc_mont ^= U
        dt_mont = time.perf_counter() - t0
        results[f"k{k}"] = {
            "c": c,
            "pm_ms": round(dt_pm * 1000, 2),
            "mont_ms": round(dt_mont * 1000, 2),
            "pm_over_mont_ratio": round(dt_pm / dt_mont, 4),
            "bit_exact_256": True,
        }
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "task": "T-2754",
        "muls_per_modulus": N_MULS,
        "by_k": results,
        "elapsed_sec": round(time.time() - t_start, 2),
        "no_sub_sqrt_claim": True,
    }))

if __name__ == "__main__":
    main()
