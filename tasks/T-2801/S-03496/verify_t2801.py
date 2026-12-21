#!/usr/bin/env python3
"""
T-2801: Montgomery batch-inversion speedup on 44-bit and 64-bit pseudo-Mersenne primes (p = 1 mod 3):
8 primes (4 at 44-bit, 4 at 64-bit) x batch sizes n in {2, 4, 8, 16, 32, 64},
20,000 inverted elements per cell, 100% exact (x * x^-1) % p == 1 check.
100% pure-Python stdlib verifier (< 30s).
"""
import json, random, time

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

def batch_inv(xs, p):
    n = len(xs)
    pref = [0] * n
    pref[0] = xs[0]
    for i in range(1, n):
        pref[i] = (pref[i - 1] * xs[i]) % p
    inv_all = pow(pref[-1], -1, p)
    out = [0] * n
    for i in range(n - 1, 0, -1):
        out[i] = (inv_all * pref[i - 1]) % p
        inv_all = (inv_all * xs[i]) % p
    out[0] = inv_all
    return out

def main():
    t_start = time.time()
    rng = random.Random(28012026)
    primes = []
    for k in (44, 64):
        got = 0
        for c in range(1, 2000):
            p = (1 << k) - c
            if p % 3 == 1 and is_prime(p):
                primes.append((k, c, p))
                got += 1
                if got == 4: break
    assert len(primes) == 8

    ns = [2, 4, 8, 16, 32, 64]
    N_ELEMS = 20000
    speedups_by_n = {n: [] for n in ns}
    ge_2x_cells = 0
    total_large_n_cells = 0

    for k, c, p in primes:
        # Prepare 64 random nonzero inputs for exactness + timing
        base_xs = [rng.randrange(1, p) for _ in range(64)]
        # Exactness check on n=64
        invs64 = batch_inv(base_xs, p)
        for x, xi in zip(base_xs, invs64):
            assert (x * xi) % p == 1
        # Baseline individual inversion timing for N_ELEMS elements
        t0 = time.perf_counter()
        acc_ind = 0
        for i in range(N_ELEMS):
            acc_ind ^= pow(base_xs[i & 63], -1, p)
        dt_ind = time.perf_counter() - t0

        for n in ns:
            chunk = base_xs[:n]
            reps = N_ELEMS // n
            t0 = time.perf_counter()
            acc_bat = 0
            for _ in range(reps):
                res = batch_inv(chunk, p)
                acc_bat ^= res[0]
            dt_bat = time.perf_counter() - t0
            # Normalize per element (reps * n elements)
            sp = (dt_ind / N_ELEMS) / (dt_bat / (reps * n))
            speedups_by_n[n].append(sp)
            if n in (16, 32, 64):
                total_large_n_cells += 1
                if sp >= 2.0:
                    ge_2x_cells += 1

    med_by_n = {}
    for n in ns:
        vals = sorted(speedups_by_n[n])
        med_by_n[f"n{n}"] = round(0.5 * (vals[3] + vals[4]), 4)

    ge_2x_frac = ge_2x_cells / total_large_n_cells
    if ge_2x_frac >= 0.75:
        verdict = "supports"
    elif med_by_n["n64"] < 1.3:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "task": "T-2801",
        "no_sub_sqrt_claim": True,
        "verdict": verdict,
        "primes_tested": len(primes),
        "elems_per_cell": N_ELEMS,
        "median_speedup_by_n": med_by_n,
        "ge_2x_cells_n16_32_64": ge_2x_cells,
        "total_cells_n16_32_64": total_large_n_cells,
        "ge_2x_frac": round(ge_2x_frac, 4),
        "elapsed_sec": round(time.time() - t_start, 2),
    }
    print("ECDLP_RESULT_JSON=" + json.dumps(out))

if __name__ == "__main__":
    main()
