#!/usr/bin/env python3
import json, statistics, sys, time
MASK = (1 << 64) - 1

def sm(x):
    x = (x + 0x9E3779B97F4A7C15) & MASK
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return x, z ^ (z >> 31)

def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, t = n - 1, 0
    while d % 2 == 0:
        d //= 2
        t += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(t - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def find_primes(k, cnt):
    out = []
    c = 1
    while len(out) < cnt:
        p = (1 << k) - c
        if p % 3 == 1 and is_prime(p):
            out.append((k, c, p))
        c += 1
    return out

def batch_inv(xs, p):
    n = len(xs)
    pref = [0] * n
    acc = 1
    for i in range(n):
        acc = acc * xs[i] % p
        pref[i] = acc
    inv = pow(acc, -1, p)
    out = [0] * n
    for i in range(n - 1, 0, -1):
        out[i] = inv * pref[i - 1] % p
        inv = inv * xs[i] % p
    out[0] = inv
    return out

def main():
    t0 = time.monotonic()
    primes = find_primes(44, 4) + find_primes(64, 4)
    for k, c, p in primes:
        assert is_prime(p) and p % 3 == 1 and p.bit_length() == k and c < 2 ** 16
    NS = (2, 4, 8, 16, 32, 64)
    TOTAL = 20000
    cells = {}
    exact_ok = True
    st = 12345
    for k, c, p in primes:
        xs = []
        for _ in range(TOTAL):
            st, z = sm(st)
            xs.append(1 + z % (p - 1))
        for n in NS:
            batches = [xs[i:i + n] for i in range(0, TOTAL, n)]
            ti, tb = [], []
            for rep in range(3):
                a = time.perf_counter()
                ind = [pow(x, -1, p) for x in xs]
                b = time.perf_counter()
                bat = []
                for B in batches:
                    bat.extend(batch_inv(B, p))
                d = time.perf_counter()
                ti.append(b - a)
                tb.append(d - b)
            if ind != bat or any(x * y % p != 1 for x, y in zip(xs, bat)):
                exact_ok = False
            cells[(k, c, n)] = statistics.median(ti) / statistics.median(tb)
    sp = {}
    for n in NS:
        sp[n] = statistics.median([v for (k, c, nn), v in cells.items() if nn == n])
    big = [v for (k, c, n), v in cells.items() if n >= 16]
    frac2 = sum(1 for v in big if v >= 2.0) / len(big)
    by_bits = {str(kk): {str(n): round(statistics.median([v for (k, c, nn), v in cells.items() if k == kk and nn == n]), 3) for n in NS} for kk in (44, 64)}
    if sp[64] < 1.3:
        verdict = "refutes"
    elif frac2 >= 0.75:
        verdict = "supports"
    else:
        verdict = "inconclusive"
    out = {"task": "T-2801", "ok": exact_ok, "no_sub_sqrt_claim": True, "inversions_per_cell": TOTAL,
           "exact_inverse_ok": exact_ok, "primes": [[k, c] for k, c, p in primes],
           "median_speedup_by_n": {str(n): round(v, 3) for n, v in sp.items()},
           "by_bits": by_bits, "frac_cells_n_ge16_ge_2x": round(frac2, 3),
           "verdict": verdict, "verify_s": round(time.monotonic() - t0, 1), "python": sys.version.split()[0]}
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))

if __name__ == "__main__":
    main()
