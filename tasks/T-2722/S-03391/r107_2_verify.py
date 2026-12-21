#!/usr/bin/env python3
"""R107.2 companion numerical verifier: Sidon Pigeonhole bound, exact additive-energy
minimum E(S)=2m^2-m, and exact fourth-moment spectral identity sum |hat{mu}(k)|^4 = r*E(S)/m^4."""
import cmath, json, math, random

PRIMES = [101, 211, 307, 521, 787, 1019, 1511, 2053]

def additive_energy(S, r):
    cnt = {}
    for a in S:
        for b in S:
            s = (a + b) % r
            cnt[s] = cnt.get(s, 0) + 1
    return sum(c * c for c in cnt.values())

def find_sidon(r, m, rng):
    for _ in range(300):
        S = [rng.randrange(r)]
        diffs = set()
        cand = [x for x in range(r) if x != S[0]]
        rng.shuffle(cand)
        for x in cand:
            nd = set()
            ok = True
            for s in S:
                d1, d2 = (x - s) % r, (s - x) % r
                if d1 in diffs or d2 in diffs or d1 in nd or d2 in nd or d1 == d2:
                    ok = False
                    break
                nd.add(d1); nd.add(d2)
            if ok:
                S.append(x); diffs.update(nd)
                if len(S) == m:
                    return sorted(S)
    return None

def main():
    rng = random.Random(10702)
    checks = 0
    max_m4_err = 0.0
    for r in PRIMES:
        for m in [6, 8, 12]:
            if m * (m - 1) > r - 1:
                continue
            S = find_sidon(r, m, rng)
            assert S is not None
            E = additive_energy(S, r)
            assert E == 2 * m * m - m
            # Exact fourth moment over all k = 0..r-1
            m4 = 0.0
            for k in range(r):
                acc = sum(cmath.exp(-2j * math.pi * ((k * a) % r) / r) for a in S) / m
                m4 += abs(acc) ** 4
            expected = r * E / (m ** 4)
            max_m4_err = max(max_m4_err, abs(m4 - expected))
            # Also check random set has E(R) >= 2m^2 - m
            R = rng.sample(range(r), m)
            assert additive_energy(R, r) >= 2 * m * m - m
            checks += 1
    out = {
        "step": "R107.2",
        "checks_passed": checks,
        "max_fourth_moment_error": max_m4_err,
        "sidon_min_energy_verified": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON=" + json.dumps(out))

if __name__ == "__main__":
    main()
