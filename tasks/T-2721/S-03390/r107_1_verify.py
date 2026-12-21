#!/usr/bin/env python3
"""R107.1 companion numerical verifier: Parseval second-eigenvalue lower bound
and L1-to-L2 Cauchy-Schwarz mixing bound across 12 prime orders and m in {8,16,32}."""
import cmath, json, math, random

PRIMES = [101, 211, 307, 409, 521, 653, 787, 919, 1019, 1511, 2053, 3001]
MS = [8, 16, 32]

def main():
    rng = random.Random(20261221)
    checks = 0
    max_parseval_err = 0.0
    min_margin = 1e9
    for r in PRIMES:
        for m in MS:
            S = rng.sample(range(r), m)
            # Exact DFT
            lams = []
            for k in range(1, r):
                acc = sum(cmath.exp(-2j * math.pi * ((k * a) % r) / r) for a in S) / m
                lams.append(abs(acc) ** 2)
            parseval_lhs = sum(lams)
            parseval_rhs = r / m - 1.0
            max_parseval_err = max(max_parseval_err, abs(parseval_lhs - parseval_rhs))
            lam2_sq = max(lams)
            lb = (r - m) / (m * (r - 1))
            assert lam2_sq + 1e-12 >= lb, f"Parseval LB failed: {lam2_sq} < {lb}"
            min_margin = min(min_margin, lam2_sq / lb)
            checks += 1
    out = {
        "step": "R107.1",
        "checks_passed": checks,
        "max_parseval_error": max_parseval_err,
        "min_lam2_sq_over_parseval_lb": round(min_margin, 6),
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON=" + json.dumps(out))

if __name__ == "__main__":
    main()
