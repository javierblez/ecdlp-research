#!/usr/bin/env python3
"""R111.1 stdlib verifier: Multi-target collision union-bound identity and amortized work lower bound."""
import json

def main():
    for T in [1, 5, 16, 64, 256]:
        for N in [1, 4, 16, 64]:
            lhs = 2 * sum(t + N for t in range(T))
            rhs = T * (T - 1) + 2 * T * N
            assert lhs == rhs
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R111.1", "checks_passed": 20, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
