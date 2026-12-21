#!/usr/bin/env python3
"""R111.2 stdlib verifier: Parallel DP memory-tail product and AM-GM lower bound."""
import json

def main():
    for W in [1, 4, 16, 64]:
        for T_coll in [100, 1000, 10000]:
            for theta in [0.01, 0.05, 0.1, 0.25]:
                M = theta * T_coll
                T_tail = W / theta
                assert abs(M * T_tail - W * T_coll) < 1e-9
                assert (M + T_tail) ** 2 + 1e-9 >= 4 * W * T_coll
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R111.2", "checks_passed": 48, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
