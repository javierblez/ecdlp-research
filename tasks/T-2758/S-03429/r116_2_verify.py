#!/usr/bin/env python3
"""R116.2 pure-Python stdlib verifier: Cheon AM-GM tradeoff and d=1 reversion."""
import json, math

def main():
    checks = 0
    for r in [1009, 4093, 16381, 65521]:
        for d in [1, 2, 3, 4, 6, 12]:
            if (r - 1) % d == 0:
                T1 = math.sqrt((r - 1) / d)
                T2 = math.sqrt(d)
                assert (T1*T1 + T2*T2)**2 + 1e-6 >= 4 * (r - 1)
                checks += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R116.2", "checks_passed": checks, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
