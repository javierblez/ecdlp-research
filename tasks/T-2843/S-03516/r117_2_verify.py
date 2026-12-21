#!/usr/bin/env python3
"""R117.2 pure-Python stdlib verifier: Pollard-Kangaroo AM-GM lower bound 4*W <= (W/(2m) + 2m)^2."""
import json

def main():
    checks = 0
    for W in [100, 4096, 65536, 1048576]:
        for m in [1, 4, 16, 64, 256, 1024]:
            T = W / (2.0 * m) + 2.0 * m
            assert T * T + 1e-6 >= 4.0 * W
            checks += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R117.2", "checks_passed": checks, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
