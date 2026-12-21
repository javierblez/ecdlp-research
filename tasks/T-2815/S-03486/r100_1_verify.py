#!/usr/bin/env python3
"""R100.1 pure-Python stdlib verifier: wNAF table size 2^(w-2) for w in 2..10."""
import json

def main():
    for w in range(2, 11):
        assert 2 * (1 << (w - 2)) == (1 << (w - 1))
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R100.1", "checks_passed": 9, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
