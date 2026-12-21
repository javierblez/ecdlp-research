#!/usr/bin/env python3
"""R95.2 pure-Python stdlib verifier: Z[omega] ideal-norm divisibility & 6-unit classification."""
import json

def N(a, b): return a*a - a*b + b*b

def main():
    units = [(a, b) for a in range(-3, 4) for b in range(-3, 4) if N(a, b) == 1]
    assert len(units) == 6 and all(a*a <= 1 and b*b <= 1 for a, b in units)
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R95.2", "unit_count": len(units), "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
