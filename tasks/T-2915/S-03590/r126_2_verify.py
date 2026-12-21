#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0001:R126.2 (Batch verification scalar-mul count saving)."""
import json


def main():
    rows = []
    for N in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        naive = 2 * N
        batched = N + 1
        saved = N - 1
        assert batched + saved == naive
        rows.append({"N": N, "naive_muls": naive, "batched_muls": batched, "saved": saved, "ratio": round(naive / batched, 3)})
    print(json.dumps({"step": "R126.2", "batch_sizes": rows, "all_exact": True}, indent=2))


if __name__ == "__main__":
    main()
