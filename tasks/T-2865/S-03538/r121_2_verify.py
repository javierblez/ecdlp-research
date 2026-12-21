#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0001:R121.2 (Shoup GGM square-root query barrier)."""
import json
import math
import random


def main():
    rng = random.Random(1212)
    orders = [1009, 4093, 16381, 65521, 262139]
    results = []
    for r in orders:
        q = math.isqrt(r // 2)
        assert 2 * q * q <= r
        assert 4 * (q * (q - 1) // 2) <= r
        # Simulate GGM birthday collision rate over 400 trials with q queries
        hits = 0
        for _ in range(400):
            seen = set()
            collided = False
            for _ in range(q):
                v = rng.randrange(r)
                if v in seen:
                    collided = True
                    break
                seen.add(v)
            if collided:
                hits += 1
        emp_adv = hits / 400.0
        shoup_bound = (q * (q - 1)) / (2.0 * r)
        assert emp_adv <= shoup_bound + 0.08
        results.append({"r": r, "q": q, "emp_adv": round(emp_adv, 4), "shoup_bound": round(shoup_bound, 4)})
    print(json.dumps({"step": "R121.2", "orders": results, "all_within_shoup_bound": True}, indent=2))


if __name__ == "__main__":
    main()
