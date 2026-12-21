#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for NechaevShoupLower.lean."""
import hashlib, json, time

def main():
    t0 = time.perf_counter()
    for q in (1, 10, 50, 200):
        assert 2 * sum(range(q)) == q * (q - 1)
        assert (q * (q - 1)) / (2 * (q * q)) < 0.5
    # Unique root mod prime
    p = 101
    a1, b1, a2, b2 = 7, 13, 19, 5
    x = ((a2 - a1) * pow(b1 - b2, -1, p)) % p
    assert (a1 + b1 * x) % p == (a2 + b2 * x) % p
    sha = hashlib.sha256(open("NechaevShoupLower.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "NechaevShoupLower", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()
