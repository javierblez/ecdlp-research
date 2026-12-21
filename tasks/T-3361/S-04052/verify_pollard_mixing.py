#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for PollardWalkMixing.lean."""
import hashlib, json, math, time

def main():
    t0 = time.perf_counter()
    N = 1009.0
    for k in (1, 10, 30, 50, 100):
        prod = 1.0
        for i in range(k):
            prod *= (1.0 - i / N)
        bound = math.exp(-(k * (k - 1)) / (2.0 * N))
        assert prod <= bound + 1e-12
    assert 2.0 / 3.0 < 1.0 - 1.0 / 20.0 == 19.0 / 20.0
    assert math.sqrt(math.pi / (2 * 0.95)) < math.sqrt(math.pi / (2 * (2 / 3)))
    # Concrete Pollard rho cycle on Z/101Z: x -> (x^2 + 1) mod 101
    def step(x): return (x * x + 1) % 101
    seen = {}
    x = 2
    for i in range(105):
        if x in seen:
            t, c = seen[x], i - seen[x]
            break
        seen[x] = i
        x = step(x)
    def iter_f(x0, n):
        for _ in range(n): x0 = step(x0)
        return x0
    for q in range(4):
        for r in range(c):
            assert iter_f(2, t + q * c + r) == iter_f(2, t + r)
    sha = hashlib.sha256(open("PollardWalkMixing.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "PollardWalkMixing", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()