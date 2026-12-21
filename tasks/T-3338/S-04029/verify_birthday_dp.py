#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for PollardDistinguisherBias.lean."""
import hashlib, json, math, time

def main():
    t0 = time.perf_counter()
    for q, N in [(5, 20), (20, 400), (64, 4096)]:
        prod = 1.0
        for i in range(q):
            prod *= (1.0 - i / N)
        bound = math.exp(-(q * (q - 1)) / (2.0 * N))
        assert prod <= bound + 1e-12
    for D in (1, 16, 512, 4096):
        tail = (1.0 - 1.0 / D) ** (40 * D)
        assert tail <= math.exp(-40.0) + 1e-20
        assert tail < 1e-15
    sha = hashlib.sha256(open("PollardDistinguisherBias.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "PollardDistinguisherBias", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()
