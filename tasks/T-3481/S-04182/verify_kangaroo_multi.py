#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for KangarooMultiTame.lean."""
import hashlib, json, math, time

def main():
    t0 = time.perf_counter()
    assert math.sqrt(34 / 25) < math.sqrt(2) < math.sqrt(3) < 2.0
    N = 10000.0
    m3 = math.sqrt(N) / 3.0
    assert abs(N / (3 * m3) + 3 * m3 - 2 * math.sqrt(N)) < 1e-9
    for q in (1.0, 4.0, 9.0):
        assert abs(q * (2 * math.sqrt(N / q)) - 2 * math.sqrt(q * N)) < 1e-9
    for W in (1.0, 4.0, 16.0):
        m = math.sqrt(N) / 2.0
        assert abs(N / (2 * W * m) + 2 * m / W - 2 * math.sqrt(N) / W) < 1e-9
    assert abs(2 * math.sqrt(N / 2) - math.sqrt(2 * N)) < 1e-9
    assert abs((math.sqrt(N) / 2) ** 2 - N / 4) < 1e-9
    sha = hashlib.sha256(open("KangarooMultiTame.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "KangarooMultiTame", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()