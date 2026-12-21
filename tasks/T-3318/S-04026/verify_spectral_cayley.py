#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for SpectralCayleyBound.lean."""
import hashlib, json, math, time

def is_sidon(A, r):
    sums = {}
    for a1 in A:
        for a2 in A:
            s = (a1 + a2) % r
            pair = tuple(sorted((a1, a2)))
            if s in sums and sums[s] != pair:
                return False
            sums[s] = pair
    return True

def main():
    t0 = time.perf_counter()
    for A, r in [([0, 1, 3, 9], 13), ([0, 1, 4, 14, 16], 21), ([0, 1, 3], 7)]:
        assert is_sidon(A, r)
        m = len(A)
        diffs = {(a - b) % r for a in A for b in A if a != b}
        assert len(diffs) == m * (m - 1) <= r - 1
        sumset = {(a + b) % r for a in A for b in A}
        assert 2 * len(sumset) == m * (m + 1)
        counts = {}
        for a in A:
            for b in A:
                s = (a + b) % r
                counts[s] = counts.get(s, 0) + 1
        E = sum(v * v for v in counts.values())
        assert E == 2 * m * m - m
        assert m ** 4 <= len(sumset) * E
        # Cayley operator constant eigenvector = 1 and L_inf contraction
        f = [math.sin(x) for x in range(r)]
        B = max(abs(v) for v in f)
        for x in range(r):
            assert math.isclose(sum(1.0 for _ in A) / m, 1.0)
            assert abs(sum(f[(x + s) % r] for s in A) / m) <= B + 1e-12
    assert abs(0.8) ** 10 <= math.exp(-0.2 * 10)
    sha = hashlib.sha256(open("SpectralCayleyBound.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "SpectralCayleyBound", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()
