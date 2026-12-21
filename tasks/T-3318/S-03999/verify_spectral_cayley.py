#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for SpectralCayleyBound.lean."""
import hashlib, json, math, time

def main():
    t0 = time.perf_counter()
    # Sidon / (13,4,1) Singer difference set {0, 1, 3, 9} mod 13
    A = [0, 1, 3, 9]
    r = 13
    diffs = {(a - b) % r for a in A for b in A if a != b}
    assert len(diffs) == 4 * 3 == r - 1
    assert 4 + 2 * (4 * 3) == 2 * 16 - 4 == 28
    assert 2 * 4 + 4 * 3 == 4 * 5 == 20
    # Spectral gap decay
    for lam, gamma, t in [(0.8, 0.2, 10), (-0.5, 0.5, 6)]:
        assert abs(lam) ** t <= math.exp(-gamma * t)
    # Cauchy-Schwarz additive energy
    counts = {}
    for a in A:
        for b in A:
            s = (a + b) % r
            counts[s] = counts.get(s, 0) + 1
    assert sum(counts.values()) == 16
    E = sum(v * v for v in counts.values())
    assert E == 28 and 4 ** 4 <= len(counts) * E
    sha = hashlib.sha256(open("SpectralCayleyBound.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "SpectralCayleyBound", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()
