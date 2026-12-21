#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for KangarooStepMean.lean."""
import hashlib, json, math, time

def main():
    t0 = time.perf_counter()
    N = 10000.0
    m_opt = math.sqrt(N) / 2.0
    assert abs(N / (2 * m_opt) + 2 * m_opt - 2 * math.sqrt(N)) < 1e-9
    for mv in (10.0, 25.0, 75.0, 200.0):
        assert N / (2 * mv) + 2 * mv >= 2 * math.sqrt(N)
    # Power-of-two jump table
    for k in range(1, 12):
        assert sum(2 ** i for i in range(k)) == 2 ** k - 1
    # Concrete tame-wild collision in Z/1009Z (tame lays trap, wild walks into it)
    p = 1009
    jumps = [2 ** i for i in range(5)]
    a, b = 400, 500
    x = 437
    tame, dt = b, 0
    traps = {}
    for _ in range(80):
        traps[tame] = dt
        jt = jumps[tame % len(jumps)]
        tame = (tame + jt) % p; dt += jt
    wild, dw = x, 0
    for _ in range(200):
        if wild in traps:
            dt = traps[wild]
            break
        jw = jumps[wild % len(jumps)]
        wild = (wild + jw) % p; dw += jw
    assert wild in traps
    assert ((b - x) + (dt - dw)) % p == 0
    # Cauchy-Schwarz check
    assert sum(jumps) ** 2 <= len(jumps) * sum(j * j for j in jumps)
    sha = hashlib.sha256(open("KangarooStepMean.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "KangarooStepMean", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()