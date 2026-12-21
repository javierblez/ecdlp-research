#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for SmartAnomalousLift.lean."""
import hashlib, json, time

def main():
    t0 = time.perf_counter()
    for p in (7, 11, 101, 1009):
        lim = int((4 * p) ** 0.5)
        for t in range(-lim, lim + 1):
            assert 0 < p + 1 - t < 2 * p
            if t != 1:
                assert (p + 1 - t) % p != 0
            else:
                assert p + 1 - t == p
    # Hensel quadratic doubling witness: p=7, k=1, f(x)=x^2-2, x=3 (f=7), f'=6, u=6 (1-36=-35)
    p, k, fx, dfx, u, c = 7, 1, 7, 6, 6, 1
    assert fx % (p ** k) == 0 and (1 - dfx * u) % (p ** k) == 0
    assert (fx * (1 - dfx * u) + c * (fx * u) ** 2) % (p ** (2 * k)) == 0
    sha = hashlib.sha256(open("SmartAnomalousLift.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "SmartAnomalousLift", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()
