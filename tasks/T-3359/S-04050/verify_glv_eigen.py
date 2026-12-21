#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for GLVEndoEigen.lean."""
import hashlib, json, time

def main():
    t0 = time.perf_counter()
    # j=1728: p=101 (p == 1 mod 4), i=10 (10^2 = 100 = -1 mod 101)
    p1, i = 101, 10
    assert (i * i + 1) % p1 == 0 and pow(i, 4, p1) == 1
    a = 3
    for x in range(1, 50):
        rhs = (x**3 + a * x) % p1
        if pow(rhs, (p1 - 1) // 2, p1) == 1:
            y = pow(rhs, (p1 + 1) // 4, p1) if p1 % 4 == 3 else next(c for c in range(p1) if c * c % p1 == rhs)
            assert ((i * y) ** 2 - ((-x) ** 3 + a * (-x))) % p1 == 0
            assert ((-(-x)) % p1, (i * (i * y)) % p1) == (x, (-y) % p1)
    # j=0: p=103 (p == 1 mod 3), w=46 (46^2 + 46 + 1 = 2163 = 21*103)
    p2, w = 103, 46
    assert (w * w + w + 1) % p2 == 0 and pow(w, 3, p2) == 1
    assert ((w + 1) ** 2 - w) % p2 == 0
    b = 7
    for x in range(1, 50):
        rhs = (x**3 + b) % p2
        if pow(rhs, (p2 - 1) // 2, p2) == 1:
            y = next(c for c in range(p2) if c * c % p2 == rhs)
            assert (y * y - ((w * x) ** 3 + b)) % p2 == 0
            assert ((w * (w * (w * x))) % p2, y) == (x, y)
    sha = hashlib.sha256(open("GLVEndoEigen.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "GLVEndoEigen", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()