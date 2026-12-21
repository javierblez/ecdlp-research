#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for SemaevG6Orbit.lean."""
import hashlib
import json
import time


def f3(b, x1, x2, x3, p):
    return ((x1 - x2) ** 2 * x3 ** 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 + (x1 * x1 * x2 * x2 - 4 * b * (x1 + x2))) % p


def main():
    t0 = time.perf_counter()
    p, b = 1000003, 7
    # beta^3 = 1 mod p (1000002 divisible by 3)
    beta = pow(2, (p - 1) // 3, p)
    assert beta != 1 and pow(beta, 3, p) == 1
    x1, x2, x3 = 11, 29, 53
    v = f3(b, x1, x2, x3, p)
    assert f3(b, x2, x1, x3, p) == v and f3(b, x1, x3, x2, p) == v and f3(b, x2, x3, x1, p) == v
    assert f3(b, (beta * x1) % p, (beta * x2) % p, (beta * x3) % p, p) == (beta * v) % p
    # Check real EC points on y^2 = x^3 + 7 mod p
    pts = []
    for x in range(1, 200):
        rhs = (x * x * x + b) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            if (y * y) % p == rhs:
                pts.append((x, y))
        if len(pts) == 2:
            break
    (x1, y1), (x2, y2) = pts
    s_p = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    xp = (s_p * s_p - x1 - x2) % p
    s_m = ((-y2 - y1) * pow(x2 - x1, -1, p)) % p
    xm = (s_m * s_m - x1 - x2) % p
    assert f3(b, x1, x2, xp, p) == 0 and f3(b, x1, x2, xm, p) == 0
    assert f3(b, (beta * x1) % p, (beta * x2) % p, (beta * xp) % p, p) == 0
    sha = hashlib.sha256(open("SemaevG6Orbit.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "SemaevG6Orbit", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))


if __name__ == "__main__":
    main()
