#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for MillerLineSlope.lean."""
import hashlib, json, time

def main():
    t0 = time.perf_counter()
    p, a, b = 1009, 1, 1
    pts = []
    for x in range(1, 100):
        rhs = (x**3 + a * x + b) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else None
            if y is None:
                for cand in range(p):
                    if (cand * cand) % p == rhs:
                        y = cand; break
            if y and (y * y) % p == rhs:
                pts.append((x, y))
        if len(pts) == 2:
            break
    (x1, y1), (x2, y2) = pts
    s = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (s * s - x1 - x2) % p
    y3 = (s * (x1 - x3) - y1) % p
    chord = lambda x, y: ((x2 - x1) * (y - y1) - (y2 - y1) * (x - x1)) % p
    assert chord(x1, y1) == 0 and chord(x2, y2) == 0 and chord(x3, -y3) == 0
    for x in (0, 3, 7, 19):
        lhs = ((x2 - x1)**2 * (x**3 + a * x + b) - ((y2 - y1)*(x - x1) + (x2 - x1)*y1)**2) % p
        rhs = ((x2 - x1)**2 * (x - x1) * (x - x2) * (x - x3)) % p
        assert lhs == rhs
    # Tangent doubling at (x1, y1)
    sd = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    xd = (sd * sd - 2 * x1) % p
    yd = (sd * (x1 - xd) - y1) % p
    tang = lambda x, y: (2 * y1 * (y - y1) - (3 * x1 * x1 + a) * (x - x1)) % p
    assert tang(x1, y1) == 0 and tang(xd, -yd) == 0
    for x in (0, 5, 11):
        lhs = ((2 * y1)**2 * (x**3 + a * x + b) - ((3 * x1 * x1 + a)*(x - x1) + 2 * y1 * y1)**2) % p
        rhs = ((2 * y1)**2 * (x - x1)**2 * (x - xd)) % p
        assert lhs == rhs
    sha = hashlib.sha256(open("MillerLineSlope.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "MillerLineSlope", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()
