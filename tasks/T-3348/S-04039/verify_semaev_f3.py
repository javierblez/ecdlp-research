#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for SemaevF3Elimination.lean."""
import hashlib, json, time

def f3(a, b, x1, x2, x3, p):
    return ((x1 - x2)**2 * x3**2 - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 + (x1 * x2 - a)**2 - 4 * b * (x1 + x2)) % p

def main():
    t0 = time.perf_counter()
    p, a, b = 1009, 2, 3
    pts = []
    for x in range(1, 200):
        rhs = (x**3 + a * x + b) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else None
            if y is None:
                for cand in range(p):
                    if (cand * cand) % p == rhs:
                        y = cand; break
            if y and (y * y) % p == rhs:
                pts.append((x, y))
        if len(pts) == 4:
            break
    (x1, y1), (x2, y2) = pts[0], pts[1]
    s = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (s * s - x1 - x2) % p
    sd = ((y2 + y1) * pow(x2 - x1, -1, p)) % p
    xd = (sd * sd - x1 - x2) % p
    assert f3(a, b, x1, x2, x3, p) == 0
    assert f3(a, b, x2, x1, x3, p) == 0
    assert f3(a, b, x1, x3, x2, p) == 0
    assert f3(a, b, x1, x2, xd, p) == 0
    # Doubling abscissa
    s2 = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    x2P = (s2 * s2 - 2 * x1) % p
    assert f3(a, b, x1, x1, x2P, p) == 0
    # Discriminant identity
    disc = ((2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b))**2 - 4 * (x1 - x2)**2 * ((x1 * x2 - a)**2 - 4 * b * (x1 + x2))) % p
    rhs = (16 * (x1**3 + a * x1 + b) * (x2**3 + a * x2 + b)) % p
    assert disc == rhs
    sha = hashlib.sha256(open("SemaevF3Elimination.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "SemaevF3Elimination", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()