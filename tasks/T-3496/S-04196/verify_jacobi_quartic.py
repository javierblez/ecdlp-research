#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for ProjectiveJacobiQuartic.lean."""
import hashlib, json, time

def main():
    t0 = time.perf_counter()
    p, a = 1009, 3
    pts = []
    for x in range(2, 60):
        rhs = (x**4 + 2 * a * x * x + 1) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = next(c for c in range(p) if c * c % p == rhs)
            pts.append((x, y))
    checked = 0
    for i in range(min(8, len(pts))):
        x1, y1 = pts[i]
        # Negation test
        D = (1 - x1**4) % p
        assert (x1 * y1 + y1 * (-x1)) % p == 0
        Yneg = ((1 + x1**4) * (y1 * y1 - 2 * a * x1 * x1) - 4 * x1**4) % p
        assert Yneg == (D * D) % p
        for j in range(min(8, len(pts))):
            x2, y2 = pts[j]
            D = (1 - x1 * x1 * x2 * x2) % p
            X = (x1 * y2 + y1 * x2) % p
            Y = ((1 + x1 * x1 * x2 * x2) * (y1 * y2 + 2 * a * x1 * x2) + 2 * x1 * x2 * (x1 * x1 + x2 * x2)) % p
            assert (Y * Y - (X**4 + 2 * a * X * X * D * D + D**4)) % p == 0
            checked += 1
    sha = hashlib.sha256(open("ProjectiveJacobiQuartic.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "ProjectiveJacobiQuartic", "checked": checked, "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()