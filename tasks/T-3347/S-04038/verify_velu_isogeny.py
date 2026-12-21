#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for VeluIsogenyDeg23.lean."""
import hashlib, json, time

def main():
    t0 = time.perf_counter()
    p = 1009
    # Vélu 2-isogeny across 3 curves
    checked2 = 0
    for x0, a in ((5, 3), (11, 7), (17, 19)):
        b = (-(x0**3 + a * x0)) % p
        t = (3 * x0 * x0 + a) % p
        ap, bp = (a - 5 * t) % p, (b - 7 * x0 * t) % p
        for x in range(60):
            if x == x0:
                continue
            rhs = (x**3 + a * x + b) % p
            if pow(rhs, (p - 1) // 2, p) == 1:
                y = next(c for c in range(p) if (c * c) % p == rhs)
                d = (x - x0) % p
                X = (x + t * pow(d, -1, p)) % p
                Y = (y * (1 - t * pow(d, -2, p))) % p
                assert (Y * Y - (X**3 + ap * X + bp)) % p == 0
                # Cleared-denominator check
                lhs_c = (d * d * (y * (d * d - t))**2) % p
                rhs_c = ((x * d + t)**3 * d**3 + ap * (x * d + t) * d**5 + bp * d**6) % p
                assert lhs_c == rhs_c
                checked2 += 1
    # Vélu 3-isogeny across 3 curves
    checked3 = 0
    for x0, a in ((2, 5), (3, 11), (7, 13)):
        b = ((a * a - 3 * x0**4 - 6 * a * x0**2) * pow(12 * x0, -1, p)) % p
        assert (3 * x0**4 + 6 * a * x0**2 + 12 * b * x0 - a * a) % p == 0
        t = (6 * x0 * x0 + 2 * a) % p
        u = (4 * (x0**3 + a * x0 + b)) % p
        w = (u + x0 * t) % p
        ap, bp = (a - 5 * t) % p, (b - 7 * w) % p
        for x in range(60):
            if x == x0:
                continue
            rhs = (x**3 + a * x + b) % p
            if pow(rhs, (p - 1) // 2, p) == 1:
                y = next(c for c in range(p) if (c * c) % p == rhs)
                d = (x - x0) % p
                X = (x + t * pow(d, -1, p) + u * pow(d, -2, p)) % p
                Y = (y * (1 - t * pow(d, -2, p) - 2 * u * pow(d, -3, p))) % p
                assert (Y * Y - (X**3 + ap * X + bp)) % p == 0
                lhs_c = (y * (d**3 - t * d - 2 * u))**2 % p
                rhs_c = ((x * d * d + t * d + u)**3 + ap * (x * d * d + t * d + u) * d**4 + bp * d**6) % p
                assert lhs_c == rhs_c
                checked3 += 1
    sha = hashlib.sha256(open("VeluIsogenyDeg23.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "VeluIsogenyDeg23", "checked2": checked2, "checked3": checked3, "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()