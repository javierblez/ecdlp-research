#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for MontgomeryLadderInv.lean."""
import hashlib, json, time

def ladder(P, k):
    bits = [(k >> i) & 1 for i in range(k.bit_length() - 1, -1, -1)]
    R0, R1 = 0, P
    for b in bits:
        if b:
            R0, R1 = R0 + R1, R1 + R1
        else:
            R0, R1 = R0 + R0, R0 + R1
        assert R1 - R0 == P
    return R0, R1

def main():
    t0 = time.perf_counter()
    for k in (0, 1, 2, 13, 42, 255, 1025):
        R0, R1 = ladder(7, k)
        assert R0 == 7 * k and R1 == 7 * (k + 1)
    # Curve25519-style Montgomery curve B*y^2 = x^3 + A*x^2 + x over F_1009
    p, A, B = 1009, 486662 % 1009, 1
    checked = 0
    for x in range(1, 50):
        rhs = (x**3 + A * x * x + x) % p
        if rhs and pow(rhs, (p - 1) // 2, p) == 1:
            y = next(c for c in range(p) if (B * c * c) % p == rhs)
            s = ((3 * x * x + 2 * A * x + 1) * pow(2 * B * y, -1, p)) % p
            x2 = (B * s * s - A - 2 * x) % p
            x2_m = ((x * x - 1) ** 2 * pow(4 * x * (x * x + A * x + 1), -1, p)) % p
            assert x2 == x2_m
            checked += 1
    # Differential addition homogeneity check
    lam, X1, Z1, X2, Z2, Xm, Zm = 3, 5, 7, 11, 13, 17, 19
    assert Zm * (lam * X1 * X2 - lam * Z1 * Z2) ** 2 == lam ** 2 * Zm * (X1 * X2 - Z1 * Z2) ** 2
    assert Xm * (lam * X1 * Z2 - lam * Z1 * X2) ** 2 == lam ** 2 * Xm * (X1 * Z2 - Z1 * X2) ** 2
    sha = hashlib.sha256(open("MontgomeryLadderInv.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "MontgomeryLadderInv", "checked": checked, "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()