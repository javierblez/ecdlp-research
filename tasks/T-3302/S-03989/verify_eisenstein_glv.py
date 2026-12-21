#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for EisensteinGLVNorm.lean."""
import hashlib
import json
import time
from fractions import Fraction


def eis_norm(a, b):
    return a * a - a * b + b * b


def mul_omega(a, b):
    return (-b, a - b)


def eis_mul(a, b, c, d):
    return (a * c - b * d, a * d + b * c - b * d)


def main():
    t0 = time.perf_counter()
    assert eis_norm(*eis_mul(5, 3, 7, -2)) == eis_norm(5, 3) * eis_norm(7, -2)
    a, b = 17, 29
    for _ in range(3):
        a, b = mul_omega(a, b)
        assert eis_norm(a, b) == eis_norm(17, 29)
    assert (a, b) == (17, 29)
    assert 4 * eis_norm(17, 29) == (2 * 17 - 29) ** 2 + 3 * 29 ** 2
    assert eis_norm(Fraction(1, 2), Fraction(-1, 2)) == Fraction(3, 4)
    assert eis_norm(Fraction(1, 3), Fraction(2, 3)) == Fraction(1, 3)
    assert eis_norm(Fraction(1, 2), Fraction(1, 2)) == Fraction(1, 4)
    sha = hashlib.sha256(open("EisensteinGLVNorm.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "EisensteinGLVNorm", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))


if __name__ == "__main__":
    main()
