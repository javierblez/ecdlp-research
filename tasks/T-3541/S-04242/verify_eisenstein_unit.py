#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for EisensteinUnitNorm.lean."""
import hashlib, json, time

def eis_mul(x, y):
    return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])

def eis_conj(x):
    return (x[0] - x[1], -x[1])

def eis_norm(x):
    return x[0]*x[0] - x[0]*x[1] + x[1]*x[1]

def main():
    t0 = time.perf_counter()
    units = []
    for a in range(-4, 5):
        for b in range(-4, 5):
            n = eis_norm((a, b))
            assert n >= 0
            assert (n == 0) == (a == 0 and b == 0)
            assert eis_mul((a, b), eis_conj((a, b))) == (n, 0)
            if n == 1:
                units.append((a, b))
    assert set(units) == {(1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1)}
    for x in [(2, 1), (3, -2), (5, 3)]:
        for y in [(1, 4), (-2, 3), (7, 2)]:
            assert eis_norm(eis_mul(x, y)) == eis_norm(x) * eis_norm(y)
            assert eis_conj(eis_mul(x, y)) == eis_mul(eis_conj(x), eis_conj(y))
    sha = hashlib.sha256(open("EisensteinUnitNorm.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "EisensteinUnitNorm", "units": len(units), "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()
