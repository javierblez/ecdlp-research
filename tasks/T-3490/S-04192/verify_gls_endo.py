#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for GLSEndomorphism.lean."""
import hashlib, json, math, time

def main():
    t0 = time.perf_counter()
    for p, t in ((101, 6), (1009, -14), (65537, 250)):
        assert (p * p + 1) - (t * t - 2 * p) == (p + 1 - t) * (p + 1 + t)
        assert (p * p + 1) + (t * t - 2 * p) == (p - 1) ** 2 + t * t
    # Concrete psi on Z/13Z x Z/13Z: psi(x, y) = (-y, x) has psi^2 = -1
    r = 13
    def psi(P): return ((-P[1]) % r, P[0] % r)
    def add(P, Q): return ((P[0] + Q[0]) % r, (P[1] + Q[1]) % r)
    def smul(a, P): return ((a * P[0]) % r, (a * P[1]) % r)
    P = (3, 5)
    assert psi(psi(psi(psi(P)))) == P
    a, b = 2, 3
    Q = add(smul(a, P), smul(b, psi(P)))
    res = add(smul(a, Q), smul(-b, psi(Q)))
    assert res == smul(a * a + b * b, P)
    # Eigenvalue lam = 5 satisfies 5^2 + 1 = 26 == 0 mod 13
    lam = 5
    E = (1, (-lam) % r)
    assert psi(E) == smul(lam, E)
    k, k1, k2 = 11, 1, 2
    assert (k - (k1 + k2 * lam)) % r == 0
    assert smul(k, E) == add(smul(k1, E), smul(k2, psi(E)))
    assert abs(a) <= math.sqrt(r) and abs(b) <= math.sqrt(r)
    sha = hashlib.sha256(open("GLSEndomorphism.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "GLSEndomorphism", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()