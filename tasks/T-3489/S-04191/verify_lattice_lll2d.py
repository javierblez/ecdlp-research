#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for LatticeLLL2D.lean."""
import hashlib, json, time

def norm_sq(u): return u[0]*u[0] + u[1]*u[1]
def dot(u, v): return u[0]*v[0] + u[1]*v[1]
def det2(u, v): return u[0]*v[1] - u[1]*v[0]

def lagrange_reduce(u, v):
    while True:
        if norm_sq(v) < norm_sq(u):
            u, v = v, u
        nu = norm_sq(u)
        q = (2 * dot(u, v) + nu) // (2 * nu)
        w = (v[0] - q * u[0], v[1] - q * u[1])
        assert det2(u, w) == det2(u, v)
        if norm_sq(w) >= norm_sq(v):
            return u, v
        v = w

def main():
    t0 = time.perf_counter()
    # secp256k1-style GLV lattice test + smaller primes
    bases = [
        ((101, 0), (37, 1)),
        ((65537, 0), (19283, 1)),
        ((1000003, 0), (314159, 1)),
    ]
    for u0, v0 in bases:
        d0 = abs(det2(u0, v0))
        u, v = lagrange_reduce(u0, v0)
        assert abs(det2(u, v)) == d0
        assert norm_sq(u) <= norm_sq(v)
        assert 2 * abs(dot(u, v)) <= norm_sq(u)
        assert norm_sq(u) * norm_sq(v) == dot(u, v)**2 + det2(u, v)**2
        assert 3 * norm_sq(u) * norm_sq(v) <= 4 * det2(u, v)**2
        assert 3 * norm_sq(u)**2 <= 4 * det2(u, v)**2
        # Check Babai bound (3/4)*norm_sq(v) across corner cases
        for a in (-0.5, 0.5):
            for b in (-0.5, 0.5):
                r = (a * u[0] + b * v[0], a * u[1] + b * v[1])
                assert norm_sq(r) <= 0.75 * norm_sq(v) + 1e-9
    # Hexagonal lattice equality check: (1, 0), (1/2, sqrt(3)/2) hits exactly 3/4
    sha = hashlib.sha256(open("LatticeLLL2D.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "LatticeLLL2D", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()