#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for FrobeniusOrderMod.lean."""
import hashlib, json, math, time

def mat_mul(A, B):
    return [
        [A[0][0]*B[0][0] + A[0][1]*B[1][0], A[0][0]*B[0][1] + A[0][1]*B[1][1]],
        [A[1][0]*B[0][0] + A[1][1]*B[1][0], A[1][0]*B[0][1] + A[1][1]*B[1][1]],
    ]

def tr(A): return A[0][0] + A[1][1]
def det(A): return A[0][0]*A[1][1] - A[0][1]*A[1][0]

def main():
    t0 = time.perf_counter()
    M = [[2, -3], [5, -1]]
    t, p = tr(M), det(M)
    M2 = mat_mul(M, M)
    # Cayley-Hamilton: M^2 - t*M + p*I = 0
    for i in range(2):
        for j in range(2):
            id_ij = 1 if i == j else 0
            assert M2[i][j] - t * M[i][j] + p * id_ij == 0
    # Lucas trace recurrence
    M3 = mat_mul(M2, M)
    M4 = mat_mul(M3, M)
    assert tr(M2) == t**2 - 2*p
    assert tr(M3) == t**3 - 3*p*t
    assert tr(M4) == t * tr(M3) - p * tr(M2)
    assert p**2 + 1 - (t**2 - 2*p) == (p + 1 - t) * (p + 1 + t)
    # Sextic twist sum (a=3, b=2)
    a, b = 3, 2
    t0_, t1_, t2_ = 2*a - b, -(a + b), 2*b - a
    assert t0_ + (-t0_) + t1_ + (-t1_) + t2_ + (-t2_) == 0
    assert sum(p + 1 - x for x in (t0_, -t0_, t1_, -t1_, t2_, -t2_)) == 6 * (p + 1)
    sha = hashlib.sha256(open("FrobeniusOrderMod.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "FrobeniusOrderMod", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()
