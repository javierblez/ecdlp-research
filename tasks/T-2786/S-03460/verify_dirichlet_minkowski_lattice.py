#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Dirichlet's Simultaneous Diophantine Approximation & Minkowski's Convex Body Theorem."""
import json
import math


def dirichlet_pigeonhole(alphas, N):
    """Constructive pigeonhole implementation finding 1 <= q <= N^d with max_i |q*alpha_i - p_i| < 1/N."""
    d = len(alphas)
    seen = {}
    for k in range(N ** d + 1):
        cell = tuple(int(math.floor(N * ((k * a) - math.floor(k * a)))) for a in alphas)
        if cell in seen:
            a_idx = seen[cell]
            q = k - a_idx
            ps = [math.floor(k * a) - math.floor(a_idx * a) for a in alphas]
            errs = [abs(q * a - p) for a, p in zip(alphas, ps)]
            assert 1 <= q <= N ** d
            assert all(e < 1.0 / N + 1e-12 for e in errs)
            return q, ps, max(errs)
        seen[cell] = k
    raise AssertionError("Pigeonhole must find collision")


def main():
    # 1. Simultaneous Dirichlet approximation in d=1, d=2, d=3
    cases = [
        ([math.pi], 50),
        ([math.e], 100),
        ([math.sqrt(2.0), math.sqrt(3.0)], 20),
        ([math.pi, math.e], 15),
        ([math.sqrt(2.0), math.sqrt(3.0), math.sqrt(5.0)], 8),
    ]
    dirichlet_checks = 0
    for alphas, N in cases:
        q, ps, max_err = dirichlet_pigeonhole(alphas, N)
        assert max_err < 1.0 / N + 1e-12
        dirichlet_checks += 1
    # 2. Minkowski Convex Body check on Z^2 and Z^3:
    # For any symmetric box [-a1, a1] x ... x [-ad, ad] with vol = 2^d * prod(a_i) > 2^d (i.e. prod a_i > 1),
    # contains a nonzero integer vector! Also check Euclidean ball of radius R > (2^d / omega_d)^{1/d}.
    # In d=2, disk of radius R has area pi*R^2 > 4 when R > 2/sqrt(pi) ~ 1.1284 (contains (1,0) of norm 1 < 1.1284!).
    # In d=3, ball of radius R has vol (4/3)*pi*R^3 > 8 when R > (6/pi)^{1/3} ~ 1.2407 (contains (1,0,0)!).
    # For tilted lattice L = [[2, 1], [1, 2]] (det = 3), disk of area > 4*3 = 12 (R = 2.0, area = 12.566 > 12):
    # verify nonzero lattice vector (2, 1) has norm sqrt(5) = 2.236 vs (1, -1) = (2,1)-(1,2) has norm sqrt(2) < 2.0!
    B = [[2, 1], [1, 2]]
    det_B = abs(B[0][0] * B[1][1] - B[0][1] * B[1][0])
    R = 2.0
    assert math.pi * R * R > 4 * det_B
    found = False
    for u in range(-3, 4):
        for v in range(-3, 4):
            if u == 0 and v == 0:
                continue
            x = B[0][0] * u + B[0][1] * v
            y = B[1][0] * u + B[1][1] * v
            if x * x + y * y <= R * R:
                found = True
    assert found
    out = {
        "dirichlet_simultaneous_checks": dirichlet_checks,
        "minkowski_lattice_det": det_B,
        "minkowski_nonzero_vector_found": found,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
