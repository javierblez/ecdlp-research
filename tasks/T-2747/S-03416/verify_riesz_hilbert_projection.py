#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Riesz-Frechet Representation & Hilbert Orthogonal Projection."""
import json
import math


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def norm2(u):
    return dot(u, u)


def gram_schmidt(basis):
    ortho = []
    for v in basis:
        w = list(v)
        for q in ortho:
            c = dot(w, q)
            w = [wi - c * qi for wi, qi in zip(w, q)]
        n = math.sqrt(norm2(w))
        ortho.append([wi / n for wi in w])
    return ortho


def main():
    # Verify Riesz representation, orthogonal projection, best approximation, Pythagoras, parallelogram, CS
    basis = [
        [1.0, 1.0, 0.0, 0.0, 0.0],
        [0.0, 1.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 1.0, 2.0, 1.0],
    ]
    Q = gram_schmidt(basis)
    test_vectors = [
        [3.0, -2.0, 5.0, 1.0, -4.0],
        [1.5, 2.5, -3.5, 4.5, 0.5],
        [-2.0, 7.0, 0.0, -1.0, 3.0],
        [0.2, -0.8, 1.4, -2.2, 3.6],
    ]
    proj_checks = 0
    riesz_checks = 0
    para_checks = 0
    for x in test_vectors:
        # Orthogonal projection p onto span(Q)
        p = [0.0] * len(x)
        for q in Q:
            c = dot(x, q)
            p = [pi + c * qi for pi, qi in zip(p, q)]
        r = [xi - pi for xi, pi in zip(x, p)]
        # Orthogonality to every basis vector
        for b in basis:
            assert abs(dot(r, b)) < 1e-12
        # Exact Pythagoras ||x||^2 = ||p||^2 + ||x - p||^2
        assert abs(norm2(x) - (norm2(p) + norm2(r))) < 1e-11
        # Best approximation against perturbations in K
        for coeffs in [(1, 0, 0), (0, -2, 1), (0.5, 0.5, -0.5)]:
            k = [sum(coeffs[j] * basis[j][i] for j in range(3)) for i in range(5)]
            diff_k = [xi - ki for xi, ki in zip(x, k)]
            diff_pk = [pi - ki for pi, ki in zip(p, k)]
            assert abs(norm2(diff_k) - (norm2(r) + norm2(diff_pk))) < 1e-11
            assert norm2(r) <= norm2(diff_k) + 1e-12
        proj_checks += 1
        # Riesz functional f(z) = <x, z>: operator norm equals ||x|| attained at x / ||x||
        nx = math.sqrt(norm2(x))
        unit_x = [xi / nx for xi in x]
        assert abs(dot(x, unit_x) - nx) < 1e-12
        riesz_checks += 1
    for i, x in enumerate(test_vectors):
        for y in test_vectors[i:]:
            s = [a + b for a, b in zip(x, y)]
            d = [a - b for a, b in zip(x, y)]
            assert abs((norm2(s) + norm2(d)) - 2.0 * (norm2(x) + norm2(y))) < 1e-11
            assert abs(dot(x, y)) <= math.sqrt(norm2(x) * norm2(y)) + 1e-12
            para_checks += 1
    out = {
        "projection_pythagoras_checks": proj_checks,
        "riesz_isometry_checks": riesz_checks,
        "parallelogram_cs_checks": para_checks,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
