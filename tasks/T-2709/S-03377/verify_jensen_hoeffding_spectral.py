#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Jensen's Inequality, Markov/Chebyshev/Chernoff, & Hermitian Spectrum."""
import json
import math
import time


def verify_jensen_and_tails():
    # 1. Jensen with convex f(x) = x^2 and f(x) = exp(x)
    ws = [0.1, 0.25, 0.35, 0.3]
    xs = [-2.0, 0.5, 1.5, 4.0]
    mu = sum(w * x for w, x in zip(ws, xs))
    assert mu * mu <= sum(w * x * x for w, x in zip(ws, xs)) + 1e-12
    assert math.exp(mu) <= sum(w * math.exp(x) for w, x in zip(ws, xs)) + 1e-12

    # 2. Binomial(10, 1/2) discrete distribution: Markov, Chebyshev, & Chernoff-Hoeffding
    n = 10
    probs = [math.comb(n, k) / (1 << n) for k in range(n + 1)]
    mean = sum(p * k for k, p in enumerate(probs))
    var = sum(p * (k - mean) ** 2 for k, p in enumerate(probs))
    for t in (6.0, 7.0, 8.0, 9.0):
        tail = sum(p for k, p in enumerate(probs) if k >= t)
        assert t * tail <= mean + 1e-12
        dev = t - mean
        dev_tail = sum(p for k, p in enumerate(probs) if abs(k - mean) >= dev)
        assert (dev * dev) * dev_tail <= var + 1e-12
        for lam in (0.2, 0.5, 1.0):
            mgf = sum(p * math.exp(lam * k) for k, p in enumerate(probs))
            assert tail <= math.exp(-lam * t) * mgf + 1e-12
    return 4


def verify_hermitian_spectrum():
    # Explicit 2x2 complex Hermitian matrix A = [[3, 1 - 2j], [1 + 2j, 3]]
    # Eigenvalues: 3 + sqrt(5) and 3 - sqrt(5) (both strictly real!)
    A = [[3 + 0j, 1 - 2j], [1 + 2j, 3 + 0j]]
    for i in range(2):
        for j in range(2):
            assert A[i][j] == A[j][i].conjugate()
    s5 = math.sqrt(5.0)
    lam1, lam2 = 3.0 + s5, 3.0 - s5
    v1 = [1 - 2j, s5 + 0j]
    v2 = [1 - 2j, -s5 + 0j]
    for lam, v in ((lam1, v1), (lam2, v2)):
        Av = [sum(A[i][j] * v[j] for j in range(2)) for i in range(2)]
        for i in range(2):
            assert abs(Av[i] - lam * v[i]) < 1e-12
    # Distinct eigenspaces are strictly orthogonal: <v1, v2> = 0
    ip = sum(v1[i].conjugate() * v2[i] for i in range(2))
    assert abs(ip) < 1e-12
    return 2


def main():
    t0 = time.perf_counter()
    jt = verify_jensen_and_tails()
    hs = verify_hermitian_spectrum()
    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "all_checks_passed": True,
        "jensen_tail_checks": jt,
        "hermitian_eigenvectors_checked": hs,
        "elapsed_s": elapsed,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
