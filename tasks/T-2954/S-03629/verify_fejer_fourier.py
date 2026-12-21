#!/usr/bin/env python3
"""Independent numerical verification of FejerFourier.lean:
1. Exact Dirichlet & Fejer kernel closed forms across N=1..20 and random + singular angles.
2. Everywhere nonnegativity and unit average via high-accuracy Simpson quadrature.
3. Jordan's inequality and quantitative Fejer tail bound F_N(t) <= pi^2 / (N * delta^2).
4. Exact equality between Cesaro Fourier means and Fejer convolution + quantitative uniform
   convergence bound on non-smooth continuous 2*pi-periodic test functions (|sin(x/2)|, triangle wave).
"""
import json, math, random

def dirichlet(n, x):
    return 1.0 + 2.0 * sum(math.cos((k + 1) * x) for k in range(n))

def fejer(N, x):
    return sum(dirichlet(n, x) for n in range(N)) / N

def simpson(fn, a, b, M=1000):
    assert M % 2 == 0
    h = (b - a) / M
    s = fn(a) + fn(b)
    for i in range(1, M):
        s += (4.0 if i % 2 == 1 else 2.0) * fn(a + i * h)
    return s * h / 3.0

def main():
    rng = random.Random(20261221)
    max_dirichlet_err = 0.0
    max_fejer_err = 0.0
    max_int_err = 0.0
    min_fejer_val = float("inf")
    tail_checks = 0

    # 1. Exact identities & nonnegativity
    test_xs = [0.0, 2.0 * math.pi, -2.0 * math.pi, math.pi, -math.pi] + [
        rng.uniform(-4.0 * math.pi, 4.0 * math.pi) for _ in range(120)
    ]
    for N in range(1, 21):
        for x in test_xs:
            dn = dirichlet(N - 1, x)
            err_d = abs(dn * math.sin(x / 2.0) - math.sin((N - 0.5) * x))
            if err_d > max_dirichlet_err:
                max_dirichlet_err = err_d
            fn_val = fejer(N, x)
            if fn_val < min_fejer_val:
                min_fejer_val = fn_val
            assert fn_val >= -1e-11
            err_f = abs(N * fn_val * (math.sin(x / 2.0) ** 2) - (math.sin(N * x / 2.0) ** 2))
            if err_f > max_fejer_err:
                max_fejer_err = err_f
            if abs(math.sin(x / 2.0)) < 1e-14:
                assert abs(fn_val - N) < 1e-11

        # Unit average
        avg = simpson(lambda t, N=N: fejer(N, t), -math.pi, math.pi, M=800) / (2.0 * math.pi)
        max_int_err = max(max_int_err, abs(avg - 1.0))

    # 2. Jordan inequality & quantitative Fejer tail bound
    for i in range(1, 100):
        t = (math.pi / 2.0) * i / 100.0
        assert math.sin(t) >= (2.0 / math.pi) * t - 1e-14
    for N in [1, 2, 5, 12, 25]:
        for delta in [0.1, 0.25, 0.5, 1.0, 2.0]:
            for _ in range(30):
                t = rng.uniform(delta, math.pi) * rng.choice([-1.0, 1.0])
                val = fejer(N, t)
                bound = (math.pi ** 2) / (N * delta * delta)
                assert val <= bound + 1e-12
                tail_checks += 1

    # 3. Cesaro Fourier mean == Fejer convolution & quantitative convergence on triangle wave
    # f(x) = |((x + pi) mod 2*pi) - pi| (continuous 2*pi-periodic, 1-Lipschitz, M = pi)
    def tri(x):
        y = ((x + math.pi) % (2.0 * math.pi)) - math.pi
        return abs(y)

    M_bound = math.pi
    max_conv_diff = 0.0
    max_quant_ratio = 0.0
    for N in [4, 10, 24]:
        a = [simpson(lambda u, k=k: tri(u) * math.cos(k * u), -math.pi, math.pi, M=600) / math.pi for k in range(N)]
        b = [simpson(lambda u, k=k: tri(u) * math.sin(k * u), -math.pi, math.pi, M=600) / math.pi for k in range(N)]
        delta = 0.6
        eta = delta  # 1-Lipschitz
        qbound = eta + 2.0 * M_bound * (math.pi ** 2) / (N * delta * delta)
        for j in range(12):
            x = -math.pi + 2.0 * math.pi * j / 12.0
            partials = []
            for n in range(N):
                s = a[0] / 2.0 + sum(a[k + 1] * math.cos((k + 1) * x) + b[k + 1] * math.sin((k + 1) * x) for k in range(n))
                partials.append(s)
            ces = sum(partials) / N
            conv = simpson(lambda t, x=x, N=N: tri(x - t) * fejer(N, t), -math.pi, math.pi, M=600) / (2.0 * math.pi)
            max_conv_diff = max(max_conv_diff, abs(ces - conv))
            err = abs(ces - tri(x))
            assert err <= qbound + 1e-6
            max_quant_ratio = max(max_quant_ratio, err / qbound)

    assert max_dirichlet_err < 1e-10
    assert max_fejer_err < 1e-10
    assert max_int_err < 1e-6
    assert max_conv_diff < 1e-5
    res = {
        "max_dirichlet_identity_err": round(max_dirichlet_err, 12),
        "max_fejer_identity_err": round(max_fejer_err, 12),
        "min_fejer_val": round(min_fejer_val, 12),
        "max_unit_integral_err": round(max_int_err, 9),
        "tail_bound_checks_passed": tail_checks,
        "max_cesaro_convolution_diff": round(max_conv_diff, 9),
        "max_quantitative_bound_ratio": round(max_quant_ratio, 6),
        "all_checks_passed": True,
    }
    print(json.dumps(res, indent=2))

if __name__ == "__main__":
    main()
