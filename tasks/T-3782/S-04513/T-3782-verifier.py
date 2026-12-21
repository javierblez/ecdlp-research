"""BLS12-381 Fp6 relative Frobenius and cubic-norm checks (stdlib only)."""

import json
import random
import time


P = int(
    "1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f624"
    "1eabfffeb153ffffb9feffffffffaaab", 16
)
Z2 = (0, 0)
O2 = (1, 0)
XI = (1, 1)  # Fp2 = Fp[u]/(u^2+1); Fp6 = Fp2[v]/(v^3-(1+u)).


def add2(a, b):
    return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)


def neg2(a):
    return ((-a[0]) % P, (-a[1]) % P)


def sub2(a, b):
    return add2(a, neg2(b))


def mul2(a, b):
    x, y = a
    z, w = b
    return ((x * z - y * w) % P, (x * w + y * z) % P)


def pow2(a, n):
    out = O2
    while n:
        if n & 1:
            out = mul2(out, a)
        a = mul2(a, a)
        n >>= 1
    return out


Z6 = (Z2, Z2, Z2)
O6 = (O2, Z2, Z2)
V = (Z2, O2, Z2)


def mul6(a, b):
    a0, a1, a2 = a
    b0, b1, b2 = b
    c0 = add2(mul2(a0, b0), mul2(XI, add2(mul2(a1, b2), mul2(a2, b1))))
    c1 = add2(add2(mul2(a0, b1), mul2(a1, b0)), mul2(XI, mul2(a2, b2)))
    c2 = add2(add2(mul2(a0, b2), mul2(a1, b1)), mul2(a2, b0))
    return (c0, c1, c2)


def pow6(a, n):
    out = O6
    while n:
        if n & 1:
            out = mul6(out, a)
        a = mul6(a, a)
        n >>= 1
    return out


def frobenius_q(a, g):
    """The Fp2-relative Frobenius x |-> x^(P^2)."""
    return (a[0], mul2(g, a[1]), mul2(mul2(g, g), a[2]))


def cubic_norm_formula(a):
    """Norm from Fp6 to Fp2 for a0+a1*v+a2*v^2, v^3=XI."""
    a0, a1, a2 = a
    term0 = pow2(a0, 3)
    term1 = mul2(XI, pow2(a1, 3))
    term2 = mul2(mul2(XI, XI), pow2(a2, 3))
    cross = mul2((3, 0), mul2(XI, mul2(a0, mul2(a1, a2))))
    return sub2(add2(add2(term0, term1), term2), cross)


def cubic_norm_product(a, g):
    f1 = frobenius_q(a, g)
    f2 = frobenius_q(f1, g)
    return mul6(mul6(a, f1), f2)


def run():
    started = time.monotonic()
    assert P.bit_length() == 381 and P % 4 == 3 and P % 3 == 1
    assert mul6(mul6(V, V), V) == (XI, Z2, Z2)
    assert pow2(XI, P * P - 1) == O2
    g = pow2(XI, (P * P - 1) // 3)
    assert g != O2 and pow2(g, 3) == O2
    assert pow6(V, P * P) == frobenius_q(V, g)

    rng = random.Random(3782_20261221)
    samples = [
        (O2, Z2, Z2),
        (Z2, O2, Z2),
        ((2, 3), (5, 7), (11, 13)),
        tuple((rng.randrange(P), rng.randrange(P)) for _ in range(3)),
    ]
    for a in samples:
        f = frobenius_q(a, g)
        assert pow2(mul2(g, a[1]), 3) == pow2(a[1], 3)
        assert frobenius_q(frobenius_q(f, g), g) == a
        norm_product = cubic_norm_product(a, g)
        norm_formula = cubic_norm_formula(a)
        assert norm_product == (norm_formula, Z2, Z2)
        assert cubic_norm_product(f, g) == norm_product
        assert cubic_norm_formula(f) == norm_formula
    assert pow6(samples[-1], P * P) == frobenius_q(samples[-1], g)
    out = {
        "ok": True,
        "task": "T-3782",
        "field": "BLS12-381 Fp6=Fp2[v]/(v^3-(1+u)), u^2=-1",
        "fp_bits": P.bit_length(),
        "samples": len(samples),
        "g_is_nontrivial_cube_root": True,
        "actual_frobenius_checked": True,
        "norm_formula_and_invariance_checked": True,
        "runtime_s": round(time.monotonic() - started, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    run()
