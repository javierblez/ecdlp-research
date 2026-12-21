#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2808 (cubic Gauss/Jacobi sums & j=0 point counts)."""
import cmath
import json
import math
import time


def is_prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, math.isqrt(n) + 1))


def prim_root(p):
    phi = p - 1
    fs = set()
    tmp = phi
    f = 2
    while f * f <= tmp:
        while tmp % f == 0:
            fs.add(f)
            tmp //= f
        f += 1
    if tmp > 1:
        fs.add(tmp)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in fs):
            return g
    raise RuntimeError


def cubic_jacobi_int(p):
    """Exact cubic Jacobi sum J(chi, chi) = a + b*omega in Z[omega] (omega^2 + omega + 1 = 0)."""
    g = prim_root(p)
    dlog = [0] * p
    cur = 1
    for e in range(p - 1):
        dlog[cur] = e
        cur = (cur * g) % p
    c = [0, 0, 0]
    for a in range(1, p):
        if a == 1:
            continue
        k = (dlog[a] + dlog[1 - a + p]) % 3
        c[k] += 1
    # c[0] + c[1]*omega + c[2]*omega^2 = (c[0] - c[2]) + (c[1] - c[2])*omega
    return (c[0] - c[2], c[1] - c[2]), dlog


def main():
    t0 = time.monotonic()
    primes = [p for p in range(7, 200) if is_prime(p) and p % 3 == 1]
    omega = cmath.exp(2j * math.pi / 3.0)
    curves_checked = 0
    for p in primes:
        (A, B), dlog = cubic_jacobi_int(p)
        # Exact norm |J(chi, chi)|^2 = A^2 - A*B + B^2 = p!
        assert A * A - A * B + B * B == p
        J = A + B * omega
        assert abs(J * J.conjugate() - p) < 1e-7
        # Verify 4p = u^2 + 3v^2 with u = 2A - B, v = B
        u = 2 * A - B
        v = B
        assert 4 * p == u * u + 3 * v * v
        # Verify Gauss sum norm |g(chi)|^2 = p and J(chi, chi) = g(chi)^2 / g(chi^2)
        g1 = sum((omega ** (dlog[x] % 3)) * cmath.exp(2j * math.pi * x / p) for x in range(1, p))
        g2 = sum((omega ** ((2 * dlog[x]) % 3)) * cmath.exp(2j * math.pi * x / p) for x in range(1, p))
        assert abs(g1 * g1.conjugate() - p) < 1e-6
        assert abs(g1 * g1 / g2 - J) < 1e-6
        # Verify exact #E_b(F_p) = p + 1 + 2*Re(rho(b) * chi(4b) * J(chi, chi)) for 6 sextic twist classes!
        g_prim = prim_root(p)
        for t_cls in range(6):
            b = pow(g_prim, t_cls, p)
            # Exhaustive brute-force affine point count + infinity
            cnt = 1
            for x in range(p):
                rhs = (x * x * x + b) % p
                if rhs == 0:
                    cnt += 1
                elif pow(rhs, (p - 1) // 2, p) == 1:
                    cnt += 2
            rho_b = 1 if pow(b, (p - 1) // 2, p) == 1 else -1
            chi_4b = omega ** (dlog[(4 * b) % p] % 3)
            pred = p + 1 + round(2.0 * (rho_b * chi_4b * J).real)
            assert cnt == pred, f"p={p} b={b}: cnt={cnt} != pred={pred}"
            curves_checked += 1

    out = {
        "task": "T-2808",
        "ok": True,
        "primes_p1_mod3_7_to_199": len(primes),
        "sextic_twists_verified": curves_checked,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000
    print(js)


if __name__ == "__main__":
    main()
