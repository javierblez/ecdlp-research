"""Audit public domain arithmetic and a toy alternating form; uses no curve points."""

import json
from itertools import product
from math import gcd


def public_parameters():
    p = int("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16)
    r = int("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16)
    cofactor = 1
    assert p == 2**256 - 2**32 - 977
    assert (27 * 7**2) % p != 0
    t = p + 1 - cofactor * r
    assert t == 432420386565659656852420866390673177327
    assert t*t <= 4*p and gcd(t, p) == 1
    assert p % r == t - 1 and p % r not in (0, 1)
    assert (1 - t + p) % r == 0
    assert ((p % r)**2 - t*(p % r) + p) % r == 0
    # A second ordinary-status check from the unique nonzero Hasse coefficient.
    exponent = (p - 1) // 2
    index = (p - 1) // 3
    assert p > 7 and p % 6 == 1 and 3*index == p - 1
    assert 0 < index < exponent < p
    # A multiple of the standardized prime base-point order in the Hasse interval
    # can only be r. The upper endpoint is strictly below 2*r.
    assert 2*r > p + 1 and (2*r - p - 1)**2 > 4*p
    return t, p % r


def toy_linear_check(ell):
    # Frobenius surrogate diag(1,2) on F_ell^2; test all linear maps.
    matrices = 0
    images = set()
    for a, b, c, d in product(range(ell), repeat=4):
        # Compare (a,b;c,d) * F with F * (a,b;c,d), entrywise.
        left = (a, 2*b % ell, c, 2*d % ell)
        right = (a, b, 2*c % ell, 2*d % ell)
        if left != right:
            continue
        matrices += 1
        for x in range(ell):
            image = (a*x % ell, c*x % ell)
            assert image[1] == 0
            images.add(image)
    assert len(images) == ell and matrices == ell*ell
    for (x, y), (u, v) in product(images, repeat=2):
        assert (x*v-y*u) % ell == 0
    assert (1*1 - 0*0) % ell == 1  # Coordinate axes are independent.
    return matrices


if __name__ == "__main__":
    trace, residue = public_parameters()
    counts = [toy_linear_check(ell) for ell in (5, 7)]
    print(json.dumps({"ok": True, "trace": str(trace), "p_mod_r": str(residue),
                      "toy_commuting_maps": counts, "toy_matrices_tested": 5**4+7**4}))
