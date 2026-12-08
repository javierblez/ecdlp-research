"""Count coordinate scalings between pointed short Weierstrass models over one prime field."""

import json
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from math import gcd, isqrt

# SEC 2, version 2.0, section 2.4.1 (secp256k1). This standard is the
# primality reference for the named modulus; all other test primes are trial-divided.
SECP_P = 2**256 - 2**32 - 977
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


@dataclass(frozen=True)
class Model:
    p: int
    a: int
    b: int
    mark: tuple[int, int] | None = None  # None denotes the point at infinity.


@lru_cache(maxsize=32)
def admissible_prime(p):
    if p == SECP_P:
        return True
    return p > 3 and p % 2 != 0 and all(p % i for i in range(3, isqrt(p) + 1, 2))


def validate(model):
    if not isinstance(model, Model):
        raise ValueError("expected a short Weierstrass model")
    p, a, b = model.p, model.a, model.b
    if type(p) is not int or not admissible_prime(p):
        raise ValueError("expected a prime modulus greater than three")
    if type(a) is not int or type(b) is not int:
        raise ValueError("coefficients must be integer residues")
    a, b = a % p, b % p
    if (4 * a**3 + 27 * b**2) % p == 0:
        raise ValueError("singular model")
    if model.mark is None:
        return Model(p, a, b)
    if not isinstance(model.mark, tuple) or len(model.mark) != 2 or any(
        type(c) is not int for c in model.mark
    ):
        raise ValueError("expected infinity or an affine coordinate pair")
    x, y = (v % p for v in model.mark)
    if (y*y - x**3 - a*x - b) % p:
        raise ValueError("mark is off the curve")
    return Model(p, a, b, (x, y))


def common_field(left, right):
    left, right = validate(left), validate(right)
    if left.p != right.p:
        raise ValueError("the two models must use the same prime field")
    return left, right


def matches(left, right, u):
    """Check a supplied scale, including the infinity tag and the finite mark."""
    left, right = common_field(left, right)
    p = left.p
    if type(u) is not int:
        raise ValueError("scale must be an integer residue")
    u %= p
    if u == 0 or (left.a * pow(u, 4, p)) % p != right.a or (left.b * pow(u, 6, p)) % p != right.b:
        return False
    if left.mark is None or right.mark is None:
        return left.mark == right.mark
    x, y = left.mark
    return (x * pow(u, 2, p) % p, y * pow(u, 3, p) % p) == right.mark


def extended_gcd(a, b):
    """Return d, x, y with a*x+b*y=d=gcd(a,b), for nonnegative integers."""
    if b == 0:
        return a, 1, 0
    d, x, y = extended_gcd(b, a % b)
    return d, y, x - (a // b)*y


def matching_count(left, right):
    """Return the number of scales. Only modular powers and small integer gcds are used."""
    left, right = common_field(left, right)
    p = left.p
    if (left.mark is None) != (right.mark is None):
        return 0
    entries = [(4, left.a, right.a), (6, left.b, right.b)]
    if left.mark is not None:
        entries.extend(zip((2, 3), left.mark, right.mark))

    ratios = []
    d, w = 0, 1
    for exponent, x, y in entries:
        if (x == 0) != (y == 0):
            return 0
        if x == 0:
            continue
        t = y * pow(x, -1, p) % p
        ratios.append((exponent, t))
        d, q, s = extended_gcd(d, exponent)
        w = pow(w, q, p) * pow(t, s, p) % p

    # A nonsingular model has at least one nonzero coefficient, so d>0.
    assert d > 0
    if any(pow(w, exponent // d, p) != t for exponent, t in ratios):
        return 0
    kernel_order = gcd(d, p-1)
    return kernel_order if pow(w, (p-1) // kernel_order, p) == 1 else 0


def all_marked_models(p):
    models = []
    for a in range(p):
        for b in range(p):
            if (4*a**3 + 27*b*b) % p:
                models.append(Model(p, a, b))
                for x in range(p):
                    for y in range(p):
                        if (y*y - x**3 - a*x - b) % p == 0:
                            models.append(Model(p, a, b, (x, y)))
    return models


def direct_transport(model, u):
    """Independent forward enumeration using products instead of solving constraints."""
    p = model.p
    u2 = u*u % p
    u3 = u2*u % p
    mark = None if model.mark is None else (model.mark[0]*u2 % p, model.mark[1]*u3 % p)
    return Model(p, model.a*u2*u2 % p, model.b*u3*u3 % p, mark)


def check_small(p):
    universe = all_marked_models(p)
    if p <= 7:
        sources = universe
    else:
        # Keep one representative of every pattern of coefficient and coordinate
        # vanishing, then test against every marked model and every unit.
        by_pattern = {}
        for m in universe:
            shape = None if m.mark is None else tuple(v == 0 for v in m.mark)
            by_pattern.setdefault((m.a == 0, m.b == 0, shape), m)
        sources = list(by_pattern.values())
    positive = 0
    for left in sources:
        images = Counter(direct_transport(left, u) for u in range(1, p))
        for right in universe:
            count = matching_count(left, right)
            assert count == images[right]
            positive += count > 0
        for u in range(1, p):
            assert matches(left, direct_transport(left, u), u)
        assert not matches(left, left, 0)
    return len(sources) * len(universe), positive


def main():
    total = positive_total = 0
    for p in (5, 7, 11, 13):
        cases, positive = check_small(p)
        total += cases
        positive_total += positive

    # Ordinary exceptional-coordinate cases and incompatible finite marks.
    examples = [(Model(7, 0, 1), 6), (Model(7, 0, 1, (0, 1)), 3),
                (Model(7, 0, 6, (1, 0)), 2), (Model(13, 1, 0, (0, 0)), 4),
                (Model(7, 1, 6, (1, 1)), 1)]
    for model, expected in examples:
        assert matching_count(model, model) == expected
    assert matching_count(Model(7, 0, 1), Model(7, 0, 1, (0, 1))) == 0
    assert matching_count(Model(7, 0, 1, (0, 1)), Model(7, 0, 1, (3, 0))) == 0
    assert matching_count(Model(7, 1, 6, (1, 1)), Model(7, 1, 6, (2, 3))) == 0
    for bad in (Model(9, 1, 1), Model(3, 1, 1), Model(7, 0, 0),
                Model(7, 1, 6, (0, 0)), Model(7, 1, 6, (1,)), Model(7, 0.5, 1)):
        try:
            matching_count(bad, bad)
        except ValueError:
            pass
        else:
            raise AssertionError(f"invalid model accepted: {bad}")
    try:
        matching_count(Model(7, 1, 0), Model(13, 1, 0))
    except ValueError:
        pass
    else:
        raise AssertionError("different ground fields accepted")

    named = Model(SECP_P, 0, 7, SECP_G)
    reencoded = direct_transport(named, 2)
    assert reencoded.a == 0 and reencoded.b == 448
    assert matches(named, reencoded, 2) and not matches(named, reencoded, -2)
    assert matching_count(named, reencoded) == 1
    print(json.dumps({"ok": True, "model_pairs": total, "compatible_pairs": positive_total,
                      "reference_scale": 2, "reference_count": 1,
                      "reference_b": reencoded.b, "reference_mark": list(reencoded.mark)}))


if __name__ == "__main__":
    main()
