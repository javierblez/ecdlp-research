"""Verify the curve-and-twist addition map over F5 and its quadratic extension.

Run with Python 3.10 or later. Each coefficient pair denotes y² = x³ + ax + b.
The identity is None. All group orders, kernels and images are enumerated.
"""

import json
from collections import Counter
from dataclasses import dataclass
from itertools import product


P = 5
D = 2


@dataclass(frozen=True)
class F:
    """Element s + t*u in F5[u]/(u² - 2)."""

    s: int
    t: int = 0

    def __post_init__(self):
        object.__setattr__(self, "s", self.s % P)
        object.__setattr__(self, "t", self.t % P)

    def __add__(self, other):
        return F(self.s + other.s, self.t + other.t)

    def __neg__(self):
        return F(-self.s, -self.t)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return F(self.s * other.s + D * self.t * other.t,
                 self.s * other.t + self.t * other.s)

    def conjugate(self):
        return F(self.s, -self.t)

    def inverse(self):
        norm = (self.s * self.s - D * self.t * self.t) % P
        if norm == 0:
            raise ZeroDivisionError("inverse of zero in the quadratic field")
        return self.conjugate() * F(pow(norm, -1, P))

    def __truediv__(self, other):
        return self * other.inverse()


ZERO = F(0)
ONE = F(1)
U = F(0, 1)
BASE = tuple(F(s) for s in range(P))
EXTENSION = tuple(F(s, t) for s, t in product(range(P), repeat=2))
Point = tuple[F, F] | None


def points(a: F, b: F, field: tuple[F, ...]) -> set[Point]:
    result = {None}
    for x in field:
        rhs = x * x * x + a * x + b
        for y in field:
            if y * y == rhs:
                result.add((x, y))
    return result


def negate(point: Point) -> Point:
    if point is None:
        return None
    x, y = point
    return x, -y


def frobenius(point: Point) -> Point:
    if point is None:
        return None
    x, y = point
    return x.conjugate(), y.conjugate()


def add(left: Point, right: Point, a: F) -> Point:
    if left is None:
        return right
    if right is None:
        return left
    x1, y1 = left
    x2, y2 = right
    if x1 == x2 and y1 + y2 == ZERO:
        return None  # Vertical secant, including a vertical tangent.
    if left == right:
        slope = (F(3) * x1 * x1 + a) / (F(2) * y1)
    else:
        slope = (y2 - y1) / (x2 - x1)
    x3 = slope * slope - x1 - x2
    return x3, slope * (x1 - x3) - y1


def twist_embedding(point: Point) -> Point:
    if point is None:
        return None
    x, y = point
    return x / F(D), y / (F(D) * U)


def check(condition: bool, message: str):
    if not condition:
        raise AssertionError(message)


def verify_model(a: F, b: F) -> dict:
    group = points(a, b, EXTENSION)
    rational = points(a, b, BASE)
    twist_a = F(D * D) * a
    twist = points(twist_a, F(D ** 3) * b, BASE)
    plus = {q for q in group if frobenius(q) == q}
    minus = {q for q in group if frobenius(q) == negate(q)}
    check(rational == plus, "fixed eigengroup differs from base-field points")
    check({twist_embedding(q) for q in twist} == minus and len(twist) == len(minus),
          "twist embedding does not biject onto the negative eigengroup")
    for q, s in product(twist, repeat=2):
        check(twist_embedding(add(q, s, twist_a)) ==
              add(twist_embedding(q), twist_embedding(s), a),
              "twist embedding did not preserve addition")

    trace = P + 1 - len(rational)
    check(len(twist) == P + 1 + trace, "twist trace formula")
    check(len(group) == P * P + 1 - (trace * trace - 2 * P), "extension trace formula")
    check(len(group) == len(plus) * len(minus), "domain and codomain orders differ")

    fibers = Counter()
    kernel = set()
    for q, s in product(plus, minus):
        value = add(q, s, a)
        fibers[value] += 1
        if value is None:
            kernel.add((q, s))
    image = set(fibers)
    two_torsion = {q for q in rational if add(q, q, a) is None}
    check(image <= group, "sum outside extension group")
    check(kernel == {(q, negate(q)) for q in two_torsion}, "incorrect kernel")
    check(plus & minus == two_torsion, "intersection differs from rational 2-torsion")
    check(all(count == len(kernel) for count in fibers.values()), "unequal fiber sizes")

    for q in group:
        sigma_q = frobenius(q)
        fixed_part = add(q, sigma_q, a)
        anti_part = add(q, negate(sigma_q), a)
        doubled = add(q, q, a)
        check(fixed_part in plus and anti_part in minus, "incorrect eigengroup of a part")
        check(doubled in image and add(fixed_part, anti_part, a) == doubled,
              "double does not equal the sum of its rational and anti-invariant parts")

    cosets = {frozenset(add(q, h, a) for h in image) for q in group}
    index = len(cosets)
    check(all(len(coset) == len(image) for coset in cosets), "incorrect coset size")
    check(index * len(image) == len(group), "incorrect number of cosets")
    check(index == len(kernel) == len(two_torsion), "index, kernel and 2-torsion differ")
    # Every quotient element doubles to zero. A nontrivial quotient has exponent exactly two.
    return {"a": a.s, "b": b.s, "base_order": len(rational), "twist_order": len(twist),
            "extension_order": len(group), "image_order": len(image),
            "kernel_order": len(kernel), "index": index,
            "quotient_exponent": 1 if index == 1 else 2}


def main():
    check(all(x * x != F(D) for x in BASE), "D must be a nonsquare")
    for x in EXTENSION:
        check(x * x * x * x * x == x.conjugate(), "conjugation is not fifth powering")
        if x != ZERO:
            check(x * x.inverse() == ONE, "incorrect field inverse")

    models = {}
    for a, b in product(range(P), repeat=2):
        if (4 * a ** 3 + 27 * b ** 2) % P == 0:
            continue
        try:
            models[a, b] = verify_model(F(a), F(b))
        except AssertionError as error:
            raise AssertionError(f"model (a,b)=({a},{b}): {error}") from error
    histogram = Counter(model["index"] for model in models.values())
    check(len(models) == 20 and histogram == {1: 8, 2: 10, 4: 2},
          "unexpected index histogram")
    examples = [models[key] for key in [(1, 1), (0, 1), (1, 0)]]
    check([item["index"] for item in examples] == [1, 2, 4], "incorrect witness examples")
    print(json.dumps({"ok": True, "p": P, "nonsquare": D, "models": len(models),
                      "index_histogram": dict(sorted(histogram.items())), "examples": examples},
                     sort_keys=True))


if __name__ == "__main__":
    main()
