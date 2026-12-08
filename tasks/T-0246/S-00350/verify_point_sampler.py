"""Exact affine and projective sampling checks over six small prime fields.

Run with Python 3.10 or later. Coordinates are least nonnegative residues.
An affine point is a pair of integers. None denotes the point at infinity.
"""

import json
import random
from collections import Counter
from fractions import Fraction


PRIMES = (5, 7, 11, 13, 17, 19)
REJECT = object()


def ordered_roots(p: int, a: int, b: int, x: int) -> list[int]:
    """Rational y coordinates, in increasing order of their least residues."""
    rhs = (x**3 + a*x + b) % p
    return [y for y in range(p) if y*y % p == rhs]


def projective_slot(p: int, a: int, b: int, slot: int):
    """Decode one of 2p+1 equal proposal slots. REJECT and infinity are distinct."""
    if not 0 <= slot <= 2*p:
        raise ValueError("proposal slot outside its range")
    if slot == 2*p:
        return None
    x, rank = divmod(slot, 2)
    roots = ordered_roots(p, a, b, x)
    return (x, roots[rank]) if rank < len(roots) else REJECT


def sample_projective(p: int, a: int, b: int, rng):
    """Sample a uniform projective point of a smooth short model over F_p."""
    while True:
        point = projective_slot(p, a, b, rng.randrange(2*p + 1))
        if point is not REJECT:
            return point


def naive_affine_slots(p: int, a: int, b: int) -> Counter:
    """Refine the naive sampler's x proposal by an independent fair bit.

    Both bit values select the unique root of a singleton fiber. They select
    different roots of a two-point fiber. Both are rejected at an empty fiber.
    """
    counts = Counter()
    for x in range(p):
        roots = ordered_roots(p, a, b, x)
        if roots:
            for bit in (0, 1):
                counts[x, roots[bit % len(roots)]] += 1
    return counts


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def verify_curve(p: int, a: int, b: int, rng) -> dict:
    # Independent reference enumeration: test the curve equation for every pair.
    affine = {(x,y) for y in range(p) for x in range(p)
              if (y*y - x**3 - a*x - b) % p == 0}
    n = len(affine)
    torsion = {point for point in affine if point[1] == 0}
    t = len(torsion)
    check(n > 0 and t in (0, 1, 3), "affine size or simple cubic roots")
    nonempty = len({x for x, _ in affine})
    check(2*nonempty == n+t, "fiber decomposition")

    counts = naive_affine_slots(p, a, b)
    accepted = sum(counts.values())
    check(set(counts) == affine and accepted == 2*nonempty, "naive slot coverage")
    naive_mass = {point: Fraction(count, accepted) for point, count in counts.items()}
    uniform = Fraction(1, n)
    for point in affine:
        # The indicator identifies the rational affine points of order two.
        indicator = int(point in torsion)
        check(naive_mass[point] == Fraction(1 + indicator, n+t), "pointwise naive law")
    measured_tv = sum(abs(naive_mass[point] - uniform) for point in affine) / 2
    expected_tv = Fraction(t*(n-t), n*(n+t))
    check(measured_tv == expected_tv, "total variation formula")
    observable_naive = sum((naive_mass[point] for point in torsion), Fraction())
    observable_uniform = t*uniform
    check(observable_naive == Fraction(2*t, n+t), "2-torsion indicator expectation")
    check(observable_naive - observable_uniform == measured_tv, "observable witnesses TV")

    projective = affine | {None}
    projective_counts = Counter()
    for slot in range(2*p + 1):
        point = projective_slot(p, a, b, slot)
        if point is not REJECT:
            projective_counts[point] += 1
    check(projective_counts == Counter({point: 1 for point in projective}),
          "projective slot preimages")
    accepted_projective = sum(projective_counts.values())
    acceptance = Fraction(accepted_projective, 2*p + 1)
    check(acceptance == Fraction(n+1, 2*p+1), "projective acceptance probability")
    for multiplicity in projective_counts.values():
        check(Fraction(multiplicity, accepted_projective) == Fraction(1, n+1),
              "conditional projective mass")
    # This exercises the actual rejection sampler; the law above is exact.
    check(all(sample_projective(p, a, b, rng) in projective for _ in range(4)),
          "generated point outside curve")
    return {"p": p, "a": a, "b": b, "n": n, "t": t, "tv": str(measured_tv),
            "naive_torsion_mass": str(observable_naive),
            "uniform_torsion_mass": str(observable_uniform), "acceptance": str(acceptance)}


def main():
    rng = random.Random(246)
    histogram = Counter()
    examples = {}
    singleton_only = 0
    for p in PRIMES:
        for a in range(p):
            for b in range(p):
                if (4*a**3 + 27*b*b) % p == 0:
                    continue
                try:
                    record = verify_curve(p, a, b, rng)
                except AssertionError as error:
                    raise AssertionError(f"curve (p,a,b)=({p},{a},{b}): {error}") from error
                t = record["t"]
                histogram[t] += 1
                if t == record["n"]:
                    singleton_only += 1
                    kind = "all_singleton_fibers"
                elif t == 0:
                    kind = "no_singleton_fibers"
                else:
                    kind = f"mixed_t{t}"
                    check(Fraction(record["tv"]) > 0, "expected positive bias")
                examples.setdefault(kind, record)

    models = sum(histogram.values())
    check(models == 942 and singleton_only == 3, "smooth-model or boundary count")
    check(set(examples) == {"all_singleton_fibers", "no_singleton_fibers",
                            "mixed_t1", "mixed_t3"}, "missing witness")
    print(json.dumps({"ok": True, "models": models, "all_singleton_models": singleton_only,
                      "torsion_histogram": dict(sorted(histogram.items())), "examples": examples},
                     sort_keys=True))


if __name__ == "__main__":
    main()
