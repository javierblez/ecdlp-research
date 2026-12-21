"""Direct finite-field census of normalized triple-incidence types."""

from collections import Counter
from itertools import product


def label(value, r):
    value %= r
    return min(value, r - value)


def type_at(r, u, v):
    assert u not in (0, 1, r - 1)
    assert v not in (0, 1, r - 1, u, (-u) % r)
    bases = (1, u, v)
    given = {label(x, r) for x in bases}
    fourth = set()
    for s, t in product((-1, 1), repeat=2):
        value = (1 + s * u + t * v) % r
        if value and label(value, r) not in given:
            fourth.add(label(value, r))
    relations = 0
    for i, repeated in enumerate(bases):
        others = [bases[j] for j in range(3) if j != i]
        for s, t in product((-1, 1), repeat=2):
            relations += (2 * repeated + s * others[0] + t * others[1]) % r == 0
    return (24 * relations, 48 * len(fourth))


def census(r):
    counts = Counter()
    for u in range(1, r):
        if u in (1, r - 1):
            continue
        for v in range(1, r):
            if v in (1, r - 1, u, (-u) % r):
                continue
            counts[type_at(r, u, v)] += 1
    expected = {
        (48, 96): 24,
        (24, 96): 24,
        (24, 144): 12 * (r - 11),
        (0, 144): 4 * (r - 11),
        (0, 192): (r - 11) * (r - 13),
    }
    assert counts == Counter({key: value for key, value in expected.items() if value}), (r, counts, expected)
    return sum(counts.values())
