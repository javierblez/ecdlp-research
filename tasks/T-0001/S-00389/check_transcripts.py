"""Exhaustive synthetic checks of a finite-field transcript likelihood identity."""

import json
from collections import Counter
from fractions import Fraction
from itertools import product


def rank(rows, r):
    a = [list(row) for row in rows]
    h = 0
    for j in range(len(a[0]) if a else 0):
        i = next((i for i in range(h, len(a)) if a[i][j] % r), None)
        if i is None:
            continue
        a[h], a[i] = a[i], a[h]
        inverse = pow(a[h][j], -1, r)
        a[h] = [(x * inverse) % r for x in a[h]]
        for i in range(h + 1, len(a)):
            scale = a[i][j]
            a[i] = [(x - scale * y) % r for x, y in zip(a[i], a[h])]
        h += 1
    return h


def simulate(r, row_at, n, z):
    values = ()
    while True:
        row = row_at(values)
        if row is None:
            return values
        a, b, c = row
        y = (a * n + sum(u * v for u, v in zip(b, z)) + c) % r
        values += (y,)


def leaves(r, row_at, values=(), rows=()):
    row = row_at(values)
    if row is None:
        yield values, rows
        return
    for y in range(r):
        yield from leaves(r, row_at, values + (y,), rows + (row,))


def check_policy(r, d, row_at, counters):
    # Enumerate hidden states and terminal histories without matrix arithmetic.
    counts = Counter()
    for n in range(r):
        for z in product(range(r), repeat=d):
            counts[n, simulate(r, row_at, n, z)] += 1
    counters["uniform_states"] += r ** (1 + d)
    for prior in ([1] * r, list(range(r))):
        good_weight = bad_weight = 0
        exact_list = [0] * (r + 2)
        total = r**d * sum(prior)
        for values, rows in leaves(r, row_at):
            B = [list(b) for _, b, _ in rows]
            rho = rank(B, r)
            good = rank([b + [row[0]] for b, row in zip(B, rows)], r) == rho
            mass = []
            for n in range(r):
                residual = [(y - a * n - c) % r for y, (a, _, c) in zip(values, rows)]
                augmented = [b + [x] for b, x in zip(B, residual)]
                expected_count = r ** (d - rho) if rank(augmented, r) == rho else 0
                assert counts[n, values] == expected_count
                mass.append(counts[n, values] * prior[n])
                counters["likelihood_equalities"] += 1
            path_mass = sum(mass)
            if not path_mass:
                counters["zero_mass_leaves"] += 1
            elif good:
                good_weight += path_mass
                assert all(x * sum(prior) == path_mass * w for x, w in zip(mass, prior))
            else:
                bad_weight += path_mass
                assert sum(x > 0 for x in mass) == 1
            ordered = sorted(mass, reverse=True)
            for length in range(r + 2):
                exact_list[length] += sum(ordered[:length])
        assert good_weight + bad_weight == total
        for length, mass in enumerate(exact_list):
            cap = Fraction(sum(sorted(prior, reverse=True)[:length]), sum(prior))
            bound = good_weight * cap + (bad_weight if length else 0)
            assert mass == bound
            counters["list_equalities"] += 1
    counters["policies"] += 1


def adaptive(r, d, coin):
    first = tuple(int(i == 0) for i in range(d))
    second = tuple(int(i == 1) for i in range(d))

    def row_at(y):
        if not y:
            return coin, first, 1
        if (y[0] + coin) % r == 0:
            return None
        if len(y) == 1:
            return (1 + y[0]) % r, first, coin
        if len(y) == 2 and y[1] % 2:
            return y[1], second, y[0]
        return None

    return row_at


def main():
    counters = Counter()
    for r, d in ((2, 0), (2, 1), (2, 2), (3, 0), (3, 1)):
        coeffs = list(product(range(r), repeat=1 + d))
        for x, y in product(coeffs, repeat=2):
            rows = ((x[0], x[1:], 0), (y[0], y[1:], 0))
            check_policy(r, d, lambda h: rows[len(h)] if len(h) < 2 else None, counters)
    for r in (2, 3, 5, 7):
        for d in (0, 1, 2):
            for coin in (0, 1):
                check_policy(r, d, adaptive(r, d, coin), counters)
            check_policy(r, d, lambda h: None, counters)

    # Separate hand-counted stopping example with one reusable offset.
    r = 5
    def stop_or_repeat(y):
        if not y:
            return 0, (1,), 0
        if len(y) == 1 and y[0]:
            return 1, (1,), 0
        return None
    check_policy(r, 1, stop_or_repeat, counters)
    paths = Counter(simulate(r, stop_or_repeat, n, (z,)) for n, z in product(range(r), repeat=2))
    assert paths[(0,)] == 5 and len(paths) == 21
    # A missing terminal response and an extra response past a stop have zero mass.
    assert paths[(1,)] == 0 and paths[(0, 0)] == 0
    print(json.dumps({"ok": True, **dict(sorted(counters.items()))}, separators=(",", ":")))


if __name__ == "__main__":
    main()
