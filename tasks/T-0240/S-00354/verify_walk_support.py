"""Exact finite checks for the support of a fixed-start signed walk on an abelian group."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def ball_count(k, t):
    return sum(2**j * comb(k, j) * comb(t, j) for j in range(min(k, t) + 1))


def integer_ball(k, t):
    return [v for v in product(range(-t, t + 1), repeat=k) if sum(map(abs, v)) <= t]


def walk_step(counts, n, increments, round_index, weighted):
    result = Counter()
    moves = [0] + [move for a in increments for move in (a, -a)]
    for x, count in counts.items():
        for j, move in enumerate(moves):
            # In weighted mode probabilities depend on position and time but
            # every row has the same denominator, the sum of 1,...,len(moves).
            weight = 1 + (j + x + round_index) % len(moves) if weighted else 1
            result[(x + move) % n] += count * weight
    return result


def variation(counts, n):
    total = sum(counts.values())
    return Fraction(sum(abs(n * counts[x] - total) for x in range(n)), 2 * n * total)


def main():
    balls = {(k, t): integer_ball(k, t) for k in range(5) for t in range(7)}
    for (k, t), vectors in balls.items():
        assert len(vectors) == ball_count(k, t)
        modulus = 2*t + 1
        endpoints = {tuple(c % modulus for c in v) for v in vectors}
        assert len(endpoints) == len(vectors)
    # Trivial groups, empty lists, duplicates, zero steps, inverses, and a
    # walk confined to a proper subgroup all occur here.
    cases = [(1, ()), (13, ()), (7, (1,)), (11, (0,)), (101, (0, 1, 1)),
             (18, (4, 6)), (23, (1, -1, 3)), (31, (0, 2, 2, -2))]
    tests = 0
    sharp = 0
    for n, increments in cases:
        for start in sorted({0, n // 2}):
            for weighted in (False, True):
                counts = Counter({start: 1})
                for t in range(7):
                    k = len(increments)
                    images = {(start + sum(c * a for c, a in zip(v, increments))) % n
                              for v in balls[k, t]}
                    assert set(counts) == images
                    tv = variation(counts, n)
                    support_bound = Fraction(n - len(images), n)
                    ball_bound = max(Fraction(0), Fraction(n - ball_count(k, t), n))
                    assert tv >= support_bound >= ball_bound
                    tests += 1
                    sharp += tv == ball_bound and tv > 0
                    counts = walk_step(counts, n, increments, t, weighted)

    uniform_step = walk_step(Counter({0: 1}), 7, (1,), 0, False)
    assert variation(uniform_step, 7) == Fraction(4, 7)
    print(f"{len(balls)} integer balls, {tests} walk laws, "
          f"{sharp} positive equalities, one-step example TV = 4/7")


if __name__ == "__main__":
    main()
