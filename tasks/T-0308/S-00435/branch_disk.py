"""Exhaust affine lifts in small residue rings and compare the local laws."""

import json
from collections import Counter, defaultdict
from itertools import product


def capped_valuation(z, p, k):
    v = 0
    while v < k and z % p == 0:
        z //= p
        v += 1
    return v


def census(p, a, b, k):
    q = p**k
    assert (4*a**3 + 27*b*b) % p
    roots_by_square = defaultdict(list)
    for y in range(q):
        roots_by_square[y*y % q].append(y)
    disks = defaultdict(list)
    for x in range(q):
        for y in roots_by_square[(x**3+a*x+b) % q]:
            disks[(x % p, y % p)].append((x, y))
    base = {(x, y) for x, y in product(range(p), repeat=2)
            if (y*y-x**3-a*x-b) % p == 0}
    assert disks.keys() == base
    branches = regular = 0
    example = None
    for (x0, y0), lifts in disks.items():
        assert len(lifts) == p**(k-1)
        actual_x = Counter(x for x, _ in lifts)
        if y0:
            regular += 1
            assert actual_x == {x: 1 for x in range(x0, q, p)}
            continue
        branches += 1
        assert {y for _, y in lifts} == set(range(0, q, p))
        (center,) = [x for x in range(x0, q, p) if (x**3+a*x+b) % q == 0]
        actual = Counter(capped_valuation((x-center) % q, p, k) for x, _ in lifts)
        expected = {2*s: (p-1)*p**(k-s-1) for s in range(1, (k+1)//2)}
        expected[k] = p**(k//2)
        assert actual == expected
        for x in range(x0, q, p):
            delta = (x-center) % q
            j = capped_valuation(delta, p, k)
            if j == k:
                frequency = p**(k//2)
            elif j % 2:
                frequency = 0
            else:
                leading = (3*x0*x0+a) * (delta // p**j)
                frequency = 2*p**(j//2) if pow(leading, (p-1)//2, p) == 1 else 0
            assert actual_x[x] == frequency
        if p == 5 and a == 4 and b == 5 and x0 == 0:
            example = {"k": k, "center": center, "counts": dict(sorted(actual.items())),
                       "nonzero_y_at_cap": sum(y != 0 and x == center for x, y in lifts)}
    return branches, regular, example


def main():
    branch_tests = regular_tests = cases = 0
    examples = []
    for p, a, b, max_k in [(5, 4, 5, 5), (5, 1, 1, 5),
                           (7, -1, 0, 4), (7, 0, 3, 4)]:
        for k in range(1, max_k+1):
            branches, regular, sample = census(p, a, b, k)
            branch_tests += branches
            regular_tests += regular
            cases += 1
            if sample:
                examples.append(sample)
    print(json.dumps({"ok": True, "model_precisions": cases, "branch_disks": branch_tests,
                      "regular_disks": regular_tests, "shifted_root_examples": examples}))


if __name__ == "__main__":
    main()
