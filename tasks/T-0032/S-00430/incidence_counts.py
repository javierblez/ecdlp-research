"""Exact capacities of finite toy incidence systems. No scalar inputs or outputs."""

import json
from functools import lru_cache
from itertools import product


def points_on_cubic(p, b):
    return [(x, y) for x, y in product(range(p), repeat=2)
            if (y*y - x*x*x - b) % p == 0]


def masks_for_lines(points, p):
    masks = set()
    for slope, intercept in product(range(p), repeat=2):
        masks.add(sum(1 << i for i, (x, y) in enumerate(points)
                      if (y-slope*x-intercept) % p == 0))
    for abscissa in range(p):
        masks.add(sum(1 << i for i, (x, _) in enumerate(points)
                      if x == abscissa))
    return sorted(masks)


def exact_capacity(points, masks, max_depth):
    full = (1 << len(points)) - 1

    @lru_cache(None)
    def best(subset, depth):
        size = subset.bit_count()
        if size <= 1 or depth == 0:
            return min(size, 1)
        capacity = 1
        for line in masks:
            inside = line & subset
            outside = subset ^ inside
            if inside and outside:
                capacity = max(capacity, best(inside, depth-1) + best(outside, depth-1))
                if capacity == size:
                    break
        return capacity

    return [best(full, h) for h in range(max_depth+1)]


def predicted(size, h):
    return min(size, 1 if h == 0 else 2 if h == 1 else 3*h-2)


def main():
    checks = []
    for p, b in [(7, 3), (7, 5), (13, 6), (19, 8)]:
        points = points_on_cubic(p, b)
        if len(points) > 18:
            continue
        fibers = {y: [x for x, v in points if v == y] for _, y in points}
        if not fibers or any(len(xs) != 3 for xs in fibers.values()):
            continue
        masks = masks_for_lines(points, p)
        assert max(row.bit_count() for row in masks) == 3
        m = len(fibers)
        table = exact_capacity(points, masks, m+1)
        assert table == [predicted(len(points), h) for h in range(m+2)]
        checks.append({"p": p, "b": b, "affine_points": len(points), "capacity": table})
    assert len(checks) >= 2
    r = int("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16)
    p = 2**256 - 2**32 - 977
    assert p % 3 == 1 and (r-1) % 6 == 0
    threshold = ((r-1)//2 + 4)//3
    assert 2*predicted(r-1, threshold-1) < r-1 <= 2*predicted(r-1, threshold)
    print(json.dumps({"ok": True, "toy_cases": checks,
                      "half_success_depth": str(threshold)}, separators=(",", ":")))


if __name__ == "__main__":
    main()
