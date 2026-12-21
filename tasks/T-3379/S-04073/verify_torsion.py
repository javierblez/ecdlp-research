"""Independent stdlib check of order-three kernel invariance on E/F_1009."""

import json


P = 1009
B = 4
O = None
K = (0, 2)


def on_curve(point):
    if point is O:
        return True
    x, y = point
    return (y * y - x * x * x - B) % P == 0


def add(left, right):
    if left is O:
        return right
    if right is O:
        return left
    x1, y1 = left
    x2, y2 = right
    if x1 == x2 and (y1 + y2) % P == 0:
        return O
    if left == right:
        slope = (3 * x1 * x1 * pow(2 * y1, P - 2, P)) % P
    else:
        slope = ((y2 - y1) * pow((x2 - x1) % P, P - 2, P)) % P
    x3 = (slope * slope - x1 - x2) % P
    y3 = (slope * (x1 - x3) - y1) % P
    result = (x3, y3)
    assert on_curve(result)
    return result


def multiply(n, point):
    result = O
    while n:
        if n & 1:
            result = add(result, point)
        point = add(point, point)
        n >>= 1
    return result


def main():
    assert on_curve(K)
    assert K is not O
    assert add(K, K) == (0, P - 2)
    assert multiply(3, K) is O

    iterative = O
    for m in range(25):
        assert iterative == multiply(m, K)
        assert multiply(3, iterative) is O
        iterative = add(iterative, K)

    print(json.dumps({
        "ok": True,
        "field": P,
        "curve_b": B,
        "kernel_generator": list(K),
        "exact_order": 3,
        "multiples_checked": 25,
        "all_3_torsion": True,
    }, separators=(",", ":")))


if __name__ == "__main__":
    main()
