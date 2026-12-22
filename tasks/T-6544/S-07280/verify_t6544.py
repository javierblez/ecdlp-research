#!/usr/bin/env python3
"""Check the scaling isomorphism from y^2 = x^3 + 729*7 to y^2 = x^3 + 7 over F_1009."""

P = 1009
B = 7
B_TWIST = (729 * B) % P


def inv(a):
    return pow(a % P, -1, P)


def points(b):
    out = []
    for x in range(P):
        rhs = (x * x * x + b) % P
        if rhs == 0:
            out.append((x, 0))
            continue
        for y in range(1, P):
            if (y * y) % P == rhs:
                out.append((x, y))
                out.append((x, P - y))
                break
    return out


def on_curve(pt, b):
    x, y = pt
    return (y * y - (x * x * x + b)) % P == 0


def main():
    if 729 % P != pow(3, 6, P):
        raise SystemExit("729 is not 3^6")
    inv9 = inv(9)
    inv27 = inv(27)
    src = points(B_TWIST)
    if len(src) < 25:
        raise SystemExit("too few points on the codomain curve")
    checked = 0
    for X, Y in src:
        if not on_curve((X, Y), B_TWIST):
            raise SystemExit("source point is off the codomain curve")
        x = (X * inv9) % P
        y = (Y * inv27) % P
        if not on_curve((x, y), B):
            raise SystemExit("scaled point is off y^2 = x^3 + 7")
        # Scaling back recovers the source point.
        if (x * 9) % P != X or (y * 27) % P != Y:
            raise SystemExit("scaling is not inverted by multiplication")
        checked += 1
        if checked == 25:
            break
    if checked != 25:
        raise SystemExit("checked fewer than 25 points")
    print('{"ok": true, "points": 25, "field": 1009, "scale": "X/9,Y/27"}')


if __name__ == "__main__":
    main()
