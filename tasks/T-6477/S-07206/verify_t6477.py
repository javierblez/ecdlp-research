#!/usr/bin/env python3
"""Check 25 collinear triples and mu_3 scaling of Semaev f_3 over F_1009."""

P = 1009
B = 7


def fp(a):
    return a % P


def inv(a):
    return pow(a % P, -1, P)


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return fp(y * y - (x * x * x + B)) == 0


def add(pt, qt):
    if pt is None:
        return qt
    if qt is None:
        return pt
    x1, y1 = pt
    x2, y2 = qt
    if x1 == x2 and fp(y1 + y2) == 0:
        return None
    if pt == qt:
        if y1 == 0:
            return None
        lam = fp(3 * x1 * x1 * inv(2 * y1))
    else:
        lam = fp((y2 - y1) * inv(x2 - x1))
    x3 = fp(lam * lam - x1 - x2)
    y3 = fp(lam * (x1 - x3) - y1)
    return (x3, y3)


def neg(pt):
    if pt is None:
        return None
    return (pt[0], fp(-pt[1]))


def f3(x1, x2, x3):
    return fp(
        (x1 - x2) * (x1 - x2) * x3 * x3
        - 2 * ((x1 + x2) * (x1 * x2) + 2 * B) * x3
        + (x1 * x2) * (x1 * x2)
        - 4 * B * (x1 + x2)
    )


def points():
    out = []
    for x in range(P):
        rhs = fp(x * x * x + B)
        if rhs == 0:
            out.append((x, 0))
            continue
        # p = 1009 = 1 mod 4, so search a square root directly.
        for y in range(1, P):
            if fp(y * y) == rhs:
                out.append((x, y))
                out.append((x, P - y))
                break
    return out


def cube_root():
    for w in range(2, P):
        if fp(w * w * w) == 1:
            return w
    raise SystemExit("no primitive cube root of unity in F_1009")


def main():
    pts = points()
    if len(pts) < 30:
        raise SystemExit("too few curve points")
    w = cube_root()
    checked = 0
    i = 0
    while checked < 25 and i + 1 < len(pts):
        p = pts[i]
        q = pts[(i * 7 + 3) % len(pts)]
        i += 1
        if p == q or p == neg(q):
            continue
        r = neg(add(p, q))
        if r is None or not on_curve(r):
            continue
        x1, x2, x3 = p[0], q[0], r[0]
        if f3(x1, x2, x3) != 0:
            raise SystemExit("collinear triple does not satisfy f_3 = 0")
        left = f3(fp(w * x1), fp(w * x2), fp(w * x3))
        right = fp(w * f3(x1, x2, x3))
        if left != right:
            raise SystemExit("mu_3 scaling failed on a collinear triple")
        # The scaled abscissae remain a collinear triple only after the matching y-scaling,
        # but the polynomial identity itself is the claimed equivariance.
        checked += 1
    if checked != 25:
        raise SystemExit("found fewer than 25 collinear triples")
    print('{"ok": true, "triples": 25, "field": 1009, "curve_b": 7}')


if __name__ == "__main__":
    main()
