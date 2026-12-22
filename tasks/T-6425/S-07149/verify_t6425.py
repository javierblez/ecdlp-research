#!/usr/bin/env python3
"""Count y^2 = x^3 + 7 over F_7 and F_7^3 and check t3 = t^3 - 3*p*t."""

P = 7
B = 7


def is_square_fp(a):
    a %= P
    return any((y * y) % P == a for y in range(P))


def count_fp():
    count = 1  # point at infinity
    for x in range(P):
        rhs = (x * x * x + B) % P
        ys = sum(1 for y in range(P) if (y * y) % P == rhs)
        count += ys
    return count


def find_irreducible_cubic():
    # Represent a + b u + c u^2. Search monic u^3 + a u^2 + b u + c with no root.
    for a in range(P):
        for b in range(P):
            for c in range(P):
                if all((x * x * x + a * x * x + b * x + c) % P != 0 for x in range(P)):
                    return (c, b, a)  # u^3 = -c - b u - a u^2
    raise SystemExit("no irreducible cubic found")


# u^3 = r0 + r1 u + r2 u^2
CUBIC = None


def fmul(x, y):
    a0, a1, a2 = x
    b0, b1, b2 = y
    # schoolbook, then reduce u^3 and u^4
    c0 = a0 * b0
    c1 = a0 * b1 + a1 * b0
    c2 = a0 * b2 + a1 * b1 + a2 * b0
    c3 = a1 * b2 + a2 * b1
    c4 = a2 * b2
    r0, r1, r2 = CUBIC
    # u^3 = r0 + r1 u + r2 u^2
    # u^4 = r0 u + r1 u^2 + r2 u^3 = r0 u + r1 u^2 + r2 (r0 + r1 u + r2 u^2)
    c0 = (c0 + c3 * r0 + c4 * (r2 * r0)) % P
    c1 = (c1 + c3 * r1 + c4 * (r0 + r2 * r1)) % P
    c2 = (c2 + c3 * r2 + c4 * (r1 + r2 * r2)) % P
    return (c0, c1, c2)


def fadd(x, y):
    return tuple((a + b) % P for a, b in zip(x, y))


def elements():
    for a in range(P):
        for b in range(P):
            for c in range(P):
                yield (a, b, c)


def count_extension():
    squares = {}
    for y in elements():
        sq = fmul(y, y)
        squares[sq] = squares.get(sq, 0) + 1
    count = 1
    bconst = (B % P, 0, 0)
    for x in elements():
        x2 = fmul(x, x)
        x3 = fmul(x2, x)
        rhs = fadd(x3, bconst)
        count += squares.get(rhs, 0)
    return count


def main():
    global CUBIC
    CUBIC = find_irreducible_cubic()
    n1 = count_fp()
    n3 = count_extension()
    t = P + 1 - n1
    t3 = P ** 3 + 1 - n3
    predicted = t ** 3 - 3 * P * t
    if t3 != predicted:
        raise SystemExit("trace recurrence failed")
    print(
        '{"ok": true, "p": 7, "count_fp": %d, "count_fp3": %d, "t": %d, "t3": %d}'
        % (n1, n3, t, t3)
    )


if __name__ == "__main__":
    main()
