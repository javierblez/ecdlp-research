#!/usr/bin/env python3
"""Check 25 batch MOV transfers on y^2 = x^3 + 7 over F_1019 via a Tate pairing."""

P = 1019
B = 7
ORDER = 1020
R = 17
# E(F_p^2) has order 1020^2 and exponent 1020 for this supersingular curve.
EXPONENT_P2 = ORDER
COFACTOR_P2 = EXPONENT_P2 // R


def fp(a):
    return a % P


# F_p^2 = F_p[i] with i^2 = -1. Elements are pairs (a, b) = a + b i.


def fadd(x, y):
    return (fp(x[0] + y[0]), fp(x[1] + y[1]))


def fsub(x, y):
    return (fp(x[0] - y[0]), fp(x[1] - y[1]))


def fmul(x, y):
    return (fp(x[0] * y[0] - x[1] * y[1]), fp(x[0] * y[1] + x[1] * y[0]))


def finv(x):
    n = fp(x[0] * x[0] + x[1] * x[1])
    if n == 0:
        raise ZeroDivisionError
    inv = pow(n, -1, P)
    return (fp(x[0] * inv), fp(-x[1] * inv))


def fdiv(x, y):
    return fmul(x, finv(y))


def fpow(x, e):
    result = (1, 0)
    base = x
    while e:
        if e & 1:
            result = fmul(result, base)
        base = fmul(base, base)
        e >>= 1
    return result


def feq(x, y):
    return fp(x[0] - y[0]) == 0 and fp(x[1] - y[1]) == 0


def is_square_fp(a):
    a %= P
    return a == 0 or pow(a, (P - 1) // 2, P) == 1


def sqrt_fp(a):
    a %= P
    if a == 0:
        return 0
    # p = 1019 = 3 mod 4.
    return pow(a, (P + 1) // 4, P)


# Points are None or ((x0, x1), (y0, y1)).


def eadd(Pt, Qt):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if feq(x1, x2) and feq(fadd(y1, y2), (0, 0)):
        return None
    if feq(x1, x2) and feq(y1, y2):
        if feq(y1, (0, 0)):
            return None
        lam = fmul(fmul((3, 0), fmul(x1, x1)), finv(fmul((2, 0), y1)))
    else:
        lam = fmul(fsub(y2, y1), finv(fsub(x2, x1)))
    x3 = fsub(fsub(fmul(lam, lam), x1), x2)
    y3 = fsub(fmul(lam, fsub(x1, x3)), y1)
    return (x3, y3)


def emul(k, Pt):
    result = None
    addend = Pt
    while k:
        if k & 1:
            result = eadd(result, addend)
        addend = eadd(addend, addend)
        k >>= 1
    return result


def lift_fp_point(x, y):
    return ((x % P, 0), (y % P, 0))


def on_curve(Pt):
    if Pt is None:
        return True
    x, y = Pt
    return feq(fmul(y, y), fadd(fmul(fmul(x, x), x), (B, 0)))


def peq(Pt, Qt):
    if Pt is None or Qt is None:
        return Pt is None and Qt is None
    return feq(Pt[0], Qt[0]) and feq(Pt[1], Qt[1])


def line_eval(A, B, Q):
    """Evaluate the line through A and B at Q. A vertical line is x - x_A."""
    if A is None or B is None or Q is None:
        return (1, 0)
    x1, y1 = A
    x2, y2 = B
    xq, yq = Q
    if feq(x1, x2) and feq(fadd(y1, y2), (0, 0)):
        return fsub(xq, x1)
    if feq(x1, x2) and feq(y1, y2):
        if feq(y1, (0, 0)):
            return fsub(xq, x1)
        lam = fmul(fmul((3, 0), fmul(x1, x1)), finv(fmul((2, 0), y1)))
    else:
        lam = fmul(fsub(y2, y1), finv(fsub(x2, x1)))
    return fsub(fsub(yq, y1), fmul(lam, fsub(xq, x1)))


def vertical_eval(R, Q):
    if R is None or Q is None:
        return (1, 0)
    return fsub(Q[0], R[0])


def miller(Pt, Q, order):
    """Miller loop for f_{order, Pt}(Q), including vertical denominators."""
    T = Pt
    f = (1, 0)
    bits = bin(order)[3:]
    for bit in bits:
        num = line_eval(T, T, Q)
        T2 = eadd(T, T)
        den = vertical_eval(T2, Q)
        f = fdiv(fmul(fmul(f, f), num), den)
        T = T2
        if bit == "1":
            num = line_eval(T, Pt, Q)
            T3 = eadd(T, Pt)
            den = vertical_eval(T3, Q)
            f = fdiv(fmul(f, num), den)
            T = T3
    return f


def tate(Pt, Q, order):
    f = miller(Pt, Q, order)
    if feq(f, (0, 0)):
        raise ZeroDivisionError("Miller function vanished")
    return fpow(f, (P * P - 1) // order)


def find_fp_generator():
    for x in range(1, P):
        rhs = fp(x * x * x + B)
        if not is_square_fp(rhs):
            continue
        y = sqrt_fp(rhs)
        if fp(y * y) != rhs:
            continue
        Pt = lift_fp_point(x, y)
        G = emul(ORDER // R, Pt)
        if G is not None and emul(R, G) is None:
            return G
    raise SystemExit("no order-17 point over F_p")


def random_fp2_point(seed):
    state = seed
    for _ in range(5000):
        state = (1103515245 * state + 12345) % (P * P)
        x = (state % P, (state // P) % P)
        rhs = fadd(fmul(fmul(x, x), x), (B, 0))
        for t in range(1, 40):
            y = ((state * t + 7) % P, (state * t + 11) % P)
            if feq(fmul(y, y), rhs) and not feq(y, (0, 0)):
                Pt = (x, y)
                if on_curve(Pt):
                    return Pt
        for a in range(P):
            for b in range(P):
                y = (a, b)
                if feq(fmul(y, y), rhs):
                    Pt = (x, y)
                    if on_curve(Pt):
                        return Pt
    raise SystemExit("no F_p^2 point found")


def find_independent_torsion(seed, G):
    multiples = []
    cur = None
    for _ in range(R):
        multiples.append(cur)
        cur = eadd(cur, G)
    for k in range(40):
        Pt = random_fp2_point(seed + 17 * k)
        T = emul(COFACTOR_P2, Pt)
        if T is None or emul(R, T) is not None:
            continue
        if any(peq(T, M) for M in multiples):
            continue
        try:
            pair = tate(G, T, R)
        except ZeroDivisionError:
            continue
        if not feq(pair, (1, 0)) and feq(fpow(pair, R), (1, 0)):
            return T
    raise SystemExit("no independent order-17 point")


def dlog_order_r(base, value):
    cur = (1, 0)
    for n in range(R):
        if feq(cur, value):
            return n
        cur = fmul(cur, base)
    return None


def main():
    G = find_fp_generator()
    S = find_independent_torsion(3, G)
    base = tate(G, S, R)
    if feq(base, (1, 0)):
        raise SystemExit("Tate pairing is degenerate")
    for n in range(1, R):
        left = tate(emul(n, G), S, R)
        right = fpow(base, n)
        if not feq(left, right):
            raise SystemExit("Tate pairing is not linear in the first argument")
    solved = 0
    for batch in range(25):
        scalars = [((batch * 3 + j) % (R - 1)) + 1 for j in range(3)]
        targets = [emul(n, G) for n in scalars]
        recovered = []
        for Q in targets:
            value = tate(Q, S, R)
            n = dlog_order_r(base, value)
            if n is None:
                raise SystemExit("MOV transfer did not land in the pairing subgroup")
            recovered.append(n)
        if recovered != scalars:
            raise SystemExit("batch MOV transfer recovered the wrong scalars")
        solved += 1
    print('{"ok": true, "batches": 25, "targets_per_batch": 3, "order": 17}')


if __name__ == "__main__":
    main()
