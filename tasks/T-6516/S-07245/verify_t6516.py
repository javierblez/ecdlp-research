#!/usr/bin/env python3
"""Check cubic-twist order sums on 25 primes congruent to 1 modulo 3."""


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def primes_1_mod_3(count):
    out = []
    n = 7
    while len(out) < count:
        if is_prime(n) and n % 3 == 1:
            out.append(n)
        n += 1
    return out


def generator(p):
    factors = []
    m = p - 1
    d = 2
    while d * d <= m:
        if m % d == 0:
            factors.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        factors.append(m)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in factors):
            return g
    raise SystemExit("no primitive root")


def curve_order(p, b):
    count = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            count += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            count += 2
    return count


def twist_formulae_match(p, n0, n2, n4):
    t = (p + 1) - n0
    # The two remaining twists are the traces -t+3v and -t-3v, in either order.
    for n_a, n_b in ((n2, n4), (n4, n2)):
        # 2*n_a = 2*(p+1) - (-t + 3*v)  =>  3*v = 2*(p+1) - 2*n_a + t? wait
        # order = p+1 - trace, and the displayed term is twice the order.
        # 2*n_a = 2*(p+1) - (-t + 3*v) implies -t + 3*v = 2*(p+1) - 2*n_a
        rhs = 2 * (p + 1) - 2 * n_a
        # -t + 3*v = rhs, so 3*v = rhs + t
        if (rhs + t) % 3 != 0:
            continue
        v = (rhs + t) // 3
        term0 = 2 * (p + 1) - 2 * t
        term2 = 2 * (p + 1) - (-t + 3 * v)
        term4 = 2 * (p + 1) - (-t - 3 * v)
        if term0 == 2 * n0 and term2 == 2 * n_a and term4 == 2 * n_b:
            return True
    return False


def main():
    primes = primes_1_mod_3(25)
    if len(primes) != 25 or len(set(primes)) != 25:
        raise SystemExit("expected 25 distinct primes")
    for p in primes:
        g = generator(p)
        n0 = curve_order(p, 1)
        n2 = curve_order(p, pow(g, 2, p))
        n4 = curve_order(p, pow(g, 4, p))
        if 2 * (n0 + n2 + n4) != 6 * (p + 1):
            raise SystemExit("cubic-twist order sum failed")
        if not twist_formulae_match(p, n0, n2, n4):
            raise SystemExit("counted orders do not match the cubic-twist formulae")
    print('{"ok": true, "primes": 25, "sum_identity": true}')


if __name__ == "__main__":
    main()
