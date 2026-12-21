"""Pure-stdlib Pohlig-Hellman digit lifting and CRT on E(F_10007)."""

import json
from math import gcd, isqrt, prod


FIELD = 10007
CURVE_B = 4
GROUP_ORDER = 10008
FACTORS = ((2, 3), (3, 2), (139, 1))
O = None
TEST_KEYS = (
    0, 1, 2, 7, 8, 9, 10, 138, 139, 140,
    1000, 1234, 2048, 3141, 3333, 5000, 6789, 7777, 9000, 10007,
)


def on_curve(point):
    if point is O:
        return True
    x, y = point
    return (y * y - x * x * x - CURVE_B) % FIELD == 0


def negate(point):
    if point is O:
        return O
    return (point[0], (-point[1]) % FIELD)


def add(left, right):
    if left is O:
        return right
    if right is O:
        return left
    x1, y1 = left
    x2, y2 = right
    if x1 == x2 and (y1 + y2) % FIELD == 0:
        return O
    if left == right:
        numerator = 3 * x1 * x1
        denominator = 2 * y1
    else:
        numerator = y2 - y1
        denominator = x2 - x1
    slope = (numerator * pow(denominator % FIELD, -1, FIELD)) % FIELD
    x3 = (slope * slope - x1 - x2) % FIELD
    y3 = (slope * (x1 - x3) - y1) % FIELD
    result = (x3, y3)
    assert on_curve(result)
    return result


def multiply(n, point):
    assert n >= 0
    result = O
    while n:
        if n & 1:
            result = add(result, point)
        point = add(point, point)
        n >>= 1
    return result


def count_curve_points():
    assert all(FIELD % d for d in range(2, isqrt(FIELD) + 1))
    count = 1  # Point at infinity.
    for x in range(FIELD):
        rhs = (x * x * x + CURVE_B) % FIELD
        if rhs == 0:
            count += 1
        else:
            legendre = pow(rhs, (FIELD - 1) // 2, FIELD)
            assert legendre in (1, FIELD - 1)
            if legendre == 1:
                count += 2
    return count


def find_generator():
    assert FIELD % 4 == 3
    for x in range(FIELD):
        rhs = (x * x * x + CURVE_B) % FIELD
        y = pow(rhs, (FIELD + 1) // 4, FIELD)
        if y * y % FIELD != rhs:
            continue
        candidate = (x, y)
        if multiply(GROUP_ORDER, candidate) is not O:
            continue
        if all(multiply(GROUP_ORDER // q, candidate) is not O for q, _ in FACTORS):
            return candidate
    raise AssertionError("No full-order generator found")


def prime_power_log(base, target, q, exponent):
    modulus = q ** exponent
    assert multiply(modulus, base) is O
    assert multiply(modulus // q, base) is not O
    digit_base = multiply(q ** (exponent - 1), base)
    digit_table = {}
    point = O
    for digit in range(q):
        digit_table[point] = digit
        point = add(point, digit_base)
    assert len(digit_table) == q and point is O

    residue = 0
    for position in range(exponent):
        residual = add(target, negate(multiply(residue, base)))
        reduced = multiply(q ** (exponent - 1 - position), residual)
        digit = digit_table.get(reduced)
        assert digit is not None
        residue += digit * q ** position

    assert 0 <= residue < modulus
    assert multiply(residue, base) == target
    return residue


def crt(residues, moduli):
    assert prod(moduli) == GROUP_ORDER
    assert all(gcd(m, n) == 1 for i, m in enumerate(moduli) for n in moduli[i + 1:])
    result = 0
    for residue, modulus in zip(residues, moduli):
        cofactor = GROUP_ORDER // modulus
        inverse = pow(cofactor, -1, modulus)
        assert cofactor * inverse % modulus == 1
        result += residue * cofactor * inverse
    result %= GROUP_ORDER
    assert all(result % modulus == residue for residue, modulus in zip(residues, moduli))
    return result


def verify():
    assert prod(q ** exponent for q, exponent in FACTORS) == GROUP_ORDER
    assert count_curve_points() == GROUP_ORDER
    generator = find_generator()
    assert on_curve(generator)
    assert multiply(GROUP_ORDER, generator) is O
    assert len(TEST_KEYS) == len(set(TEST_KEYS)) == 20
    assert all(0 <= key < GROUP_ORDER for key in TEST_KEYS)

    moduli = [q ** exponent for q, exponent in FACTORS]
    recovered = 0
    digit_lifts = 0
    for key in TEST_KEYS:
        target = multiply(key, generator)
        assert on_curve(target)
        residues = []
        for (q, exponent), modulus in zip(FACTORS, moduli):
            cofactor = GROUP_ORDER // modulus
            base = multiply(cofactor, generator)
            projected = multiply(cofactor, target)
            residue = prime_power_log(base, projected, q, exponent)
            assert residue == key % modulus
            residues.append(residue)
            digit_lifts += exponent

        found = crt(residues, moduli)
        assert found == key and multiply(found, generator) == target
        recovered += 1

    return {
        "ok": True,
        "field": FIELD,
        "curve_b": CURVE_B,
        "group_order": GROUP_ORDER,
        "factorization": [[q, exponent] for q, exponent in FACTORS],
        "generator": list(generator),
        "keys_checked": len(TEST_KEYS),
        "keys_recovered": recovered,
        "digit_lifts": digit_lifts,
        "max_digit_table": max(q for q, _ in FACTORS),
    }


if __name__ == "__main__":
    print(json.dumps(verify(), separators=(",", ":")))
