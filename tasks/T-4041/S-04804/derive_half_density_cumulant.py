"""Symbolic polynomial arithmetic for the half-density chord cumulant."""

from fractions import Fraction


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return tuple(a)


def add(a, b):
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])


def neg(a):
    return tuple(-x for x in a)


def mul(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return trim(result)


def product(*factors):
    out = (1,)
    for factor in factors:
        out = mul(out, factor)
    return out


class Rat:
    def __init__(self, numerator, denominator=(1,)):
        self.numerator = trim(numerator)
        self.denominator = trim(denominator)

    def __add__(self, other):
        if not isinstance(other, Rat):
            other = Rat((other,))
        return Rat(add(mul(self.numerator, other.denominator),
                       mul(other.numerator, self.denominator)),
                   mul(self.denominator, other.denominator))

    __radd__ = __add__

    def __neg__(self):
        return Rat(neg(self.numerator), self.denominator)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        if not isinstance(other, Rat):
            other = Rat((other,))
        return Rat(mul(self.numerator, other.numerator),
                   mul(self.denominator, other.denominator))

    __rmul__ = __mul__

    def __pow__(self, exponent):
        return Rat(product(*([self.numerator] * exponent)),
                   product(*([self.denominator] * exponent)))


def line(shift):
    return (-shift, 1)


def cumulant(a):
    moments = [Rat((1,))]
    for j in (1, 2, 3):
        numerator = product(*(line(a + i) for i in range(j)),
                            *(line(i) for i in range(j, 2 * j)))
        denominator = product((2 ** j,),
                              *((-i, 2) for i in range(1, 2 * j, 2)))
        moments.append(Rat(numerator, denominator))
    first, second, third = moments[1:]
    result = third + 3 * second + first - 3 * (second + first) * first + 2 * first ** 3
    numerator, denominator = result.numerator, result.denominator
    degree_gap = len(numerator) - len(denominator)
    leading = Fraction(numerator[-1], denominator[-1])
    return degree_gap, leading, numerator, denominator


if __name__ == "__main__":
    for fixed_half in (0, 1):
        gap, leading, numerator, denominator = cumulant(fixed_half)
        print({"fixed_labels": 2 * fixed_half, "degree_gap": gap,
               "leading_in_half_size": str(leading),
               "numerator_degree": len(numerator) - 1,
               "denominator_degree": len(denominator) - 1})
