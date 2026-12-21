"""Count marked witness pairs with identical supports by component selection."""

import json
from collections import Counter
from math import comb

from conic_general_center_moments import pair_graphs, prime_characteristic


def fixed_labels(kind, size, first_color):
    if kind == "isolated":
        return 1, 1
    if kind != "path":
        return 0, 0
    if size % 2:
        return 1, 1
    return (0, 2) if first_color == 0 else (2, 0)


def component_coefficient(signature, size, marked):
    counts = {(0, 0, 0): 1}
    for kind, width, color, copies in signature:
        f, g = fixed_labels(kind, width, color)
        next_counts = Counter()
        for (used, red, blue), count in counts.items():
            limit = min(copies, (size-used)//width)
            for take in range(limit+1):
                new_red = red + take*f
                new_blue = blue + take*g
                if new_red > marked or new_blue > marked:
                    break
                next_counts[used+take*width, new_red, new_blue] += count*comb(copies, take)
        counts = next_counts
    return counts.get((size, marked, marked), 0)


def equal_support_pairs(q, r, marked):
    return sum(weight*component_coefficient(signature, 2*r+marked, marked)
               for signature, weight in pair_graphs(q, prime_characteristic(q)).items())


def odd_width_two(q, marked):
    group = q*(q*q-1)
    if marked == 1:
        return group*((q % 3 == 1) + 2*((q*q-1) % 5 == 0) + (q % 5 == 0))
    return group//4*(q % 4 == 1) + group//2*(q % 3 != 0) + group*(q % 5 == 0)


def binary_width_three(q):
    return q*(q*q-1)*(2*(q % 5 == 1) + 3*((q*q-1) % 7 == 0))


def verify_formulas():
    odd_fields = 0
    for q in range(3, 1025, 2):
        try:
            prime_characteristic(q)
        except ValueError:
            continue
        for marked in (1, 2):
            assert equal_support_pairs(q, 2, marked) == odd_width_two(q, marked), (q, marked)
        odd_fields += 1
    degrees = range(2, 19)
    for degree in degrees:
        q = 2**degree
        assert equal_support_pairs(q, 3, 1) == binary_width_three(q), q
    return {"ok": True, "odd_prime_powers": odd_fields, "binary_extension_degrees": len(degrees)}


if __name__ == "__main__":
    print(json.dumps(verify_formulas(), sort_keys=True))
