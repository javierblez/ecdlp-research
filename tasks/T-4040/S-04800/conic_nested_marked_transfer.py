"""Exact two-deadline chord and fixed-label tables from involution-pair graphs."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb

from conic_general_center_moments import involution_fixed_points, pair_graphs, prime_characteristic
from conic_marked_transfer import endpoint, fixed_counts


ZERO = (0, 0, 0, 0, 0, 0)


def vertex(state):
    return (int(state == 2), int(state >= 1), 0, 0, 0, 0)


def edge(color, start, end):
    return (0, 0, int(color == 0 and start == 2 and end == 2),
            int(color == 1 and start >= 1 and end >= 1), 0, 0)


def add(left, right, caps):
    return (left[0] + right[0], left[1] + right[1],
            min(caps[0], left[2] + right[2]), min(caps[1], left[3] + right[3]),
            left[4] + right[4], left[5] + right[5])


def multiply(left, right, early_limit, late_limit, caps):
    result = Counter()
    for a, first_count in left.items():
        for b, second_count in right.items():
            if a[0] + b[0] <= early_limit and a[1] + b[1] <= late_limit:
                result[add(a, b, caps)] += first_count * second_count
    return result


def power(polynomial, copies, early_limit, late_limit, caps):
    result = {ZERO: 1}
    while copies:
        if copies % 2:
            result = multiply(result, polynomial, early_limit, late_limit, caps)
        copies //= 2
        if copies:
            polynomial = multiply(polynomial, polynomial, early_limit, late_limit, caps)
    return result


def endpoint_marks(state, fixed_colors):
    return (0, 0, 0, 0,
            int(state == 2) * fixed_colors[0], int(state >= 1) * fixed_colors[1])


@lru_cache(maxsize=256)
def component(kind, size, first_color, early_limit, late_limit, caps):
    result = Counter()
    if kind == "isolated":
        for state in range(3):
            result[add(vertex(state), endpoint_marks(state, (1, 1)), caps)] += 1
        return result
    if kind == "shared":
        for start, end in product(range(3), repeat=2):
            value = add(vertex(start), vertex(end), caps)
            value = add(value, edge(0, start, end), caps)
            value = add(value, edge(1, start, end), caps)
            if value[0] <= early_limit and value[1] <= late_limit:
                result[value] += 1
        return result

    for start in range(3):
        initial = vertex(start)
        if kind == "path":
            initial = add(initial, endpoint_marks(start, endpoint(first_color)), caps)
        current = {(start, initial): 1}
        for position in range(1, size):
            color = (first_color + position - 1) % 2
            updated = Counter()
            for (previous, value), count in current.items():
                for state in range(3):
                    next_value = add(value, vertex(state), caps)
                    next_value = add(next_value, edge(color, previous, state), caps)
                    if next_value[0] <= early_limit and next_value[1] <= late_limit:
                        updated[state, next_value] += count
            current = updated
        for (last, value), count in current.items():
            if kind == "path":
                closing = endpoint((first_color + size - 2) % 2)
                value = add(value, endpoint_marks(last, closing), caps)
            else:
                assert kind == "cycle"
                value = add(value, edge((first_color + size - 1) % 2, last, start), caps)
            result[value] += count
    return result


def distinct_pair_rows(q, early_size, late_size, caps=None):
    if not 0 <= early_size <= late_size <= q + 1:
        raise ValueError("sample sizes must satisfy 0 <= early <= late <= q+1")
    caps = (early_size // 2, late_size // 2) if caps is None else caps
    rows = Counter()
    for signature, multiplicity in pair_graphs(q, prime_characteristic(q)).items():
        fixed_red, fixed_blue = fixed_counts(signature)
        polynomial = {ZERO: 1}
        for kind, size, color, copies in signature:
            factor = component(kind, size, color, early_size, late_size, caps)
            polynomial = multiply(polynomial, power(factor, copies, early_size, late_size, caps),
                                  early_size, late_size, caps)
        for (early, late, red, blue, red_mark, blue_mark), count in polynomial.items():
            if early == early_size and late == late_size:
                rows[(fixed_red, red, red_mark), (fixed_blue, blue, blue_mark)] += multiplicity * count
    involutions = sum(involution_fixed_points(q, prime_characteristic(q)).values())
    total_samples = comb(q + 1, late_size) * comb(late_size, early_size)
    assert sum(rows.values()) == involutions * (involutions - 1) * total_samples
    return rows


def diagonal_rows(q, early_size, late_size, caps=None):
    if not 0 <= early_size <= late_size <= q + 1:
        raise ValueError("sample sizes must satisfy 0 <= early <= late <= q+1")
    caps = (early_size // 2, late_size // 2) if caps is None else caps
    chord = Counter()
    for start, end in product(range(3), repeat=2):
        value = add(vertex(start), vertex(end), caps)
        value = add(value, edge(0, start, end), caps)
        value = add(value, edge(1, start, end), caps)
        chord[value] += 1
    fixed_label = component("isolated", 1, 0, early_size, late_size, caps)
    rows = Counter()
    for fixed, multiplicity in involution_fixed_points(q, prime_characteristic(q)).items():
        chords = (q + 1 - fixed) // 2
        polynomial = multiply(power(chord, chords, early_size, late_size, caps),
                              power(fixed_label, fixed, early_size, late_size, caps),
                              early_size, late_size, caps)
        for (early, late, red, blue, red_mark, blue_mark), count in polynomial.items():
            if early == early_size and late == late_size:
                rows[(fixed, red, red_mark), (fixed, blue, blue_mark)] += multiplicity * count
    involutions = sum(involution_fixed_points(q, prime_characteristic(q)).values())
    total_samples = comb(q + 1, late_size) * comb(late_size, early_size)
    assert sum(rows.values()) == involutions * total_samples
    return rows
