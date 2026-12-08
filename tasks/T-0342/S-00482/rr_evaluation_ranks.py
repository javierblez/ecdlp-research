"""Exhaustive toy-field checks of the elliptic-curve evaluation-rank formula."""

import json


def affine_points(prime, a, b):
    return [
        (x, y)
        for x in range(prime)
        for y in range(prime)
        if (y * y - (x * x * x + a * x + b)) % prime == 0
    ]


def add_points(left, right, prime, a):
    if left is None:
        return right
    if right is None:
        return left
    x1, y1 = left
    x2, y2 = right
    if x1 == x2 and (y1 + y2) % prime == 0:
        return None
    if x1 == x2:
        numerator = 3 * x1 * x1 + a
        denominator = 2 * y1
    else:
        numerator = y2 - y1
        denominator = x2 - x1
    slope = (numerator * pow(denominator % prime, -1, prime)) % prime
    x3 = (slope * slope - x1 - x2) % prime
    y3 = (slope * (x1 - x3) - y1) % prime
    return x3, y3


def rank_mod_prime(rows, prime):
    if not rows:
        return 0
    matrix = [list(row) for row in rows]
    row_count = len(matrix)
    column_count = len(matrix[0])
    rank = 0
    for column in range(column_count):
        pivot = next((i for i in range(rank, row_count) if matrix[i][column]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        pivot_row = matrix[rank]
        inverse = pow(pivot_row[column], -1, prime)
        for i in range(rank + 1, row_count):
            row = matrix[i]
            factor = row[column] * inverse % prime
            if factor:
                for j in range(column, column_count):
                    row[j] = (row[j] - factor * pivot_row[j]) % prime
        rank += 1
        if rank == row_count:
            break
    return rank


def basis_values(point, max_degree, prime):
    x, y = point
    values = [1]
    for order in range(2, max_degree + 1):
        if order % 2 == 0:
            values.append(pow(x, order // 2, prime))
        else:
            values.append(y * pow(x, (order - 3) // 2, prime) % prime)
    return values


def predicted_rank(degree, size, group_sum):
    if degree == 0:
        return int(size > 0)
    if degree == size and group_sum == 0:
        return size - 1
    return min(degree, size)


def check_equal(actual, expected, context):
    if actual != expected:
        raise AssertionError(f"{context}: expected {expected}, observed {actual}")


def verify_curve(prime, a, b, counts):
    points = [None, *affine_points(prime, a, b)]
    point_indices = {point: index for index, point in enumerate(points)}
    group_table = [
        [point_indices[add_points(left, right, prime, a)] for right in points]
        for left in points
    ]
    negatives = [0] + [point_indices[(x, -y % prime)] for x, y in points[1:]]
    affine_count = len(points) - 1
    evaluation_rows = [None] + [
        basis_values(point, affine_count + 2, prime) for point in points[1:]
    ]

    subsets = [[]]
    subset_sums = [0]
    for mask in range(1, 1 << affine_count):
        lowest_bit = mask & -mask
        index = lowest_bit.bit_length()
        remainder = mask ^ lowest_bit
        subsets.append([index, *subsets[remainder]])
        subset_sums.append(group_table[index][subset_sums[remainder]])

    critical_ranks = []
    for mask, selected in enumerate(subsets):
        size = len(selected)
        for degree in range(size + 3):
            rows = [evaluation_rows[index][: max(1, degree)] for index in selected]
            rank = rank_mod_prime(rows, prime)
            expected = predicted_rank(degree, size, subset_sums[mask])
            check_equal(rank, expected, (prime, a, b, mask, degree))
            counts["evaluation_rank_checks"] += 1
            if degree == size:
                critical_ranks.append(rank)
        counts["subsets_checked"] += 1
        if not size:
            continue
        parity = "odd" if size % 2 else "even"
        counts[f"{parity}_critical_checks"] += 1
        if critical_ranks[mask] == size - 1:
            counts[f"{parity}_critical_deficiencies"] += 1
        counts["singleton_checks"] += int(size == 1)

        is_negation_stable = all(mask & (1 << (negatives[index] - 1)) for index in selected)
        if is_negation_stable:
            fixed_count = sum(negatives[index] == index for index in selected)
            counts["negation_stable_checks"] += 1
            counts[f"negation_stable_{fixed_count}_torsion_checks"] += 1
            check_equal(
                critical_ranks[mask] == size - 1,
                fixed_count in (0, 3),
                ("negation stable", prime, a, b, mask),
            )

    multiples = [[0] * len(points)]
    for _ in range(affine_count):
        multiples.append([
            group_table[previous][point] for point, previous in enumerate(multiples[-1])
        ])
    for mask, selected in enumerate(subsets):
        size = len(selected)
        if not size:
            continue
        for shift in range(len(points)):
            translated = [group_table[index][shift] for index in selected]
            if 0 in translated:
                counts["translations_excluded_for_pole"] += 1
                continue
            translated_mask = sum(1 << (index - 1) for index in translated)
            translated_sum = group_table[subset_sums[mask]][multiples[size][shift]]
            translated_rank = critical_ranks[translated_mask]
            check_equal(
                translated_rank,
                size - int(translated_sum == 0),
                ("translated", prime, a, b, mask, shift),
            )
            counts["admissible_translation_checks"] += 1
            counts["translation_rank_changes"] += int(translated_rank != critical_ranks[mask])
    counts["curves_checked"] += 1


def main():
    field_sizes = [5, 7]
    counts = dict.fromkeys([
        "curves_checked", "subsets_checked", "evaluation_rank_checks", "singleton_checks",
        "odd_critical_checks", "even_critical_checks",
        "odd_critical_deficiencies", "even_critical_deficiencies", "negation_stable_checks",
        "negation_stable_0_torsion_checks", "negation_stable_1_torsion_checks",
        "negation_stable_2_torsion_checks", "negation_stable_3_torsion_checks",
        "admissible_translation_checks", "translations_excluded_for_pole", "translation_rank_changes",
    ], 0)
    for prime in field_sizes:
        for a in range(prime):
            for b in range(prime):
                if (4 * a**3 + 27 * b**2) % prime:
                    verify_curve(prime, a, b, counts)
    print(json.dumps({"ok": True, "field_sizes": field_sizes, **counts}, sort_keys=True))


if __name__ == "__main__":
    main()
