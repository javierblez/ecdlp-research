"""Exact nested fixed-size covariance of centered chord scores."""

from fractions import Fraction
from itertools import combinations


def falling(value, order):
    out = 1
    for offset in range(order):
        out *= value - offset
    return out


def centered_cross_moment(size, early, late, blue_labels):
    if not 0 <= early <= late <= size:
        raise ValueError("Invalid nested sizes")
    labels = ((0, early), (1, early), (blue_labels[0], late),
              (blue_labels[1], late))
    p_early = Fraction(early, size)
    p_late = Fraction(late, size)
    total = Fraction()
    for mask in range(16):
        requirements = {}
        coefficient = Fraction(1)
        for index, (label, deadline) in enumerate(labels):
            if mask & (1 << index):
                requirements[label] = min(requirements.get(label, deadline), deadline)
            else:
                coefficient *= -p_early if index < 2 else -p_late
        e = sum(deadline == early for deadline in requirements.values())
        r = len(requirements) - e
        probability = Fraction(falling(early, e) * falling(late - e, r),
                               falling(size, e + r))
        total += coefficient * probability
    mean_early = -p_early * (1 - p_early) / (size - 1)
    mean_late = -p_late * (1 - p_late) / (size - 1)
    return total - mean_early * mean_late


def edge_kernels(size, early, late):
    return tuple(centered_cross_moment(size, early, late, blue)
                 for blue in ((0, 1), (0, 2), (2, 3)))


def pair_covariance(size, early, late, red_edges, blue_edges):
    kernels = edge_kernels(size, early, late)
    counts = [0, 0, 0]
    for red in red_edges:
        for blue in blue_edges:
            counts[2 - len(set(red) & set(blue))] += 1
    return sum(count * value for count, value in zip(counts, kernels)), counts


def direct_kernel(size, early, late, blue_labels):
    p_early = Fraction(early, size)
    p_late = Fraction(late, size)
    total = Fraction()
    configurations = 0
    for late_tuple in combinations(range(size), late):
        late_set = set(late_tuple)
        blue = ((int(blue_labels[0] in late_set) - p_late)
                * (int(blue_labels[1] in late_set) - p_late))
        for early_tuple in combinations(late_tuple, early):
            early_set = set(early_tuple)
            red = ((int(0 in early_set) - p_early)
                   * (int(1 in early_set) - p_early))
            total += red * blue
            configurations += 1
    mean_early = -p_early * (1 - p_early) / (size - 1)
    mean_late = -p_late * (1 - p_late) / (size - 1)
    return total / configurations - mean_early * mean_late


def direct_checks():
    cases = 0
    for size, early, late in ((5, 1, 3), (6, 2, 4), (7, 2, 5),
                               (8, 3, 6), (9, 3, 6), (10, 4, 7)):
        for blue in ((0, 1), (0, 2), (2, 3)):
            expected = centered_cross_moment(size, early, late, blue)
            assert direct_kernel(size, early, late, blue) == expected
            cases += 1
    return cases


if __name__ == "__main__":
    print({"exact_kernel_checks": direct_checks()})
    for size in (32, 128, 512, 2048):
        early = size // 4
        late = size // 2
        c2, c1, c0 = edge_kernels(size, early, late)
        print({"size": size, "shared": float(c2),
               "one_label_times_N": float(size * c1),
               "disjoint_times_N2": float(size * size * c0)})
