"""Check nested deadline probabilities and covariance on small projective conics."""

import json
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial, lcm

from conic_moment_direct_oracle import PlaneChordOracle


def falling(n, k):
    return comb(n, k) * factorial(k) if 0 <= k <= n else 0


def masks_for_nested_sets(nodes, sizes):
    if not sizes:
        yield ()
        return
    for selected in combinations(nodes, sizes[-1]):
        mask = sum(1 << x for x in selected)
        for earlier in masks_for_nested_sets(selected, sizes[:-1]):
            yield (*earlier, mask)


def deadlines_probability(n_total, sizes, label_masks):
    choices = 1
    used = 0
    for size, labels in zip(sizes, label_masks):
        new = (labels & ~used).bit_count()
        choices *= falling(size - used.bit_count(), new)
        used |= labels
    return Fraction(choices, falling(n_total, used.bit_count()))


def permutation(chords, size):
    labels = list(range(size))
    for edge in chords:
        i = (edge & -edge).bit_length() - 1
        j = edge.bit_length() - 1
        labels[i], labels[j] = j, i
    return labels


def product_type(first, second, n_total):
    red = permutation(first, n_total)
    blue = permutation(second, n_total)
    compose = tuple(red[b] for b in blue)
    todo = set(range(n_total))
    lengths = []
    while todo:
        seed = min(todo)
        here = seed
        length = 0
        while here in todo:
            todo.remove(here)
            here = compose[here]
            length += 1
        assert here == seed
        lengths.append(length)
    return lcm(*lengths), lengths.count(1)


def configurations(oracle):
    nonzero = [chords for chords in oracle.center_chords if len(chords) >= 3]
    chosen = {}
    for a, b in combinations(nonzero, 2):
        order, fixed = product_type(a, b, oracle.q + 1)
        kind = (order == 2, fixed)
        if kind not in chosen:
            chosen[kind] = a, b, next(c for c in nonzero if c != a and c != b)
    return chosen


def alternatives(chords, count):
    return tuple(sum(edges) for edges in combinations(chords, count))


def histogram_for(centers, observations):
    @cache
    def completed(color, subset):
        return sum(subset & chord == chord for chord in centers[color])

    return Counter(tuple(completed(i, subset) for i, subset in enumerate(sample))
                   for sample in observations)


def witness_moments(n_total, sizes, centers, histogram):
    draws = sum(histogram.values())
    values = {}
    for widths in product(*(range(size//2 + 1) for size in sizes)):
        from_choices = sum((deadlines_probability(n_total, sizes, masks)
                            for masks in product(*(alternatives(ch, w) for ch, w in zip(centers, widths)))),
                           Fraction())
        from_histogram = 0
        for occupancies, hits in histogram.items():
            weight = 1
            for value, width in zip(occupancies, widths):
                weight *= comb(value, width)
            from_histogram += hits * weight
        assert from_choices == Fraction(from_histogram, draws), (n_total, widths)
        values[widths] = from_choices
    return values


def recover_occupancy(histogram, moments, sizes):
    draws = sum(histogram.values())
    event_cases = 0
    for thresholds in product(*(range(1, size//2 + 1) for size in sizes)):
        for exact in (False, True):
            recovered = Fraction()
            for widths, value in moments.items():
                if any(w < t for w, t in zip(widths, thresholds)):
                    continue
                weight = 1
                for t, w in zip(thresholds, widths):
                    weight *= (-1)**(w-t) * (comb(w, t) if exact else comb(w-1, t-1))
                recovered += weight * value
            if exact:
                target = histogram[thresholds]
            else:
                target = sum(count for key, count in histogram.items()
                             if all(k >= t for k, t in zip(key, thresholds)))
            assert recovered == Fraction(target, draws), (thresholds, exact)
            event_cases += 1
    return event_cases


def check_time_covariances(oracle, sizes):
    lower, upper = sizes
    thresholds = (2, 3, 4)

    @cache
    def totals(mask):
        occupancies = (sum(mask & chord == chord for chord in center)
                       for center in oracle.center_chords)
        hist = Counter(occupancies)
        return tuple(sum(count*comb(k, t) for k, count in hist.items()) for t in thresholds)

    left = Counter()
    right = Counter()
    both = Counter()
    later_products = Counter()
    count = 0
    for earlier, later in masks_for_nested_sets(range(oracle.q+1), sizes):
        a = totals(earlier)
        b = totals(later)
        count += 1
        left.update(dict(zip(thresholds, a)))
        right.update(dict(zip(thresholds, b)))
        for i, t in enumerate(thresholds):
            for j, s in enumerate(thresholds):
                both[t, s] += a[i] * b[j]
                later_products[t, s] += b[i] * b[j]
    for t, s in product(thresholds, repeat=2):
        mixed = Fraction(both[t, s] * count - left[t] * right[s], count*count)
        later = Fraction(later_products[t, s] * count - right[t] * right[s], count*count)
        assert mixed == later * Fraction(falling(lower, 2*t), falling(upper, 2*t))
    return len(thresholds)**2


def run():
    moment_cases = event_cases = covariance_cases = 0
    group_counts = {}
    for q in (7, 8, 9, 11):
        oracle = PlaneChordOracle(q)
        sizes = (4, 6, 8)
        samples = tuple(masks_for_nested_sets(range(q+1), sizes))
        assert len(samples) == comb(q+1, 8) * comb(8, 6) * comb(6, 4)
        groups = configurations(oracle)
        group_counts[q] = len(groups)
        for centers in groups.values():
            hist = histogram_for(centers, samples)
            moments = witness_moments(q+1, sizes, centers, hist)
            moment_cases += len(moments)
            event_cases += recover_occupancy(hist, moments, sizes)
        covariance_cases += check_time_covariances(oracle, (6, 8))
    return {"ok": True, "field_pair_types": group_counts, "mixed_witness_cases": moment_cases,
            "occupancy_inversions": event_cases, "nested_covariances": covariance_cases}


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True))
