"""Check bounded-multiplicity target counts in the Klein four group."""
import json
from collections import Counter
from itertools import product


def distributions(cap):
    counts = {(0, 0): 1}
    for label in range(4):
        updated = Counter()
        for (total, target), count in counts.items():
            for multiplicity in range(cap + 1):
                addend = label if multiplicity % 2 else 0
                updated[total + multiplicity, target ^ addend] += count
        counts = updated
    return counts


def direct_counts(cap):
    counts = Counter()
    for profile in product(range(cap + 1), repeat=4):
        target = 0
        for label, multiplicity in enumerate(profile):
            if multiplicity % 2:
                target ^= label
        counts[sum(profile), target] += 1
    return counts


def audit():
    expected = {"caps": 0, "degrees": 0, "target_bins": 0,
                "exceptional_even_degrees": 0, "direct_profiles": 0}
    example = {}
    for s in range(1, 33):
        cap = 2 * s - 1
        counts = distributions(cap)
        if s <= 4:
            assert counts == direct_counts(cap)
            expected["direct_profiles"] += (cap + 1) ** 4
        exceptional = []
        for n in range(4 * cap + 1):
            values = [counts[n, i] for i in range(4)]
            k = min(n, 4 * cap - n) // 2
            if n % 2:
                coefficient = 0
            elif k < s:
                coefficient = k + 1
            else:
                coefficient = 4 * s - 3 * (k + 1)
            assert values[1] == values[2] == values[3]
            assert values[0] - values[1] == coefficient
            assert (len(set(values)) == 1) == (coefficient == 0)
            if n % 2 == 0 and coefficient == 0:
                exceptional.append(n)
            expected["degrees"] += 1
            expected["target_bins"] += 4
        theory = [8 * s // 3 - 2, 16 * s // 3 - 2] if s % 3 == 0 else []
        assert exceptional == theory
        expected["exceptional_even_degrees"] += len(exceptional)
        expected["caps"] += 1
        if s == 3:
            example = {str(n): [counts[n, i] for i in range(4)] for n in exceptional}
    return {"checks": expected, "cap_five": example}


if __name__ == "__main__":
    print(json.dumps(audit()))
