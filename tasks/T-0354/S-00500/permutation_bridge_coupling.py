"""Exhaustive exact checks for a two-fiber permutation bridge coupling."""

import json
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb


MAX_TOTAL = 18


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def signed_count(steps, height, endpoint):
    twice_up_count = steps + endpoint - height
    if twice_up_count % 2:
        return 0
    return choose(steps, twice_up_count // 2)


@lru_cache(maxsize=None)
def reflected_count(steps, height, endpoint):
    positive = signed_count(steps, height, endpoint)
    if endpoint == 0:
        return positive
    return positive + signed_count(steps, height, -endpoint)


@lru_cache(maxsize=None)
def up_probability(remaining, height, endpoint):
    if height == 0:
        return Fraction(1)
    return Fraction(
        reflected_count(remaining - 1, height + 1, endpoint),
        reflected_count(remaining, height, endpoint),
    )


def height_probability(total, prefix, height, endpoint):
    return Fraction(
        reflected_count(prefix, 0, height) * reflected_count(total - prefix, height, endpoint),
        reflected_count(total, 0, endpoint),
    )


def require(condition, context):
    if not condition:
        raise AssertionError(str(context))


def verify_enumerated_bridges(total, counts):
    """Independently count reflected heights and up transitions in every signed word."""
    observed = {
        endpoint: [defaultdict(lambda: [0, 0]) for _ in range(total + 1)]
        for endpoint in range(-total, total + 1, 2)
    }
    for word in range(1 << total):
        endpoint = 2 * word.bit_count() - total
        records = observed[endpoint]
        signed_height = 0
        for prefix in range(total):
            height = abs(signed_height)
            signed_height += 1 if word & (1 << prefix) else -1
            row = records[prefix][height]
            row[0] += 1
            row[1] += int(abs(signed_height) > height)
        records[total][abs(signed_height)][0] += 1
        counts["signed_words_enumerated"] += 1

    for signed_endpoint, records in observed.items():
        endpoint = abs(signed_endpoint)
        bridge_size = choose(total, (total + signed_endpoint) // 2)
        for prefix, rows in enumerate(records):
            for height in range(prefix % 2, prefix + 1, 2):
                visits, up = rows.get(height, (0, 0))
                context = ("enumerated bridge", total, signed_endpoint, prefix, height)
                require(Fraction(visits, bridge_size) == height_probability(
                    total, prefix, height, endpoint
                ), context)
                counts["enumerated_height_checks"] += 1
                if prefix < total and visits:
                    require(Fraction(up, visits) == up_probability(
                        total - prefix, height, endpoint
                    ), ("enumerated up probability", *context))
                    counts["enumerated_kernel_checks"] += 1


def common_uniform_moves(low_up, high_up):
    return (
        (1, 1, min(low_up, high_up)),
        (-1, -1, 1 - max(low_up, high_up)),
        (1, -1, max(Fraction(0), low_up - high_up)),
        (-1, 1, max(Fraction(0), high_up - low_up)),
    )


def monochrome_probability(a, b, prefix):
    return Fraction(choose(a, prefix) + choose(b, prefix), choose(a + b, prefix))


def verify_balance(a, b, counts):
    total = a + b
    low_endpoint = abs(b - a - 2)
    high_endpoint = b - a

    for prefix in range(total):
        remaining = total - prefix
        for height in range(prefix % 2, prefix + 1, 2):
            if (reflected_count(remaining, height, low_endpoint)
                    and reflected_count(remaining, height, high_endpoint)):
                require(up_probability(remaining, height, low_endpoint) <= up_probability(
                    remaining, height, high_endpoint
                ), ("same-height kernel order", a, b, prefix, height))
                counts["same_height_kernel_order_checks"] += 1

    joint = {(0, 0): Fraction(1)}
    for prefix in range(total + 1):
        low_marginal, high_marginal = defaultdict(Fraction), defaultdict(Fraction)
        next_joint = defaultdict(Fraction)
        for (low, high), mass in joint.items():
            require(low <= high, ("coupling order", a, b, prefix, low, high))
            low_marginal[low] += mass
            high_marginal[high] += mass
            counts["ordered_joint_state_checks"] += 1
            if prefix < total:
                low_up = up_probability(total - prefix, low, low_endpoint)
                high_up = up_probability(total - prefix, high, high_endpoint)
                for low_move, high_move, weight in common_uniform_moves(low_up, high_up):
                    if weight:
                        next_joint[low + low_move, high + high_move] += mass * weight

        require(sum(joint.values()) == 1, ("joint normalization", a, b, prefix))
        for height in range(prefix % 2, prefix + 1, 2):
            require(low_marginal[height] == height_probability(
                total, prefix, height, low_endpoint
            ), ("low marginal", a, b, prefix, height))
            require(high_marginal[height] == height_probability(
                total, prefix, height, high_endpoint
            ), ("high marginal", a, b, prefix, height))
            counts["coupled_marginal_checks"] += 2
        if prefix:
            require(low_marginal[prefix] == monochrome_probability(a + 1, b - 1, prefix),
                    ("balanced hypergeometric probability", a, b, prefix))
            require(high_marginal[prefix] == monochrome_probability(a, b, prefix),
                    ("original hypergeometric probability", a, b, prefix))
            counts["hypergeometric_checks"] += 2
        joint = next_joint
    counts["balancing_pairs_checked"] += 1


def main():
    counts = dict.fromkeys([
        "signed_words_enumerated", "enumerated_height_checks", "enumerated_kernel_checks",
        "balancing_pairs_checked", "same_height_kernel_order_checks", "ordered_joint_state_checks",
        "coupled_marginal_checks", "hypergeometric_checks",
    ], 0)
    for total in range(MAX_TOTAL + 1):
        verify_enumerated_bridges(total, counts)
        for a in range((total + 1) // 2):
            verify_balance(a, total - a, counts)
    print(json.dumps({"ok": True, "max_total": MAX_TOTAL, **counts}, sort_keys=True))


if __name__ == "__main__":
    main()
