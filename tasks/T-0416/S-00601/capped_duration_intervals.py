"""Check sharp integer capped-duration and tail sets by exhaustive completion."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations_with_replacement, product
import json


@dataclass(frozen=True)
class Record:
    kind: str
    time: int
    high: int | None = None


ROWS = (
    Record("exact", 0), Record("exact", 1), Record("exact", 4), Record("exact", 9),
    Record("interval", 0, 1), Record("interval", 0, 3), Record("interval", 2, 2),
    Record("interval", 2, 6), Record("interval", 4, 9),
    Record("right", 0), Record("right", 2), Record("right", 4), Record("right", 8),
)
HORIZONS = (0, 1, 2, 4, 8)


def consistent(record, completion):
    if record.kind == "exact":
        return completion == record.time
    if record.kind == "interval":
        return record.time <= completion <= record.high
    if record.kind == "right":
        return completion > record.time
    raise ValueError(record)


def raw_bounds(record):
    if record.kind == "exact":
        return record.time, record.time
    if record.kind == "interval":
        return record.time, record.high
    if record.kind == "right":
        return record.time + 1, None
    raise ValueError(record)


def cap_bounds(bounds, horizon):
    lower, upper = bounds
    return min(lower, horizon), horizon if upper is None else min(upper, horizon)


def analytic_tail(bounds, threshold, inclusive):
    def crosses(value):
        return value is None or value > threshold or (inclusive and value == threshold)

    forced = sum(crosses(lower) for lower, _ in bounds)
    possible = sum(crosses(upper) for _, upper in bounds)
    return set(range(forced, possible + 1))


def check_scenario(rows, horizon):
    thresholds = range(horizon + 1)
    # Each omitted right-censored completion is above the cap and every threshold.
    # Replace it by `ceiling`, which is itself feasible for every censored row.
    ceiling = max([horizon + 1] + [row.time + 1 for row in rows] + [
        row.high for row in rows if row.high is not None
    ])
    choices = [[n for n in range(ceiling + 1) if consistent(row, n)] for row in rows]
    capped_sums = set()
    tails = {
        (capped, inclusive, threshold): set()
        for capped in (False, True)
        for inclusive in (False, True)
        for threshold in thresholds
    }
    completion_count = 0
    for completion in product(*choices):
        completion_count += 1
        caps = tuple(min(value, horizon) for value in completion)
        capped_sums.add(sum(caps))
        for threshold in thresholds:
            tails[True, False, threshold].add(sum(value > threshold for value in caps))
            tails[True, True, threshold].add(sum(value >= threshold for value in caps))
            tails[False, False, threshold].add(sum(value > threshold for value in completion))
            tails[False, True, threshold].add(sum(value >= threshold for value in completion))

    raw = [raw_bounds(row) for row in rows]
    capped = [cap_bounds(bounds, horizon) for bounds in raw]
    low = sum(lower for lower, _ in capped)
    high = sum(upper for _, upper in capped)
    if capped_sums != set(range(low, high + 1)):
        raise AssertionError((rows, horizon, "capped sum", capped_sums, low, high))
    for (use_cap, inclusive, threshold), observed in tails.items():
        expected = analytic_tail(capped if use_cap else raw, threshold, inclusive)
        if observed != expected:
            raise AssertionError((rows, horizon, use_cap, inclusive, threshold, observed, expected))
    return completion_count, len(tails), tails


def ranking_reversal():
    trials = {
        "A": (Record("interval", 1, 5), Record("right", 2)),
        "B": (Record("exact", 3), Record("exact", 5)),
    }
    completions = (
        {"A": (5, 7), "B": (3, 5)},
        {"A": (1, 3), "B": (3, 5)},
    )
    results = []
    for completion in completions:
        stats = {}
        for group, values in completion.items():
            if not all(consistent(row, value) for row, value in zip(trials[group], values)):
                raise AssertionError((group, values, "invalid reversal witness"))
            caps = [min(value, 6) for value in values]
            stats[group] = [sum(caps), sum(value > 4 for value in caps), sum(value >= 4 for value in caps)]
        results.append(stats)
    if not all(a > b for a, b in zip(results[0]["A"], results[0]["B"])):
        raise AssertionError(results[0])
    if not all(a < b for a, b in zip(results[1]["A"], results[1]["B"])):
        raise AssertionError(results[1])
    return results


def main():
    checked = Counter()
    for length in range(4):
        for rows in combinations_with_replacement(ROWS, length):
            for horizon in HORIZONS:
                completions, tails, _ = check_scenario(rows, horizon)
                checked["scenarios"] += 1
                checked["completion_checks"] += completions
                checked["tail_set_checks"] += tails
                checked["zero_horizon_scenarios"] += horizon == 0
    _, _, edge = check_scenario((Record("right", 8),), 8)
    capped_strict_at_cap = sorted(edge[True, False, 8])
    uncapped_strict_at_cap = sorted(edge[False, False, 8])
    if capped_strict_at_cap != [0] or uncapped_strict_at_cap != [1]:
        raise AssertionError(edge)
    print(json.dumps({
        "ok": True,
        **checked,
        "capped_strict_at_cap": capped_strict_at_cap,
        "uncapped_strict_at_cap": uncapped_strict_at_cap,
        "reversal": ranking_reversal(),
    }, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
