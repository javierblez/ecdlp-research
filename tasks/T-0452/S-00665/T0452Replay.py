"""Replay the Hall criterion and sharp conditional sums for inclusive integer tails."""

import json
from itertools import combinations, combinations_with_replacement, product


def capacities(n, tails):
    cumulative = (n,) + tails + (0,)
    return tuple(a-b for a,b in zip(cumulative,cumulative[1:]))


def row_options(rows, thresholds, horizon):
    cuts = (0,) + thresholds + (horizon+1,)
    # When threshold zero is present, the first half-open band is empty.
    options = []
    for lo,hi in rows:
        row = []
        for b,(start,stop) in enumerate(zip(cuts,cuts[1:])):
            low,high = max(lo,start),min(hi,stop-1)
            if low <= high:
                row.append((b,low,high))
        assert row
        options.append(row)
    return options


def hall_blocks(options, bands):
    """A block must absorb every row whose entire neighborhood lies in it."""
    constraints = []
    for start in range(bands):
        for stop in range(start+1,bands+1):
            trapped = sum(start <= row[0][0] and row[-1][0] < stop for row in options)
            if trapped:
                constraints.append((start,stop,trapped))
    return constraints


def hall_ok(cap, constraints):
    if any(v < 0 for v in cap):
        return False
    prefix = [0]
    for v in cap:
        prefix.append(prefix[-1]+v)
    return all(trapped <= prefix[stop]-prefix[start] for start,stop,trapped in constraints)


def assignment_bounds(options,bands):
    """State is the used capacity vector; store sharp total-cost extrema."""
    previous = {(0,)*bands:(0,0)}
    for row in options:
        following = {}
        for counts,(lo,hi) in previous.items():
            for b,cost_lo,cost_hi in row:
                dest = counts[:b]+(counts[b]+1,)+counts[b+1:]
                low,high = lo+cost_lo,hi+cost_hi
                if dest in following:
                    old_lo,old_hi = following[dest]
                    low,high = min(old_lo,low),max(old_hi,high)
                following[dest] = (low,high)
        previous = following
    return previous


def brute_support(rows,thresholds):
    support = {}
    completions = {}
    for values in product(*(range(lo,hi+1) for lo,hi in rows)):
        tails = tuple(sum(x>=t for x in values) for t in thresholds)
        support.setdefault(tails,set()).add(sum(values))
        completions[tails] = completions.get(tails,0)+1
    return support,completions


def check(horizon,rows,thresholds,stats):
    n = len(rows)
    bands = len(thresholds)+1
    options = row_options(rows,thresholds,horizon)
    constraints = hall_blocks(options,bands)
    bounds = assignment_bounds(options,bands)
    direct,completions = brute_support(rows,thresholds)
    stats['row_threshold_systems'] += 1
    stats['assignments_enumerated'] += sum(completions.values())
    for tails in product(range(n+1),repeat=len(thresholds)):
        cap = capacities(n,tails)
        predicted = hall_ok(cap,constraints)
        expected = direct.get(tails)
        assert predicted == (expected is not None), (horizon,rows,thresholds,tails)
        computed = bounds.get(cap)
        assert (computed is None) == (expected is None), (horizon,rows,thresholds,tails)
        stats['tail_vectors'] += 1
        if expected is not None:
            low,high = computed
            assert (low,high) == (min(expected),max(expected))
            assert expected == set(range(low,high+1)), (horizon,rows,thresholds,tails,expected)
            stats['feasible'] += 1
            stats['both_endpoint_checks'] += 2
            stats['interval_support_checks'] += 1
        elif min(cap)<0:
            stats['negative_capacity'] += 1
        else:
            stats['hall_infeasible'] += 1


def fixture(horizon,rows,thresholds,tails,expected):
    cap = capacities(len(rows),tails)
    opts = row_options(rows,thresholds,horizon)
    num_bands = len(thresholds)+1
    assert hall_ok(cap,hall_blocks(opts,num_bands)) == (expected is not None)
    assert assignment_bounds(opts,num_bands).get(cap) == expected
    support,completions = brute_support(rows,thresholds)
    expected_support = set() if expected is None else set(range(expected[0],expected[1]+1))
    assert support.get(tails,set()) == expected_support
    return completions.get(tails,0)


def main():
    stats = dict.fromkeys(('row_threshold_systems','assignments_enumerated','tail_vectors',
                          'feasible','negative_capacity','hall_infeasible','both_endpoint_checks',
                          'interval_support_checks'),0)
    # Canonical row order removes only relabelings. Every subset of [0,H] is a threshold list.
    for H in range(4):
        intervals = [(l,u) for l in range(H+1) for u in range(l,H+1)]
        for n in range(4):
            for rows in combinations_with_replacement(intervals,n):
                for k in range(H+2):
                    for thresholds in combinations(range(H+1),k):
                        check(H,rows,thresholds,stats)
    # Empty cohort, no thresholds, empty first band, zero-width rows, H-atoms,
    # imposed zero capacity, invalid counts, and jointly incompatible marginal tails.
    fixtures = [
        (3,(),(0,3),(0,0),(0,0)),
        (3,((0,3),(3,3)),(),(),(3,6)),
        (0,((0,0),),(0,),(1,),(0,0)),
        (0,((0,0),),(0,),(0,),None),
        (4,((0,0),(4,4),(1,3)),(0,2,4),(3,1,1),(5,5)),
        (4,((0,0),(4,4),(1,3)),(0,2,4),(3,2,1),(6,7)),
        (4,((0,4),),(2,),(2,),None),
        (4,((0,4),),(2,),(-1,),None),
        (2,((0,2),(1,1)),(1,2),(1,1),None),
    ]
    for args in fixtures:
        fixture(*args)
    implicit = ((0,2),(1,1))
    assert (1,) in brute_support(implicit,(1,))[0] and (1,) in brute_support(implicit,(2,))[0]
    h16_count = fixture(16,((0,16),(2,12),(4,7),(9,16)),(5,10),(3,1),(20,38))
    assert h16_count == 1173
    print(json.dumps(dict(ok=True,max_horizon=3,max_rows=3,fixtures=len(fixtures)+1,
                          h16_feasible_completions=h16_count,h16_attainable_sums=19,**stats),
                     sort_keys=True,separators=(',',':')))


if __name__ == '__main__':
    main()
