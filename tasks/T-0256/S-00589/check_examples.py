from collections import Counter
from fractions import Fraction
from itertools import permutations, product, combinations
import json

labels = "AAABBC"
batches = [range(2), range(2, 5), range(5, 6)]
histogram = Counter()
for order in set(permutations(labels)):
    same = sum(order[i] == order[j] for batch in batches for i, j in combinations(batch, 2))
    histogram[same] += 1
total = sum(histogram.values())
mean = sum(Fraction(w*n,total) for w,n in histogram.items())
variance = sum(Fraction(n,total)*(w-mean)**2 for w,n in histogram.items())
assert total == 60 and mean == Fraction(16, 15)
candidate_totals = sorted({sum(x) for x in product([2], [3, 4], [5, 6])})
assert candidate_totals == [10, 11, 12] and sum([3,4,4]) == 11
print(json.dumps({"ok":True, "allocations":total, "histogram":dict(sorted(histogram.items())),
                  "mean":str(mean), "variance":str(variance), "possible_totals":candidate_totals}))
