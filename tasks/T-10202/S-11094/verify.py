#!/usr/bin/env python3
"""Independent finite-field/arithmetic check of the |t|<=5 trace classification.

Pure standard library.  For every prime p>3 up to LIMIT and every odd
t in {-5,-3,-1,1,3,5}, let r=p+1-t and keep the pairs with r an odd
prime.  It verifies:

  * t = 1 iff r = p (anomalous);
  * r | p^2 - 1 iff (p,r,t) is (5,3,3) or (7,3,5);
  * outside those two exceptions, r divides neither p, p-1, nor p^2-1.

The last bullet is exactly the Lean predicate EmbeddingDegreeGtTwo.
"""
import json
import sys
from math import isqrt


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def main(limit: int = 20000) -> int:
    exceptions = {(5, 3, 3), (7, 3, 5)}
    checked = 0
    anomalous_t1 = 0
    dvd_hits = []
    violations = []

    for p in range(5, limit + 1, 2):
        if not is_prime(p):
            continue
        for t in (-5, -3, -1, 1, 3, 5):
            r = p + 1 - t
            if r < 3 or not is_prime(r):
                continue
            checked += 1
            if (t == 1) != (r == p):
                violations.append(("anomalous_iff", p, r, t))
            if t == 1:
                anomalous_t1 += 1

            dvd_p = (p % r == 0)
            dvd_pm1 = ((p - 1) % r == 0)
            dvd_p2 = ((p * p - 1) % r == 0)

            if dvd_p2:
                dvd_hits.append((p, r, t))
                if (p, r, t) not in exceptions:
                    violations.append(("unexpected_dvd_p2", p, r, t))
            else:
                if (p, r, t) in exceptions:
                    violations.append(("missing_exception", p, r, t))
            if t != 1 and (p, r, t) not in exceptions:
                # Outside the two exceptions and outside the anomalous
                # t=1 case, EmbeddingDegreeGtTwo also rules out r | p
                # and r | p - 1.
                if dvd_p or dvd_pm1:
                    violations.append(("nonexception_dvd_p_or_p1", p, r, t))

    for ex in sorted(exceptions):
        if ex not in dvd_hits:
            violations.append(("missing_exception", ex))

    result = {
        "ok": not violations,
        "limit": limit,
        "prime_pairs_checked": checked,
        "anomalous_t1": anomalous_t1,
        "dvd_p2_minus_one_hits": len(dvd_hits),
        "exceptions": dvd_hits,
        "violation_count": len(violations),
        "violations": violations[:20],
    }
    print(json.dumps(result, sort_keys=True))
    return 0 if not violations else 1


if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    sys.exit(main(limit))
