#!/usr/bin/env python3
"""Deterministic census for T-10129 (small-trace classification).

For every prime p with 3 < p <= 5000 and every integer trace t
with |t| <= 3 such that r = p + 1 - t is an odd prime, verify:
  * t is odd and in {-3, -1, 1, 3};
  * t == 1 iff r == p (anomalous);
  * for t in {-3, -1, 3} outside (p, r) == (5, 3): r divides
    neither p, p - 1, nor p^2 - 1, and ord_r(p) > 2;
  * the exception (5, 3, t=3) has ord_3(5) == 2.
Standard library only. Prints one JSON object on the last line.
"""
import json


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            step = i
            start = i * i
            sieve[start:n + 1:step] = [False] * ((n - start) // step + 1)
    return [i for i, ok in enumerate(sieve) if ok]


def order_mod(a, r):
    """Multiplicative order of a modulo prime r, or None if r | a."""
    a %= r
    if a == 0:
        return None
    x, k = a, 1
    while x != 1:
        x = (x * a) % r
        k += 1
        if k > r:
            raise AssertionError("order exceeds r - 1")
    return k


def main():
    limit = 5000
    prime_set = set(primes_upto(limit + 4))
    rows = []
    by_trace = {}
    anomalous = 0
    exceptions = []
    min_order = None
    for p in sorted(q for q in prime_set if 3 < q <= limit):
        for t in range(-3, 4):
            r = p + 1 - t
            if r not in prime_set or r % 2 == 0:
                continue
            assert t % 2 == 1, (p, r, t)
            assert t in (-3, -1, 1, 3), (p, r, t)
            assert (t == 1) == (r == p), (p, r, t)
            by_trace[str(t)] = by_trace.get(str(t), 0) + 1
            if t == 1:
                anomalous += 1
                assert order_mod(p, r) is None
                continue
            k = order_mod(p, r)
            if (p, r) == (5, 3):
                assert t == 3 and k == 2
                exceptions.append({"p": p, "r": r, "t": t, "k": k})
                continue
            assert p % r != 0, (p, r, t)
            assert (p - 1) % r != 0, (p, r, t)
            assert (p * p - 1) % r != 0, (p, r, t)
            assert k is not None and k > 2, (p, r, t, k)
            if min_order is None or k < min_order:
                min_order = k
            rows.append((p, r, t, k))
    result = {
        "ok": True,
        "limit": limit,
        "pairs": sum(by_trace.values()),
        "by_trace": by_trace,
        "anomalous_t1": anomalous,
        "nonanomalous_checked": len(rows),
        "exceptions": exceptions,
        "min_embedding_degree_nonanomalous": min_order,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
