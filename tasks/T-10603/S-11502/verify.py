#!/usr/bin/env python3
"""Deterministic pure-stdlib certificate for ECDLP.R1013.H1.

Checks the three sextic-twist trace identities on a sample of integer (a, c)
pairs with p = a^2 - a*c + c^2:

  sum_{i=0}^{5} t_i        = 0
  sum_{i=0}^{5} t_i^2     = 12 p
  sum_{i=0}^{5} (p+1-t_i) = 6(p+1)

where t0=2a-c, t1=a+c, t2=-a+2c, t_{i+3}=-t_i.
"""
import json


def traces(a, c):
    t0 = 2 * a - c
    t1 = a + c
    t2 = -a + 2 * c
    return [t0, t1, t2, -t0, -t1, -t2]


def main() -> None:
    # Deterministic sample of (a, c) pairs; p need not be prime here since the
    # identities are purely algebraic over Z.
    samples = [
        (1, 0), (2, 1), (5, 3), (7, 2), (13, 5), (17, 7),
        (31, 11), (41, 13), (61, 19), (127, 37),
        (-3, 5), (8, -3), (0, 7), (11, -4),
    ]
    ok = True
    for a, c in samples:
        p = a * a - a * c + c * c
        ts = traces(a, c)
        s1 = sum(ts)
        s2 = sum(t * t for t in ts)
        s3 = sum(p + 1 - t for t in ts)
        assert s1 == 0, (a, c, p, ts, s1)
        assert s2 == 12 * p, (a, c, p, ts, s2)
        assert s3 == 6 * (p + 1), (a, c, p, ts, s3)
    print(json.dumps({"ok": True, "samples": len(samples)}))


if __name__ == "__main__":
    main()
