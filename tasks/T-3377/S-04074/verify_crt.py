"""Independent finite checks of Bezout CRT uniqueness for 25 coprime pairs."""

import json
from math import gcd


def bezout(a, b):
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t


def make_pairs():
    pairs = []
    for i in range(25):
        m1 = i + 2
        m2 = i * i + 5
        while gcd(m1, m2) != 1:
            m2 += 1
        pairs.append((m1, m2))
    assert len(pairs) == len(set(pairs)) == 25
    return pairs


def verify():
    values_checked = 0
    antecedents_checked = 0
    pairs = make_pairs()

    for i, (m1, m2) in enumerate(pairs):
        assert m1 > 1 and m2 > 1 and gcd(m1, m2) == 1
        d, s, t = bezout(m1, m2)
        assert d == 1 and s * m1 + t * m2 == 1
        product = m1 * m2
        a = 17 * i - 100

        for delta in range(-2 * product, 2 * product + 1):
            x = a + delta
            assert x - a == delta
            both = delta % m1 == 0 and delta % m2 == 0
            product_divides = delta % product == 0
            assert both == product_divides
            values_checked += 1

            if both:
                u = delta // m1
                v = delta // m2
                assert x - a == u * m1 == v * m2
                assert x - a == (s * v + t * u) * product
                antecedents_checked += 1

    assert antecedents_checked == 5 * len(pairs)
    return {
        "ok": True,
        "pairs_checked": len(pairs),
        "values_checked": values_checked,
        "antecedents_checked": antecedents_checked,
        "all_coprime": True,
        "bezout_identity_verified": True,
        "crt_uniqueness_verified": True,
    }


if __name__ == "__main__":
    print(json.dumps(verify(), separators=(",", ":")))
