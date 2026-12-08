"""Exact projective-point orbit census. Python 3 standard library.

SEC 2 v2.0, section 2.4.1 (https://www.secg.org/sec2-v2.pdf) supplies the
secp256k1 base point order and cofactor one. That input is trusted metadata.
For the small-field model this program certifies primality by trial division
and checks the declared full curve cardinality by exhaustive enumeration.
"""

import json
from collections import Counter, defaultdict
from itertools import product
from math import isqrt


SECP_P = 2**256 - 2**32 - 977
SECP_N = int("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16)
SECP_METADATA = {
    "model": "SEC2-v2-secp256k1", "p": SECP_P, "a": 0, "b": 7,
    "full_order": SECP_N, "generator_order": SECP_N, "cofactor": 1,
}
SMALL_P_LIMIT = 97


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime_small(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def enumerate_base_order(p, a, b):
    return 1 + sum((y*y - x**3 - a*x - b) % p == 0 for x in range(p) for y in range(p))


def validate_metadata(meta):
    require(isinstance(meta, dict), "expected a metadata object")
    require(all(type(meta.get(name)) is int for name in ("p", "a", "b", "full_order")),
            "expected integer p, a, b and the full projective curve order")
    p, a, b, order = (meta[name] for name in ("p", "a", "b", "full_order"))
    if meta.get("model") == "SEC2-v2-secp256k1":
        require(all(type(meta.get(k)) is type(v) and meta[k] == v for k, v in SECP_METADATA.items()),
                "mismatch with the fixed documented SEC 2 parameters")
    elif meta.get("model") == "exhaustive-small-prime":
        require(3 < p <= SMALL_P_LIMIT and prime_small(p), "unsupported or nonprime small field")
    else:
        raise ValueError("unrecognized metadata model")
    require((4*a**3 + 27*b*b) % p != 0, "singular curve")
    require(order > 0 and (p + 1 - order)**2 <= 4*p, "order outside Hasse interval")
    if meta["model"] == "exhaustive-small-prime":
        require(order == enumerate_base_order(p, a, b), "declared full order disagrees with enumeration")
    return p, p + 1 - order


def census(meta, maximum):
    """Return N_m and counts of closed points of exact degree m, starting at index 1."""
    require(type(maximum) is int and maximum > 0, "maximum degree must be a positive integer")
    p, t = validate_metadata(meta)
    previous, current = 2, t
    counts = {}
    cycles = {}
    for m in range(1, maximum + 1):
        counts[m] = p**m + 1 - current
        require(current*current <= 4*p**m, "extension Hasse bound")
        # N_m = sum_{e|m} e*C_e. Remove all proper divisors before division.
        proper = sum(e * c for e, c in cycles.items() if m % e == 0)
        exact_points = counts[m] - proper
        require(exact_points >= 0 and exact_points % m == 0, "invalid orbit census")
        cycles[m] = exact_points // m
        previous, current = current, t*current - p*previous
    return counts, cycles


def divisible_by_monic(f, g, p):
    rest = list(f)
    for high in range(len(f)-1, len(g)-2, -1):
        coefficient = rest[high]
        shift = high - len(g) + 1
        for i, g_i in enumerate(g):
            rest[shift + i] = (rest[shift + i] - coefficient*g_i) % p
    return not any(rest)


class SmallField:
    """Polynomial-basis F_p[X]/(f). An integer encodes its base-p coefficient digits."""

    def __init__(self, p, modulus):
        require(type(p) is int and 2 <= p <= SMALL_P_LIMIT and prime_small(p), "field base is not prime")
        require(isinstance(modulus, (tuple, list)) and 2 <= len(modulus) <= 5 and modulus[-1] == 1
                and all(type(c) is int and 0 <= c < p for c in modulus), "invalid monic modulus")
        self.p = p
        self.f = tuple(modulus)
        self.m = len(modulus) - 1
        self.q = p**self.m
        require(self.q <= 1000, "direct enumeration is limited to 1000 elements")
        for degree in range(1, self.m // 2 + 1):
            for coeffs in product(range(p), repeat=degree):
                require(not divisible_by_monic(self.f, coeffs + (1,), p), "reducible modulus")
        self.digits = [tuple((a // p**i) % p for i in range(self.m)) for a in range(self.q)]

    def encode(self, coeffs):
        result = 0
        for c in reversed(coeffs):
            result = result*self.p + c % self.p
        return result

    def add(self, a, b):
        return self.encode([x+y for x, y in zip(self.digits[a], self.digits[b])])

    def mul(self, a, b):
        poly = [0] * (2*self.m - 1)
        for i, x in enumerate(self.digits[a]):
            for j, y in enumerate(self.digits[b]):
                poly[i+j] += x*y
        for high in range(len(poly)-1, self.m-1, -1):
            c = poly[high] % self.p
            for i in range(self.m):
                poly[high-self.m+i] -= c * self.f[i]
        return self.encode(poly[:self.m])

    def power(self, a, n):
        result = 1
        while n:
            if n & 1:
                result = self.mul(result, a)
            a = self.mul(a, a)
            n //= 2
        return result


def direct_orbits(field, a, b):
    """List actual affine pairs plus the single point at infinity, then visit cycles."""
    require((4*a**3 + 27*b*b) % field.p != 0 and field.p > 3, "unsupported short curve")
    squares = defaultdict(list)
    for y in range(field.q):
        squares[field.mul(y, y)].append(y)
    points = {None}
    for x in range(field.q):
        rhs = field.add(field.add(field.power(x, 3), field.mul(a % field.p, x)), b % field.p)
        points.update((x, y) for y in squares[rhs])
    frob = [field.power(x, field.p) for x in range(field.q)]
    require(len(set(frob)) == field.q, "Frobenius is not a permutation")
    visited = set()
    histogram = Counter()
    for start in points:
        if start in visited:
            continue
        curr, length = start, 0
        while curr not in visited:
            require(curr in points, "Frobenius left the curve")
            visited.add(curr)
            length += 1
            curr = None if curr is None else (frob[curr[0]], frob[curr[1]])
        require(curr == start and field.m % length == 0, "invalid Frobenius cycle")
        histogram[length] += 1
    require(visited == points and sum(k*v for k, v in histogram.items()) == len(points),
            "incomplete projective orbit enumeration")
    return len(points), dict(sorted(histogram.items()))


def toy(a, b):
    return {"model": "exhaustive-small-prime", "p": 5, "a": a, "b": b,
            "full_order": enumerate_base_order(5, a, b)}


def main():
    ns, cs = census(SECP_METADATA, 4)
    samples = [toy(3, 2), toy(0, 1)]
    profiles = []
    # Coefficients in ascending degree; irreducibility is checked above.
    moduli = [(0, 1), (2, 0, 1), (1, 1, 0, 1), (2, 0, 0, 0, 1)]
    for modulus in moduli:
        field = SmallField(5, modulus)
        for meta in samples:
            n, c = census(meta, field.m)
            actual_n, actual_cycles = direct_orbits(field, meta["a"], meta["b"])
            predicted = {e: c[e] for e in c if field.m % e == 0 and c[e]}
            require(actual_n == n[field.m] and actual_cycles == predicted,
                    "pointwise enumeration disagrees with recurrence/divisor inversion")
            profiles.append({"a": meta["a"], "b": meta["b"], "m": field.m,
                             "modulus": list(modulus), "points": actual_n, "cycles": actual_cycles})

    base = samples[0]
    witness_only = dict(base, generator_order=base["full_order"])
    del witness_only["full_order"]
    malformed = [witness_only, dict(base, full_order=base["full_order"]-1),
                 dict(base, full_order=200), dict(base, a=0, b=0), dict(base, p=9),
                 dict(base, p=3), dict(base, p=SECP_P), dict(base, full_order=True),
                 dict(base, model="unverified"), dict(SECP_METADATA, cofactor=2),
                 dict(SECP_METADATA, generator_order=SECP_N-1), dict(SECP_METADATA, p=SECP_P-2)]
    for meta in malformed:
        try:
            census(meta, 1)
        except ValueError:
            continue
        raise AssertionError("an invalid metadata record passed")
    for bad_m in (0, -1, True):
        try:
            census(base, bad_m)
        except ValueError:
            continue
        raise AssertionError("a malformed extension degree passed")
    try:
        SmallField(5, (4, 0, 1))  # x^2-1
    except ValueError:
        pass
    else:
        raise AssertionError("a reducible field model passed")
    print(json.dumps({
        "ok": True, "secp_trace": str(SECP_P + 1 - SECP_N),
        "secp_points": [str(ns[m]) for m in range(1, 5)],
        "secp_cycles": [str(cs[m]) for m in range(1, 5)],
        "projective_profiles": profiles, "direct_checks": len(profiles),
        "invalid_metadata": len(malformed), "invalid_degrees": 3, "reducible_rejected": True,
    }, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
