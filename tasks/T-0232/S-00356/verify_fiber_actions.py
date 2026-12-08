"""Verify Frobenius-style affine permutations on abstract finite-field torsors.

The convention is c = F(origin) - origin, with labels in F_ell. No curve,
group-generator search, or point discrete logarithm enters the computation.
Python 3.9+; standard library only.
"""

import json
from math import lcm


PRIMES = (2, 3, 5, 7, 11, 13, 17, 19)


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def cycles(permutation):
    remaining = set(range(len(permutation)))
    result = []
    while remaining:
        start = min(remaining)
        orbit = []
        x = start
        while x in remaining:
            remaining.remove(x)
            orbit.append(x)
            x = permutation[x]
        require(x == start, "not a permutation")
        result.append(orbit)
    return result


def multiplicative_order(ell, lam):
    for m in range(1, ell):
        if pow(lam, m, ell) == 1:
            return m
    raise AssertionError("nonzero multiplier has no multiplicative order")


def verify(ell, lam, c):
    # Build the permutation as a finite array. Compose arrays to get measured
    # fixed points, independently of the closed expression for the m-th power.
    labels = tuple(range(ell))
    permutation = tuple((lam*x + c) % ell for x in labels)
    orbit_list = cycles(permutation)
    require(len(set(permutation)) == ell, "permutation coverage")

    for shift in labels:
        # A new label j denotes the old label shift+j. Translate the output
        # back before reading the displacement of the new origin.
        new_permutation = tuple((permutation[(shift+j) % ell] - shift) % ell for j in labels)
        new_c = (c + (lam-1)*shift) % ell
        require(new_permutation[0] == new_c, "displacement sign under change of lift")
        require(all(new_permutation[j] == (lam*j + new_c) % ell for j in labels),
                "relabelled permutation")
    require(permutation[0] == c, "forward origin displacement")

    order = multiplicative_order(ell, lam)
    predicted_split = order if lam != 1 else (1 if c == 0 else ell)
    orbit_split = lcm(*(len(orbit) for orbit in orbit_list))
    require(orbit_split == predicted_split, "cycle lcm versus splitting degree")

    power = labels
    first_full = None
    first_nonempty = None
    record = {}
    for m in range(1, 2*ell+2):
        power = tuple(permutation[y] for y in power)
        fixed = [j for j in labels if power[j] == j]
        mult = pow(lam, m, ell)
        displacement = (m*c if lam == 1 else c*(mult-1)*pow(lam-1, -1, ell)) % ell
        require(power[0] == displacement, "iterated origin displacement")
        require(all((power[j]-j) % ell == (displacement+(mult-1)*j) % ell for j in labels),
                "iterated signed displacement")
        from_equation = [j for j in labels if (1-mult)*j % ell == displacement]
        require(fixed == from_equation, "fixed-point equation has the wrong sign")

        if lam == 1:
            predicted_count = ell if (m*c) % ell == 0 else 0
        else:
            predicted_count = ell if m % order == 0 else 1
        require(len(fixed) == predicted_count, "fixed-point count")
        if first_nonempty is None and fixed:
            first_nonempty = m
        if first_full is None and len(fixed) == ell:
            first_full = m
        if m <= predicted_split:
            record[m] = fixed

    require(first_full == predicted_split, "first degree splitting every label")
    require(first_nonempty == (ell if lam == 1 and c != 0 else 1),
            "first degree admitting any fixed point")
    return {"ell": ell, "lambda": lam, "c": c, "cycles": orbit_list,
            "first_nonempty": first_nonempty, "first_split": first_full,
            "fixed_labels_by_degree": record}


def main():
    cases = 0
    degree_checks = 0
    lift_changes = 0
    examples = []
    for ell in PRIMES:
        for lam in range(1, ell):
            for c in range(ell):
                try:
                    case = verify(ell, lam, c)
                except AssertionError as error:
                    raise AssertionError(f"ell={ell}, lambda={lam}, c={c}: {error}") from error
                cases += 1
                degree_checks += 2*ell + 1
                lift_changes += ell
                if ell == 5 and c == 1 and lam in (1, 2):
                    examples.append(case)
    require(cases == 950, "incomplete affine family")
    print(json.dumps({"ok": True, "primes": PRIMES, "affine_permutations": cases,
                      "degree_checks": degree_checks, "lift_changes": lift_changes,
                      "examples": examples}, sort_keys=True))


if __name__ == "__main__":
    main()
