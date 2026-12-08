"""Finite checks for a sign-invariant observation model. Python 3, stdlib."""
import json
from itertools import product


def check_binary_channels():
    # Four abstract inputs, paired as (0, 1) and (2, 3).
    # Each entry is four times Pr[output=1 | input=i].
    total = sharp = strict = invariant = 0
    for probabilities in product(range(5), repeat=4):
        # Optimal four-way success = sum over outputs of max likelihood / 4.
        # Scale all success probabilities by 16 to use only integers.
        optimum = max(probabilities) + 4 - min(probabilities)
        pair_bound = 8 + sum(
            abs(probabilities[i] - probabilities[i + 1]) for i in (0, 2)
        )
        assert optimum <= pair_bound
        total += 1
        sharp += optimum == pair_bound
        strict += optimum < pair_bound
        if probabilities[0] == probabilities[1] and probabilities[2] == probabilities[3]:
            invariant += 1
            assert optimum <= 8
    return total, sharp, strict, invariant


def check_finite_labels():
    cases = 0
    for size in range(2, 7):
        for alphabet in range(1, min(3, size) + 1):
            for labels in product(range(alphabet), repeat=size):
                # Grant the decoder the orbit. Maximize its successes by
                # choosing one representative of each observed label.
                best_hits = sum(any(x == tag for x in labels) for tag in range(alphabet))
                assert best_hits == len(set(labels)) <= min(alphabet, size)
                cases += 1
    return cases


def check_public_point():
    p = 2**256 - 2**32 - 977
    x = int("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16)
    y = int("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16)
    reflected = (-y) % p
    assert y != reflected
    assert y * y % p == reflected * reflected % p == (x**3 + 7) % p
    assert y % 2 != reflected % 2
    return True


if __name__ == "__main__":
    total, sharp, strict, invariant = check_binary_channels()
    result = dict(channels=total, sharp=sharp, strict=strict, invariant=invariant,
                  label_maps=check_finite_labels(), public_pair=check_public_point(), ok=True)
    print(json.dumps(result, sort_keys=True))
