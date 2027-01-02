#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for Euler four-square/quaternion
norm multiplicativity.

Checks, over exact integers and mod primes 101, 1009, 10007:
  (a0^2+a1^2+a2^2+a3^2)(b0^2+b1^2+b2^2+b3^2)
   = c0^2+c1^2+c2^2+c3^2
for both quaternion-product orientations, with exact component identities
for all 8-tuples.  Also checks the universal sign values at fixed unit
tuples.  No timing keys; flat scalar JSON.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import random

PRIMES = (101, 1009, 10007)
GRID_RANGE = (-1, 0, 1)


def norm4(a):
    return sum(x * x for x in a)


def c_components(a, b, mod=None):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    vals = (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )
    if mod is not None:
        return tuple(v % mod for v in vals)
    return vals


def d_components(a, b, mod=None):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    vals = (
        b0 * a0 - b1 * a1 - b2 * a2 - b3 * a3,
        b0 * a1 + b1 * a0 + b2 * a3 - b3 * a2,
        b0 * a2 - b1 * a3 + b2 * a0 + b3 * a1,
        b0 * a3 + b1 * a2 - b2 * a1 + b3 * a0,
    )
    if mod is not None:
        return tuple(v % mod for v in vals)
    return vals


def check_tuple(a, b, mod=None):
    nprod = norm4(a) * norm4(b)
    c = c_components(a, b, mod)
    d = d_components(a, b, mod)
    if mod is None:
        okc = nprod == sum(v * v for v in c)
        okd = nprod == sum(v * v for v in d)
    else:
        target = nprod % mod
        okc = target == sum(v * v for v in c) % mod
        okd = target == sum(v * v for v in d) % mod
    return okc and okd


def main():
    grid = grid_ok = 0
    for a0 in GRID_RANGE:
        for a1 in GRID_RANGE:
            for a2 in GRID_RANGE:
                for a3 in GRID_RANGE:
                    a = (a0, a1, a2, a3)
                    for b0 in GRID_RANGE:
                        for b1 in GRID_RANGE:
                            for b2 in GRID_RANGE:
                                for b3 in GRID_RANGE:
                                    grid += 1
                                    if check_tuple(a, (b0, b1, b2, b3)):
                                        grid_ok += 1
    rng = random.Random(112050)
    rnd = rnd_ok = 0
    for _ in range(5000):
        a = tuple(rng.randint(-1000, 1000) for _ in range(4))
        b = tuple(rng.randint(-1000, 1000) for _ in range(4))
        rnd += 1
        if check_tuple(a, b):
            rnd_ok += 1
    mod_checked = mod_ok = 0
    for p in PRIMES:
        for _ in range(1000):
            a = tuple(rng.randrange(p) for _ in range(4))
            b = tuple(rng.randrange(p) for _ in range(4))
            mod_checked += 1
            if check_tuple(a, b, p):
                mod_ok += 1
    # Explicit unit/basis cross-check of both product orientations.
    basis = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    basis_checked = basis_ok = 0
    sign_checked = sign_ok = 0
    # Quaternion multiplication table on basis (1,i,j,k) with i^2=j^2=k^2=-1,
    # ij=k, jk=i, ki=j, ji=-k, kj=-i, ik=-j.
    table = {
        (0, 0): (1, 0, 0, 0), (0, 1): (0, 1, 0, 0),
        (0, 2): (0, 0, 1, 0), (0, 3): (0, 0, 0, 1),
        (1, 0): (0, 1, 0, 0), (2, 0): (0, 0, 1, 0),
        (3, 0): (0, 0, 0, 1), (1, 1): (-1, 0, 0, 0),
        (2, 2): (-1, 0, 0, 0), (3, 3): (-1, 0, 0, 0),
        (1, 2): (0, 0, 0, 1), (2, 3): (0, 1, 0, 0),
        (3, 1): (0, 0, 1, 0), (2, 1): (0, 0, 0, -1),
        (3, 2): (0, -1, 0, 0), (1, 3): (0, 0, -1, 0),
    }
    for ia, a in enumerate(basis):
        for ib, b in enumerate(basis):
            basis_checked += 1
            if check_tuple(a, b):
                basis_ok += 1
            sign_checked += 1
            if c_components(a, b) == table[(ia, ib)]:
                sign_ok += 1
            # Opposite-order components equal the reversed-index table.
            sign_checked += 1
            if d_components(a, b) == table[(ib, ia)]:
                sign_ok += 1
    out = {
        "task": "T-11205",
        "ok": (grid == grid_ok and rnd == rnd_ok
               and mod_checked == mod_ok and basis_checked == basis_ok
               and sign_checked == sign_ok),
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "integer_random_checked": rnd,
        "integer_random_passed": rnd_ok,
        "modular_cases_checked": mod_checked,
        "modular_cases_passed": mod_ok,
        "primes_tested": len(PRIMES),
        "basis_cases_checked": basis_checked,
        "basis_cases_passed": basis_ok,
        "component_sign_checks": sign_checked,
        "component_sign_passed": sign_ok,
    }
    print("T-11205 Euler four-square / quaternion norm verifier")
    print(f"grid={grid}/{grid_ok} random={rnd}/{rnd_ok} "
          f"modular={mod_checked}/{mod_ok} basis={basis_checked}/{basis_ok} "
          f"signs={sign_checked}/{sign_ok} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
