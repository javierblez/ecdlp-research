#!/usr/bin/env python3
"""Independent verifier for Hahn Decomposition (1921) & Jordan Signed-Measure Decomposition."""

import itertools
import json
import random
import sys


def main() -> int:
    rng = random.Random(20261221)
    n_atoms = 10
    trials = 40

    for t in range(trials):
        # Generate signed measure weights on a finite measurable space of 10 atoms
        w = [rng.uniform(-5.0, 5.0) for _ in range(n_atoms)]
        if t == 0:
            w[0] = 0.0  # test non-uniqueness on null atom!
            w[1] = 0.0

        def nu(S: set[int]) -> float:
            return sum(w[i] for i in S)

        # Canonical Hahn decomposition (P, N) and alternative (P2, N2) moving zero-weight atoms
        P = {i for i in range(n_atoms) if w[i] >= 0.0}
        N = set(range(n_atoms)) - P
        P2 = {i for i in range(n_atoms) if w[i] > 0.0}
        N2 = set(range(n_atoms)) - P2

        # 1. Verify positive/negative set properties & essential uniqueness on all 2^10 subsets
        sym_diff = (P & N2) | (P2 & N)
        for mask in range(1 << n_atoms):
            E = {i for i in range(n_atoms) if (mask >> i) & 1}
            if E <= P:
                assert nu(E) >= -1e-12
            if E <= N:
                assert nu(E) <= 1e-12
            if E <= sym_diff:
                assert abs(nu(E)) < 1e-12

        # 2. Verify Jordan decomposition nu = nu+ - nu-, minimality, and total variation
        def nu_p(E: set[int]) -> float:
            return nu(E & P)

        def nu_m(E: set[int]) -> float:
            return -nu(E & N)

        def tv(E: set[int]) -> float:
            return nu_p(E) + nu_m(E)

        # Random non-singular nonnegative decomposition nu = alpha - beta via shared noise c >= 0
        noise = [rng.uniform(0.0, 2.0) for _ in range(n_atoms)]
        alpha_w = [max(w[i], 0.0) + noise[i] for i in range(n_atoms)]
        beta_w = [max(-w[i], 0.0) + noise[i] for i in range(n_atoms)]

        for mask in range(1 << n_atoms):
            E = {i for i in range(n_atoms) if (mask >> i) & 1}
            assert abs(nu(E) - (nu_p(E) - nu_m(E))) < 1e-11
            assert abs(nu(E)) <= tv(E) + 1e-11 <= tv(set(range(n_atoms))) + 1e-11
            assert nu_p(E) <= sum(alpha_w[i] for i in E) + 1e-11
            assert nu_m(E) <= sum(beta_w[i] for i in E) + 1e-11
            # Exact attainment on 2-piece partition {E & P, E & N}
            assert abs(abs(nu(E & P)) + abs(nu(E & N)) - tv(E)) < 1e-11

        # 3. Verify random multi-piece partitions satisfy sum |nu(A_i)| <= |nu|(E)
        univ = list(range(n_atoms))
        tv_univ = tv(set(univ))
        for _ in range(25):
            k = rng.randint(1, 5)
            buckets = [set() for _ in range(k)]
            for i in univ:
                buckets[rng.randrange(k)].add(i)
            part_sum = sum(abs(nu(b)) for b in buckets)
            assert part_sum <= tv_univ + 1e-11

    print(json.dumps({
        "all_checks_pass": True,
        "signed_measures_tested": trials,
        "subset_space_size": 1 << n_atoms,
        "partition_tv_bounds_checked": trials * 25,
    }))
    return 0


if __name__ == "__main__":
    sys.exit(main())
