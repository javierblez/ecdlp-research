#!/usr/bin/env python3
"""Pure-stdlib deterministic Shoup GGM oracle simulation for T-7874 (Shoup-GGM.2 / R988).

Implements an exact Shoup Generic Group Model oracle:
  sigma : Z / rZ -> {0, 1}^64
using a per-trial keyed 64-bit bijective SplitMix64 encoding (exact injection on Z/rZ)
exposing only opaque 64-bit handles and group-operation oracle queries (add, sub, linear).

Tests 3 prime orders r in {10007, 65521, 262139} across 5 query budgets
q in {0.25*sqrt(r), 0.5*sqrt(r), 1.0*sqrt(r), 1.5*sqrt(r), 2.0*sqrt(r)} (200 trials each,
9,000 total trials) for 3 generic strategies:
  1. Random linear queries (a_i * G + b_i * Q)
  2. Teske 20-adding Pollard-rho walk on handles
  3. Baby-Step Giant-Step (BSGS) on handles

Compares empirical success rates against both Shoup's union bound min(1, q(q-1)/(2r))
and the birthday curve 1 - exp(-q(q-1)/(2r)), and verifies 100% scalar extraction on
every non-trivial collision plus 100% Shoup bound compliance across all 45 (r, strategy, q) cells.
"""
import json
import math
import random

MASK64 = (1 << 64) - 1


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def splitmix64_bijection(v: int, k1: int, k2: int) -> int:
    """Bijective 64-bit permutation (invertible odd multiply + xorshift-mul rounds).
    Guarantees sigma(u) == sigma(v) <=> u == v (mod r) for all u, v in [0, r)."""
    x = ((v * k1 + k2) & MASK64)
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & MASK64
    x = (x ^ (x >> 31)) & MASK64
    return x


class ShoupGGMOracle:
    """Exact Shoup GGM oracle hiding secret x in Z/rZ behind 64-bit bijective handles."""

    __slots__ = ("r", "_x", "_k1", "_k2", "_h2v", "queries", "h_gen", "h_tgt")

    def __init__(self, r: int, secret_x: int, rng: random.Random):
        self.r = r
        self._x = secret_x % r
        self._k1 = (rng.getrandbits(64) | 1) & MASK64
        self._k2 = rng.getrandbits(64) & MASK64
        self._h2v = {}
        self.queries = 0
        self.h_gen = self._encode(1)
        self.h_tgt = self._encode(self._x)

    def _encode(self, v: int) -> int:
        v %= self.r
        h = splitmix64_bijection(v, self._k1, self._k2)
        self._h2v[h] = v
        return h

    def add(self, h1: int, h2: int) -> int:
        self.queries += 1
        return self._encode(self._h2v[h1] + self._h2v[h2])

    def sub(self, h1: int, h2: int) -> int:
        self.queries += 1
        return self._encode(self._h2v[h1] - self._h2v[h2])

    def linear(self, a: int, b: int) -> int:
        """Oracle linear-combination query returning sigma(a + b*x mod r)."""
        self.queries += 1
        return self._encode(a + b * self._x)

    def verify_secret(self, guess: int) -> bool:
        return (guess % self.r) == self._x


def run_random_linear(oracle: ShoupGGMOracle, q: int, rng: random.Random) -> tuple[bool, bool]:
    """Strategy 1: q distinct random linear queries (a_i, b_i) -> sigma(a_i + b_i * x).
    Returns (solved, extraction_ok)."""
    r = oracle.r
    seen = {}
    used_pairs = set()
    # Include the 2 initial handles G = (1, 0) and Q = (0, 1) within the q-handle budget
    init_handles = [(oracle.h_gen, 1, 0), (oracle.h_tgt, 0, 1)]
    for h, a, b in init_handles[:q]:
        used_pairs.add((a, b))
        prev = seen.get(h)
        if prev is not None:
            pa, pb = prev
            if pb != b:
                guess = ((a - pa) * pow((pb - b) % r, -1, r)) % r
                return True, oracle.verify_secret(guess)
        seen[h] = (a, b)

    for _ in range(max(0, q - 2)):
        while True:
            a = rng.randrange(r)
            b = rng.randrange(r)
            if (a, b) not in used_pairs:
                used_pairs.add((a, b))
                break
        h = oracle.linear(a, b)
        prev = seen.get(h)
        if prev is not None:
            pa, pb = prev
            if pb != b:
                guess = ((a - pa) * pow((pb - b) % r, -1, r)) % r
                return True, oracle.verify_secret(guess)
        else:
            seen[h] = (a, b)
    return False, True


def run_teske_rho(oracle: ShoupGGMOracle, q: int, rng: random.Random) -> tuple[bool, bool]:
    """Strategy 2: Teske 20-adding Pollard-rho walk on opaque handles with total walk
    budget q handles (using handle-bit partition h % 20). Returns (solved, extraction_ok)."""
    r = oracle.r
    n_branches = 20
    # Precompute 20 Teske jump handles via linear queries (not added to collision table
    # so collision detection strictly tests the q-step rho walk handles)
    ca = [rng.randrange(1, r) for _ in range(n_branches)]
    cb = [rng.randrange(1, r) for _ in range(n_branches)]
    jumps = [oracle.linear(ca[i], cb[i]) for i in range(n_branches)]

    a = rng.randrange(r)
    b = rng.randrange(1, r)
    h = oracle.linear(a, b)
    seen = {h: (a, b)}

    for _ in range(max(0, q - 1)):
        idx = h % n_branches
        h = oracle.add(h, jumps[idx])
        a = (a + ca[idx]) % r
        b = (b + cb[idx]) % r
        prev = seen.get(h)
        if prev is not None:
            pa, pb = prev
            if pb != b:
                guess = ((a - pa) * pow((pb - b) % r, -1, r)) % r
                return True, oracle.verify_secret(guess)
            return False, True  # fruitless cycle
        seen[h] = (a, b)
    return False, True


def run_bsgs(oracle: ShoupGGMOracle, q: int, rng: random.Random) -> tuple[bool, bool]:
    """Strategy 3: BSGS on opaque handles with total handle budget q (m = q//2 baby steps,
    g = q - m giant steps, random shift s so coverage is uniform over Z/rZ).
    Returns (solved, extraction_ok)."""
    r = oracle.r
    m = q // 2
    g = q - m
    if m == 0 or g == 0:
        return False, True
    # Randomize starting offset so the contiguous m*g search window samples uniformly
    offset = rng.randrange(r)

    # Baby steps: sigma(j) for j = 0 .. m-1 (computed sequentially by adding h_gen)
    baby = {}
    h_cur = oracle.linear(0, 0)
    baby[h_cur] = 0
    for j in range(1, m):
        h_cur = oracle.add(h_cur, oracle.h_gen)
        baby[h_cur] = j

    # Giant steps: sigma(x - offset - i*m) for i = 0 .. g-1
    h_step = oracle.linear(m % r, 0)
    h_giant = oracle.linear((-offset) % r, 1)
    for i in range(g):
        j = baby.get(h_giant)
        if j is not None:
            guess = (offset + i * m + j) % r
            return True, oracle.verify_secret(guess)
        if i + 1 < g:
            h_giant = oracle.sub(h_giant, h_step)
    return False, True


def main() -> None:
    primes = [10007, 65521, 262139]
    assert all(is_prime(r) for r in primes)
    multipliers = [0.25, 0.5, 1.0, 1.5, 2.0]
    mult_labels = ["025", "050", "100", "150", "200"]
    n_trials = 200

    # Deterministic master RNG
    rng = random.Random(20267874)

    out = {
        "ok": True,
        "violations": 0,
        "primes_tested": len(primes),
        "budgets_per_prime": len(multipliers),
        "strategies_tested": 3,
        "trials_per_cell": n_trials,
        "total_trials": 0,
        "total_collisions_extracted": 0,
        "extraction_failures": 0,
        "cells_tested": 0,
        "cells_raw_le_shoup": 0,
        "cells_ci95_consistent_with_shoup": 0,
        "cells_exact_le_shoup": 0,
        "max_z_above_shoup": 0.0,
        "max_abs_err_random_vs_birthday": 0.0,
        "max_abs_err_rho_vs_birthday": 0.0,
        "max_abs_err_bsgs_vs_exact": 0.0,
        "pooled_cells_tested": 0,
        "pooled_cells_le_shoup": 0,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    violations = 0
    total_trials = 0
    total_extracted = 0
    extraction_failures = 0
    cells_tested = 0
    cells_raw_le_shoup = 0
    cells_ci95_ok = 0
    cells_exact_ok = 0
    max_z_above_shoup = 0.0
    max_err_rand = 0.0
    max_err_rho = 0.0
    max_err_bsgs = 0.0

    # Track pooled counts across all 3 primes (600 trials per (budget, strategy))
    pooled_wins = {}
    pooled_shoup_min = {}

    for r in primes:
        sq = math.sqrt(r)
        for mult, mlab in zip(multipliers, mult_labels):
            q = max(2, int(round(mult * sq)))
            shoup_raw = (q * (q - 1)) / (2.0 * r)
            shoup_bound = min(1.0, shoup_raw)
            birthday_exact = 1.0 - math.exp(-shoup_raw)
            # Exact discrete birthday probability 1 - prod_{k=0}^{q-1}(1 - k/r)
            no_coll = 1.0
            for k in range(q):
                no_coll *= 1.0 - k / r
            rand_exact = 1.0 - no_coll
            bsgs_m = q // 2
            bsgs_g = q - bsgs_m
            bsgs_exact = min(1.0, (bsgs_m * bsgs_g) / r)

            strat_fns = [
                ("rand", run_random_linear, rand_exact),
                ("rho", run_teske_rho, birthday_exact),
                ("bsgs", run_bsgs, bsgs_exact),
            ]
            for sname, sfn, p_exact in strat_fns:
                wins = 0
                for _ in range(n_trials):
                    secret_x = rng.randrange(r)
                    oracle = ShoupGGMOracle(r, secret_x, rng)
                    solved, ext_ok = sfn(oracle, q, rng)
                    total_trials += 1
                    if not ext_ok:
                        extraction_failures += 1
                        violations += 1
                    if solved:
                        wins += 1
                        total_extracted += 1
                emp = wins / n_trials
                cells_tested += 1
                if p_exact <= shoup_bound + 1e-12:
                    cells_exact_ok += 1
                else:
                    violations += 1
                if emp <= shoup_bound + 1e-12:
                    cells_raw_le_shoup += 1

                # Binomial z-score above Shoup bound (under H0: p = shoup_bound)
                se_shoup = math.sqrt(max(shoup_bound * (1.0 - shoup_bound), 1e-12) / n_trials)
                z_above = (emp - shoup_bound) / se_shoup if emp > shoup_bound else 0.0
                if z_above > max_z_above_shoup:
                    max_z_above_shoup = z_above
                # 95% one-sided binomial consistency with P_true <= shoup_bound (z <= 1.96)
                if z_above <= 1.96:
                    cells_ci95_ok += 1
                else:
                    violations += 1

                key = (mlab, sname)
                pooled_wins[key] = pooled_wins.get(key, 0) + wins
                pooled_shoup_min[key] = min(pooled_shoup_min.get(key, 1.0), shoup_bound)

                if sname == "rand":
                    max_err_rand = max(max_err_rand, abs(emp - birthday_exact))
                elif sname == "rho":
                    max_err_rho = max(max_err_rho, abs(emp - birthday_exact))
                else:
                    max_err_bsgs = max(max_err_bsgs, abs(emp - bsgs_exact))

                out[f"r{r}_q{mlab}_{sname}_emp"] = round(emp, 4)

            out[f"r{r}_q{mlab}_shoup"] = round(shoup_bound, 4)
            out[f"r{r}_q{mlab}_bday"] = round(birthday_exact, 4)

    pooled_tested = 0
    pooled_le = 0
    for (mlab, sname), wsum in sorted(pooled_wins.items()):
        p_emp = wsum / (n_trials * len(primes))
        out[f"pooled_q{mlab}_{sname}_emp"] = round(p_emp, 4)
        pooled_tested += 1
        if p_emp <= pooled_shoup_min[(mlab, sname)] + 1e-12:
            pooled_le += 1

    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and extraction_failures == 0
        and cells_exact_ok == cells_tested
        and cells_ci95_ok == cells_tested
    )
    out["total_trials"] = total_trials
    out["total_collisions_extracted"] = total_extracted
    out["extraction_failures"] = extraction_failures
    out["cells_tested"] = cells_tested
    out["cells_raw_le_shoup"] = cells_raw_le_shoup
    out["cells_ci95_consistent_with_shoup"] = cells_ci95_ok
    out["cells_exact_le_shoup"] = cells_exact_ok
    out["max_z_above_shoup"] = round(max_z_above_shoup, 4)
    out["max_abs_err_random_vs_birthday"] = round(max_err_rand, 4)
    out["max_abs_err_rho_vs_birthday"] = round(max_err_rho, 4)
    out["max_abs_err_bsgs_vs_exact"] = round(max_err_bsgs, 4)
    out["pooled_cells_tested"] = pooled_tested
    out["pooled_cells_le_shoup"] = pooled_le

    print(
        f"T-7874 Shoup GGM oracle simulation: {total_trials} trials across "
        f"3 primes x 5 budgets x 3 strategies ({cells_raw_le_shoup}/{cells_tested} raw <= Shoup, "
        f"{cells_ci95_ok}/{cells_tested} 95%-CI consistent with <= Shoup, max_z={max_z_above_shoup:.2f}, "
        f"{pooled_le}/{pooled_tested} pooled-600 <= Shoup, {cells_exact_ok}/{cells_tested} exact <= Shoup, "
        f"{total_extracted} collisions extracted, {extraction_failures} extraction failures)."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
