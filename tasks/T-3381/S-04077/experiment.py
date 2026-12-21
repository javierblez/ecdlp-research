"""Fresh additive Cayley-walk experiment for ECDLP task T-3381.

Each step table is held fixed for 100 walks. A fresh keyed SplitMix64 state
hash and a fresh starting point are drawn for every walk. Brent recovers the
exact tail and cycle; T is mu + lam, not Brent's number of evaluations.
"""

import json
import math
import sys
import time

MASK = (1 << 64) - 1
GAMMA = 0x9E3779B97F4A7C15
MUL1 = 0xBF58476D1CE4E5B9
MUL2 = 0x94D049BB133111EB
SEED = 0xEC0D1F20261221
PRIMES = (65537, 262139, 1048573)
STEP_COUNTS = (4, 8, 16, 32, 64)
TABLES = 20
STARTS_PER_TABLE = 100
BOOTSTRAPS = 1000
RANDOM_MAP_LIMIT = math.sqrt(math.pi / 2.0)


def mix64(value):
    z = (value + GAMMA) & MASK
    z = ((z ^ (z >> 30)) * MUL1) & MASK
    z = ((z ^ (z >> 27)) * MUL2) & MASK
    return z ^ (z >> 31)


class SplitMix64:
    __slots__ = ("state",)

    def __init__(self, seed):
        self.state = seed & MASK

    def next(self):
        self.state = (self.state + GAMMA) & MASK
        z = self.state
        z = ((z ^ (z >> 30)) * MUL1) & MASK
        z = ((z ^ (z >> 27)) * MUL2) & MASK
        return z ^ (z >> 31)


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for divisor in range(3, math.isqrt(n) + 1, 2):
        if n % divisor == 0:
            return False
    return True


def make_step(prime, steps, salt):
    """The bit mask is exact z % m because every requested m is a power of 2."""
    index_mask = len(steps) - 1

    def step(x):
        z = ((x ^ salt) + GAMMA) & MASK
        z = ((z ^ (z >> 30)) * MUL1) & MASK
        z = ((z ^ (z >> 27)) * MUL2) & MASK
        z ^= z >> 31
        y = x + steps[z & index_mask]
        return y - prime if y >= prime else y

    return step


def brent_tail_cycle(start, step):
    power = lam = 1
    tortoise = start
    hare = step(start)
    while tortoise != hare:
        if power == lam:
            tortoise = hare
            power <<= 1
            lam = 0
        hare = step(hare)
        lam += 1

    tortoise = hare = start
    for _ in range(lam):
        hare = step(hare)
    mu = 0
    while tortoise != hare:
        tortoise = step(tortoise)
        hare = step(hare)
        mu += 1
    return mu, lam


def visited_tail_cycle(start, step):
    seen = {}
    x = start
    t = 0
    while x not in seen:
        seen[x] = t
        x = step(x)
        t += 1
    mu = seen[x]
    return mu, t - mu


def percentile(sorted_values, quantile):
    position = (len(sorted_values) - 1) * quantile
    low = int(position)
    high = min(low + 1, len(sorted_values) - 1)
    weight = position - low
    return sorted_values[low] * (1.0 - weight) + sorted_values[high] * weight


def interval(values):
    values = sorted(values)
    return [percentile(values, 0.025), percentile(values, 0.975)]


def rounded(value):
    if isinstance(value, list):
        return [round(x, 6) for x in value]
    return round(value, 6)


def threshold_status(ci, low, high):
    if ci[0] >= low and ci[1] <= high:
        return "supports"
    if ci[1] < low or ci[0] > high:
        return "refutes"
    return "inconclusive"


def main():
    started = time.perf_counter()
    assert all(is_prime(p) for p in PRIMES)
    assert all(m > 1 and (m & (m - 1)) == 0 for m in STEP_COUNTS)

    cluster_sums = {}
    self_checks = 0
    validated_step_tables = 0
    for prime in PRIMES:
        for m in STEP_COUNTS:
            rng = SplitMix64(mix64(SEED ^ (prime << 16) ^ m))
            clusters = []
            for _table in range(TABLES):
                selected = set()
                while len(selected) < m:
                    selected.add(1 + rng.next() % (prime - 1))
                steps = tuple(sorted(selected))
                assert len(steps) == m
                validated_step_tables += 1

                starts = set()
                sum_t = sum_mu = sum_lam = 0
                while len(starts) < STARTS_PER_TABLE:
                    start = rng.next() % prime
                    if start in starts:
                        continue
                    starts.add(start)
                    salt = rng.next()
                    step = make_step(prime, steps, salt)
                    mu, lam = brent_tail_cycle(start, step)
                    assert lam >= 1 and 0 <= mu and mu + lam <= prime
                    if len(starts) == 1:
                        assert (mu, lam) == visited_tail_cycle(start, step)
                        self_checks += 1
                    sum_t += mu + lam
                    sum_mu += mu
                    sum_lam += lam
                assert sum_t == sum_mu + sum_lam
                clusters.append((sum_t, sum_mu, sum_lam))
            cluster_sums[(prime, m)] = clusters

    rows = []
    boot_by_cell = {}
    raw_means = {}
    for prime in PRIMES:
        root = math.sqrt(prime)
        for m in STEP_COUNTS:
            clusters = cluster_sums[(prime, m)]
            scale = TABLES * STARTS_PER_TABLE * root
            totals = tuple(sum(row[j] for row in clusters) for j in range(3))
            means = [value / scale for value in totals]
            raw_means[(prime, m)] = means
            assert abs(means[0] - means[1] - means[2]) < 1e-10

            boot_rng = SplitMix64(mix64(SEED ^ 0xB00757A9 ^ (prime << 16) ^ m))
            boot = [[], [], []]
            for _ in range(BOOTSTRAPS):
                sums = [0, 0, 0]
                for _ in range(TABLES):
                    row = clusters[boot_rng.next() % TABLES]
                    sums[0] += row[0]
                    sums[1] += row[1]
                    sums[2] += row[2]
                for j in range(3):
                    boot[j].append(sums[j] / scale)
            cis = [interval(values) for values in boot]
            boot_by_cell[(prime, m)] = boot
            rows.append({
                "r": prime,
                "m": m,
                "T": rounded(means[0]),
                "T_ci": rounded(cis[0]),
                "mu": rounded(means[1]),
                "mu_ci": rounded(cis[1]),
                "lambda": rounded(means[2]),
                "lambda_ci": rounded(cis[2]),
                "within5": threshold_status(cis[0], 0.95 * RANDOM_MAP_LIMIT, 1.05 * RANDOM_MAP_LIMIT),
            })

    pooled = {}
    pooled_boot = {}
    for m in STEP_COUNTS:
        pooled_means = [sum(raw_means[(prime, m)][j] for prime in PRIMES) / len(PRIMES)
                        for j in range(3)]
        pooled_samples = [
            [sum(boot_by_cell[(prime, m)][j][b] for prime in PRIMES) / len(PRIMES)
             for b in range(BOOTSTRAPS)]
            for j in range(3)
        ]
        pooled_boot[m] = pooled_samples
        pooled[m] = {
            "T": rounded(pooled_means[0]),
            "T_ci": rounded(interval(pooled_samples[0])),
            "mu": rounded(pooled_means[1]),
            "mu_ci": rounded(interval(pooled_samples[1])),
            "lambda": rounded(pooled_means[2]),
            "lambda_ci": rounded(interval(pooled_samples[2])),
        }

    d_samples = [
        (pooled_boot[4][2][b] - pooled_boot[64][2][b])
        - (pooled_boot[4][1][b] - pooled_boot[64][1][b])
        for b in range(BOOTSTRAPS)
    ]
    d_mean = (sum(raw_means[(prime, 4)][2] - raw_means[(prime, 64)][2]
                  - raw_means[(prime, 4)][1] + raw_means[(prime, 64)][1]
                  for prime in PRIMES) / len(PRIMES))
    d_ci = interval(d_samples)

    near_5 = {}
    for m in (32, 64):
        ci = pooled[m]["T_ci"]
        near_5[str(m)] = threshold_status(ci, 0.95 * RANDOM_MAP_LIMIT, 1.05 * RANDOM_MAP_LIMIT)
    m4_ci = pooled[4]["T_ci"]
    if m4_ci[0] > 1.15 * RANDOM_MAP_LIMIT:
        m4_status = "supports"
    elif m4_ci[1] <= 1.15 * RANDOM_MAP_LIMIT:
        m4_status = "refutes"
    else:
        m4_status = "inconclusive"
    if d_ci[0] > 0:
        d_status = "supports"
    elif d_ci[1] <= 0:
        d_status = "refutes"
    else:
        d_status = "inconclusive"
    parts = [near_5["32"], near_5["64"], m4_status, d_status]
    verdict = "supports" if all(x == "supports" for x in parts) else ("refutes" if "refutes" in parts else "inconclusive")

    m64_by_prime = {str(prime): next(row["T"] for row in rows if row["r"] == prime and row["m"] == 64)
                    for prime in PRIMES}
    result = {
        "ok": True,
        "task": "T-3381",
        "method": "20 independent fixed unique tables per cell; 100 distinct starts and fresh keyed SplitMix64 hashes per walk; Brent exact mu,lambda; bootstrap tables",
        "primes": PRIMES,
        "prime_certified": True,
        "m": STEP_COUNTS,
        "seed": hex(SEED),
        "walks_per_cell": TABLES * STARTS_PER_TABLE,
        "tables_per_cell": TABLES,
        "bootstrap_replicates": BOOTSTRAPS,
        "self_checks": self_checks,
        "validated_step_tables": validated_step_tables,
        "random_map_limit": rounded(RANDOM_MAP_LIMIT),
        "rows": rows,
        "pooled_equal_prime_weight": {str(m): pooled[m] for m in STEP_COUNTS},
        "primary": {
            "m32_within_5pct": near_5["32"],
            "m64_within_5pct": near_5["64"],
            "m4_above_15pct": m4_status,
            "cycle_minus_tail_contrast_D": rounded(d_mean),
            "D_ci": rounded(d_ci),
            "D_positive": d_status,
            "verdict": verdict,
        },
        "heterogeneity_m64_T": m64_by_prime,
        "scope": "Synthetic additive Cayley walks on Z/rZ at primes near 2^16, 2^18 and 2^20 only (no 2^24 cell); T=mu+lambda is exact first-repeat time, not Brent detection evaluations.",
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), ensure_ascii=True))
    print("runtime_s=" + str(rounded(time.perf_counter() - started)), file=sys.stderr)


if __name__ == "__main__":
    main()
