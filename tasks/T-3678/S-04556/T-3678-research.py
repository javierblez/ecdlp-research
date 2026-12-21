"""Clean-room split-2-torsion and 3-torsion experiment (T-3678)."""

import argparse
import hashlib
import json
import math
import random
import statistics
import time


def primes_up_to(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = b"\x00\x00"
    for q in range(2, math.isqrt(n) + 1):
        if sieve[q]:
            sieve[q * q::q] = b"\x00" * (((n - q * q) // q) + 1)
    return [q for q, flag in enumerate(sieve) if flag]


def is_prime_32(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 7, 61):  # Deterministic for n < 2^32.
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def make_primes(bits, count):
    rng = random.Random(20261221 + 1009 * bits)
    result = []
    seen = set()
    while len(result) < count:
        n = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        if n not in seen and is_prime_32(n):
            result.append(n)
            seen.add(n)
    return result


def root_floor(n, k):
    lo, hi = 0, 1 << (((n.bit_length() + k - 1) // k) + 1)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid
    return lo


def point_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        numerator = (3 * x1 * x1 + a) % p
        denominator = (2 * y1) % p
    else:
        numerator = (y2 - y1) % p
        denominator = (x2 - x1) % p
    slope = numerator * pow(denominator, p - 2, p) % p
    x3 = (slope * slope - x1 - x2) % p
    y3 = (slope * (x1 - x3) - y1) % p
    return x3, y3


def point_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def point_mul(n, P, a, p):
    out = None
    while n:
        if n & 1:
            out = point_add(out, P, a, p)
        P = point_add(P, P, a, p)
        n >>= 1
    return out


def sqrt_context(p):
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    return q, s, pow(z, q, p)


def sqrt_mod(n, p, ctx):
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s, c = ctx
    x = pow(n, (q + 1) // 2, p)
    t = pow(n, q, p)
    m = s
    while t != 1:
        i, v = 1, t * t % p
        while v != 1:
            v = v * v % p
            i += 1
        if i >= m:
            raise ArithmeticError("Tonelli-Shanks did not converge")
        b = pow(c, 1 << (m - i - 1), p)
        x = x * b % p
        t = t * b * b % p
        c = b * b % p
        m = i
    return x


def random_point(a, b, p, rng, ctx):
    for _ in range(1000):
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        if rhs and pow(rhs, (p - 1) // 2, p) != 1:
            continue
        # A zero-y x gives one point, while any other accepted x gives two.
        # Halving acceptance of zero-y x makes every affine point equiprobable.
        if rhs == 0 and rng.randrange(2) == 0:
            continue
        y = sqrt_mod(rhs, p, ctx)
        if rng.randrange(2):
            y = (-y) % p
        P = (x, y)
        assert (y * y - x * x * x - a * x - b) % p == 0
        return P
    raise RuntimeError("Point sampling failed")


def candidate_multiple_of_four(P, a, p, lower, upper):
    """Find one N in the Hasse interval, 4|N, with [N]P = O."""
    lo = (lower + 3) // 4
    hi = upper // 4
    width = hi - lo
    step = math.isqrt(width) + 1
    T = point_mul(4, P, a, p)
    if T is None:
        return 4 * lo
    babies = {}
    R = None
    for j in range(step):
        babies.setdefault(R, j)
        R = point_add(R, T, a, p)
    giant = point_neg(point_mul(lo, T, a, p), p)
    neg_stride = point_neg(point_mul(step, T, a, p), p)
    for i in range(width // step + 2):
        j = babies.get(giant)
        if j is not None:
            M = lo + i * step + j
            if M <= hi:
                N = 4 * M
                assert point_mul(N, P, a, p) is None
                return N
        giant = point_add(giant, neg_stride, a, p)
    raise ArithmeticError("No Hasse-interval order candidate")


def distinct_prime_factors(n, small_primes):
    out = []
    for q in small_primes:
        if q * q > n:
            break
        if n % q == 0:
            out.append(q)
            while n % q == 0:
                n //= q
    if n > 1:
        out.append(n)
    return out


def exact_point_order(P, candidate, a, p, small_primes):
    order = candidate
    for q in distinct_prime_factors(candidate, small_primes):
        while order % q == 0 and point_mul(order // q, P, a, p) is None:
            order //= q
    assert point_mul(order, P, a, p) is None
    for q in distinct_prime_factors(order, small_primes):
        assert point_mul(order // q, P, a, p) is not None
    return order


def exact_group_order(a, b, p, rng, ctx, small_primes):
    s = math.isqrt(4 * p)
    lower, upper = p + 1 - s, p + 1 + s
    width = upper - lower
    for _ in range(20):
        P = random_point(a, b, p, rng, ctx)
        Q = random_point(a, b, p, rng, ctx)
        nP = candidate_multiple_of_four(P, a, p, lower, upper)
        nQ = candidate_multiple_of_four(Q, a, p, lower, upper)
        oP = exact_point_order(P, nP, a, p, small_primes)
        oQ = exact_point_order(Q, nQ, a, p, small_primes)
        L = math.lcm(oP, oQ)
        if L <= width:
            continue
        N = ((lower + L - 1) // L) * L
        if N > upper:
            raise ArithmeticError("No common Hasse candidate")
        assert N % 4 == 0
        assert point_mul(N, P, a, p) is None
        assert point_mul(N, Q, a, p) is None
        return N, oP, oQ
    raise ArithmeticError("No two-point Hasse certificate")


def split_curve(p, rng):
    while True:
        e1, e2 = rng.randrange(p), rng.randrange(p)
        e3 = (-e1 - e2) % p
        roots = (e1, e2, e3)
        if len(set(roots)) != 3:
            continue
        a = (e1 * e2 + e1 * e3 + e2 * e3) % p
        b = (-e1 * e2 * e3) % p
        assert (4 * a * a * a + 27 * b * b) % p != 0
        return a, b


def segmented_lpf(lower, upper, small_primes):
    values = list(range(lower, upper + 1))
    largest = [1] * len(values)
    for q in small_primes:
        if q * q > upper:
            break
        first = ((lower + q - 1) // q) * q
        for n in range(first, upper + 1, q):
            i = n - lower
            if values[i] % q:
                continue
            largest[i] = q
            while values[i] % q == 0:
                values[i] //= q
    for i, rem in enumerate(values):
        if rem > largest[i]:
            largest[i] = rem
    return largest


def largest_prime_factor(n, small_primes):
    largest = 1
    for q in small_primes:
        if q * q > n:
            break
        if n % q == 0:
            largest = q
            while n % q == 0:
                n //= q
    return max(largest, n)


def v2(n):
    return (n & -n).bit_length() - 1


def run(primes_per_size=20, curves_per_prime=200):
    started = time.monotonic()
    prime_groups = {bits: make_primes(bits, primes_per_size) for bits in (24, 28)}
    rng = random.Random(3678_20261221)
    small_primes = primes_up_to(1 << 14)
    prime_certificates = {}
    for p in prime_groups[24] + prime_groups[28]:
        divisors = [q for q in small_primes if q * q <= p]
        assert all(p % q for q in divisors), f"Composite modulus: {p}"
        prime_certificates[str(p)] = {"limit": math.isqrt(p), "tested": len(divisors)}
    counts = [0, 0, 0]
    reference = [0.0, 0.0, 0.0]
    selection = {24: [], 28: []}
    selection_attempts = {24: [], 28: []}
    mod3_attempts = {1: 0, 2: 0}
    mod3_selected = {1: 0, 2: 0}
    v2_hist = {}
    minimum_margin = None
    maximum_attempts = 0
    certificates = 0
    order_computations = 0
    certificate_digest = hashlib.sha256()
    for bits, primes in prime_groups.items():
        for index, p in enumerate(primes):
            ctx = sqrt_context(p)
            s = math.isqrt(4 * p)
            lower, upper = p + 1 - s, p + 1 + s
            scaled_lo = (lower + 11) // 12
            scaled_hi = upper // 12
            thresholds = (math.isqrt(p), root_floor(p * p, 5), root_floor(p, 3))
            lpf_ref = segmented_lpf(scaled_lo, scaled_hi, small_primes)
            for u, B in enumerate(thresholds):
                reference[u] += sum(x <= B for x in lpf_ref) / len(lpf_ref)
            attempts = 0
            accepted = 0
            while accepted < curves_per_prime:
                a, b = split_curve(p, rng)
                attempts += 1
                order_computations += 1
                N, oP, oQ = exact_group_order(a, b, p, rng, ctx, small_primes)
                if N % 3 != 0:
                    continue
                accepted += 1
                certificates += 1
                assert lower <= N <= upper and N % 12 == 0
                certificate_digest.update(f"{p},{a},{b},{N},{oP},{oQ}\n".encode("ascii"))
                margin = math.lcm(oP, oQ) - (upper - lower)
                minimum_margin = margin if minimum_margin is None else min(minimum_margin, margin)
                factor = largest_prime_factor(N, small_primes)
                for u, B in enumerate(thresholds):
                    counts[u] += factor <= B
                v = v2(N)
                v2_hist[v] = v2_hist.get(v, 0) + 1
            selection[bits].append(curves_per_prime / attempts)
            selection_attempts[bits].append(attempts)
            maximum_attempts = max(maximum_attempts, attempts)
            mod3_attempts[p % 3] += attempts
            mod3_selected[p % 3] += curves_per_prime
            print(f"{bits} {index + 1}/{len(primes)} p={p} accepted={curves_per_prime} attempts={attempts} elapsed={time.monotonic()-started:.1f}s", flush=True)
    n = 2 * primes_per_size * curves_per_prime
    reference = [x / (2 * primes_per_size) for x in reference]
    z = [(counts[i] - n * reference[i]) / math.sqrt(n * reference[i] * (1 - reference[i])) for i in range(3)]
    verdict = "supports" if all(-2 <= x <= 3 for x in z) and counts[2] / (473 * n / 8000) >= 1.30 else ("refutes" if any(x <= -3 for x in z) else "inconclusive")
    result = {
        "ok": True,
        "task": "T-3678",
        "no_sub_sqrt_claim": True,
        "primes": 2 * primes_per_size,
        "prime_certificates": prime_certificates,
        "curves": n,
        "certificates": certificates,
        "order_computations": order_computations,
        "certificate_sha256": certificate_digest.hexdigest(),
        "counts": dict(zip(("2.0", "2.5", "3.0"), counts)),
        "P12": dict(zip(("2.0", "2.5", "3.0"), reference)),
        "z": dict(zip(("2.0", "2.5", "3.0"), z)),
        "gains_vs_S04309": dict(zip(("2.0", "2.5", "3.0"), [counts[i] * 8000 / (n * base) for i, base in enumerate((2589, 1167, 473))])),
        "selection_median": {str(bits): statistics.median(rates) for bits, rates in selection.items()},
        "selection_rates": {str(bits): rates for bits, rates in selection.items()},
        "selection_attempts": {str(bits): tries for bits, tries in selection_attempts.items()},
        "selection_by_r_mod3": {str(k): {"accepted": mod3_selected[k], "attempts": mod3_attempts[k], "rate": (mod3_selected[k] / mod3_attempts[k] if mod3_attempts[k] else None)} for k in (1, 2)},
        "primes_by_size": {str(bits): primes for bits, primes in prime_groups.items()},
        "v2_hist": {str(k): v for k, v in sorted(v2_hist.items())},
        "minimum_lcm_margin": minimum_margin,
        "max_split_curves_tested_per_prime": maximum_attempts,
        "verdict": verdict,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--primes-per-size", type=int, default=20)
    parser.add_argument("--curves-per-prime", type=int, default=200)
    opts = parser.parse_args()
    run(opts.primes_per_size, opts.curves_per_prime)
