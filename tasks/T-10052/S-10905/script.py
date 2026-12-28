#!/usr/bin/env python3
"""T-10052: subfield-lattice descent-degree census.

Pure standard-library Python.  SEED=1094.  For each of 30 random primes in
16-40 bits the script enumerates the divisor lattice d | m for
m in {1,2,3,4,6,8} and checks that the subfield count is tau(m), that the
lattice is closed under gcd (meet) and lcm (join), and that m=1 has exactly
one subfield (F_p itself), i.e. descent degree 1.

A worked explicit F_{7^4} toy constructs the field as F_7[x]/(f) for an
irreducible quartic f, enumerates all 7^4=2401 elements, and uses the
Frobenius fixed fields Fix(x -> x^(7^d)) for d | 4 to exhibit the three
subfields F_7, F_49, F_7^4 (two proper subfields).  This gives the
prime-field vs extension-field contrast.

The final stdout line is a flat JSON object containing ok:true when every
check passes.  No ECDLP algorithm or asymptotic DLP complexity claim is
made or evaluated by this script.
"""

import json
import math
import os
import random
import resource
import sys
import time

SEED = 1094
M_VALUES = (1, 2, 3, 4, 6, 8)
N_PRIMES = 30
MIN_BITS = 16
MAX_BITS = 40
TOY_P = 7
TOY_M = 4

VERBOSE = os.environ.get("T10052_VERBOSE") == "1"


def log(message):
    if VERBOSE:
        print(message, file=sys.stderr)


def divisors(n):
    """Positive divisors of n in increasing order."""
    return [d for d in range(1, n + 1) if n % d == 0]


def tau(n):
    """Number of positive divisors of n."""
    return len(divisors(n))


def is_probable_prime(n):
    """Deterministic Miller-Rabin for n < 2^40 using the first 12 primes.

    The first twelve prime bases (2 through 37) are a standard deterministic
    witness set well beyond the 40-bit range used here.  Small-prime division
    is handled first for speed and clarity.
    """
    if n < 2:
        return False
    small_bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_bases:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in small_bases:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def generate_primes(count, seed=SEED):
    """Deterministically generate `count` distinct primes in 16-40 bits."""
    rng = random.Random(seed)
    primes = []
    seen = set()
    attempts = 0
    max_attempts = 200000
    while len(primes) < count and attempts < max_attempts:
        attempts += 1
        bits = rng.randint(MIN_BITS, MAX_BITS)
        candidate = rng.getrandbits(bits)
        candidate |= (1 << (bits - 1)) | 1
        if candidate in seen:
            continue
        if is_probable_prime(candidate):
            seen.add(candidate)
            primes.append(candidate)
    if len(primes) != count:
        raise RuntimeError(
            "could only generate %d of %d primes" % (len(primes), count)
        )
    return sorted(primes)


def subfield_lattice(p, m):
    """Enumerate the subfield lattice of F_{p^m} by divisors d | m.

    Standard finite-field theorem: the subfields of F_{p^m} are exactly
    F_{p^d} for d | m.  The map d -> F_{p^d} preserves meet as gcd and join
    as lcm.  Returns a row dictionary.  Raises AssertionError on any failed
    structural check.
    """
    ds = divisors(m)
    t = len(ds)
    if t != tau(m):
        raise AssertionError("tau mismatch for m=%d" % m)
    # The p^d are distinct for distinct d (p > 1).
    sizes = [p ** d for d in ds]
    if len(set(sizes)) != t:
        raise AssertionError("subfield sizes are not distinct for m=%d" % m)
    # There is exactly one degree-one subfield, namely F_p.
    if ds.count(1) != 1:
        raise AssertionError("expected exactly one degree-one subfield")
    # Lattice closure: meet = gcd, join = lcm, and both remain divisors.
    pairs = 0
    for d in ds:
        for e in ds:
            pairs += 1
            g = math.gcd(d, e)
            l = d // g * e
            if g not in ds or l not in ds:
                raise AssertionError(
                    "lattice not closed for m=%d, d=%d, e=%d" % (m, d, e)
                )
    # The containment order on subfields is the divisibility order on
    # degrees: F_{p^d} <= F_{p^e} iff d | e.  The gcd/lcm closure below
    # verifies that this order is a lattice.  (Note that p^d | p^e is only
    # d <= e and is not the containment criterion.)
    # m=1: exactly one subfield, namely F_p itself.
    if m == 1:
        if ds != [1]:
            raise AssertionError("m=1 must have divisor [1]")
        if t != 1:
            raise AssertionError("m=1 must have tau(1)=1")
    return {
        "m": m,
        "divisors": tuple(ds),
        "tau": t,
        "descent_degree": t,
        "proper_subfields": t - 1,
        "is_prime_field": m == 1,
        "one_subfield": (m == 1),
        "lattice_pairs": pairs,
    }


# ---------------------------------------------------------------------------
# Explicit finite-field toy: F_{7^4} = F_7[x] / (f), f irreducible quartic.
# ---------------------------------------------------------------------------

def poly_eval(coeffs, x, p):
    """Evaluate a low-first coefficient list at x over F_p."""
    y = 0
    for c in reversed(coeffs):
        y = (y * x + c) % p
    return y


def poly_trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_divmod(a, b, p):
    """Polynomial division over F_p; low-first coefficient lists."""
    a = poly_trim(a)
    b = poly_trim(b)
    if not b:
        raise ZeroDivisionError("polynomial division by zero")
    db = len(b) - 1
    inv_lead = pow(b[-1], -1, p)
    q = [0] * max(0, len(a) - db)
    while len(a) >= len(b) and a:
        d = len(a) - len(b)
        coeff = (a[-1] * inv_lead) % p
        q[d] = coeff
        for i, bi in enumerate(b):
            a[d + i] = (a[d + i] - coeff * bi) % p
        a = poly_trim(a)
    return q, a


def find_irreducible_quartic(p):
    """Return a monic irreducible quartic over F_p, low-first coefficients."""
    for a0 in range(p):
        for a1 in range(p):
            for a2 in range(p):
                for a3 in range(p):
                    f = [a0, a1, a2, a3, 1]
                    # No roots in F_p.
                    if any(poly_eval(f, x, p) == 0 for x in range(p)):
                        continue
                    # No monic quadratic factor.  For a quartic with no
                    # linear factor, a factorization would have two quadratic
                    # factors, so this test is sufficient.
                    irreducible = True
                    for u in range(p):
                        for v in range(p):
                            q = [v, u, 1]
                            _, rem = poly_divmod(f, q, p)
                            if all(c == 0 for c in rem):
                                irreducible = False
                                break
                        if not irreducible:
                            break
                    if irreducible:
                        return f
    raise RuntimeError("no irreducible quartic found over F_%d" % p)


def field_add(a, b, p):
    return tuple((x + y) % p for x, y in zip(a, b))


def field_mul(a, b, p, f):
    """Multiply two degree-<4 polynomials modulo the irreducible f."""
    tmp = [0] * 7
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    tmp[i + j] = (tmp[i + j] + ai * bj) % p
    # Reduce degrees >= 4 using f(x) = 0, i.e. x^4 = -a3 x^3 - a2 x^2
    # - a1 x - a0 for f = x^4 + a3 x^3 + a2 x^2 + a1 x + a0.
    for k in range(6, 3, -1):
        coeff = tmp[k]
        if coeff:
            for j, fj in enumerate(f):
                tmp[k - 4 + j] = (tmp[k - 4 + j] - coeff * fj) % p
    return tuple(tmp[:4])


def field_pow(base, exponent, p, f):
    result = (1, 0, 0, 0)
    b = base
    e = exponent
    while e:
        if e & 1:
            result = field_mul(result, b, p, f)
        b = field_mul(b, b, p, f)
        e >>= 1
    return result


def field_inv(a, p, f):
    """Inverse in F_{p^4} via Fermat's little theorem."""
    return field_pow(a, (p ** 4) - 2, p, f)


def run_toy():
    """Explicitly build F_{7^4} and verify its Frobenius subfield lattice."""
    p = TOY_P
    m = TOY_M
    f = find_irreducible_quartic(p)
    elements = [
        (c0, c1, c2, c3)
        for c0 in range(p)
        for c1 in range(p)
        for c2 in range(p)
        for c3 in range(p)
    ]
    if len(elements) != p ** m:
        raise AssertionError("toy element count mismatch")

    one = (1, 0, 0, 0)
    zero = (0, 0, 0, 0)

    # Validate the quotient ring is actually a field: every nonzero element
    # has a multiplicative inverse.
    for x in elements:
        if x == zero:
            continue
        if field_mul(x, field_inv(x, p, f), p, f) != one:
            raise AssertionError("toy quotient ring is not a field")

    # Frobenius powers.  sigma(x) = x^p; sigma^k fixed field is
    # F_{p^gcd(k,m)}.  For d | m, Fix(sigma^d) = F_{p^d}.
    sigma = {x: field_pow(x, p, p, f) for x in elements}
    sigma2 = {x: sigma[sigma[x]] for x in elements}
    sigma4 = {x: sigma2[sigma2[x]] for x in elements}

    fixed = {
        1: frozenset(x for x in elements if sigma[x] == x),
        2: frozenset(x for x in elements if sigma2[x] == x),
        4: frozenset(x for x in elements if sigma4[x] == x),
    }

    expected_sizes = {1: p, 2: p * p, 4: p ** 4}
    for d in (1, 2, 4):
        if len(fixed[d]) != expected_sizes[d]:
            raise AssertionError(
                "fixed field size mismatch for d=%d: %d != %d"
                % (d, len(fixed[d]), expected_sizes[d])
            )

    # The degree-one fixed field is exactly the prime field (constant tuples).
    prime_field = frozenset((c, 0, 0, 0) for c in range(p))
    if fixed[1] != prime_field:
        raise AssertionError("Fix(sigma) is not F_p")
    # Nested chain and distinctness.
    if not (fixed[1] <= fixed[2] <= fixed[4]):
        raise AssertionError("Frobenius fixed fields are not nested")
    if len({fixed[1], fixed[2], fixed[4]}) != 3:
        raise AssertionError("expected three distinct subfields in F_{p^4}")

    # The divisor lattice of 4 is {1,2,4}; verify meet/join via set
    # intersections and containment.  For a chain, join is the larger field.
    degrees = (1, 2, 4)
    for d in degrees:
        for e in degrees:
            g = math.gcd(d, e)
            l = d // g * e
            inter = fixed[d] & fixed[e]
            if inter != fixed[g]:
                raise AssertionError(
                    "intersection is not F_{p^gcd} for d=%d,e=%d" % (d, e)
                )
            if not (fixed[d] <= fixed[l] and fixed[e] <= fixed[l]):
                raise AssertionError(
                    "join does not contain both fields for d=%d,e=%d" % (d, e)
                )

    # Closure checks for the proper subfields (the top field is all elements).
    for d in (1, 2):
        F = fixed[d]
        for a in F:
            for b in F:
                if field_add(a, b, p) not in F:
                    raise AssertionError("fixed field not closed under addition")
                if field_mul(a, b, p, f) not in F:
                    raise AssertionError("fixed field not closed under multiplication")

    tau4 = len(degrees)
    if tau4 != tau(4):
        raise AssertionError("toy tau(4) mismatch")
    if len(fixed) != tau4:
        raise AssertionError("toy subfield count does not equal tau(4)")

    return {
        "p": p,
        "m": m,
        "f": tuple(f),
        "elements": len(elements),
        "divisors": tuple(degrees),
        "tau": tau4,
        "descent_degree": tau4,
        "proper_subfields": tau4 - 1,
        "fixed_field_sizes": tuple(len(fixed[d]) for d in degrees),
        "fixed_field_degrees": tuple(degrees),
        "prime_field_size": len(fixed[1]),
        "intermediate_field_size": len(fixed[2]),
        "top_field_size": len(fixed[4]),
        "nested": True,
        "distinct": True,
        "ok": True,
    }


def main():
    started = time.perf_counter()
    failures = []

    def check(condition, message):
        if not condition:
            failures.append(message)

    primes = generate_primes(N_PRIMES, SEED)
    check(len(primes) == N_PRIMES, "fewer than N_PRIMES primes generated")
    check(len(set(primes)) == N_PRIMES, "prime generation is not distinct")
    check(
        all(MIN_BITS <= x.bit_length() <= MAX_BITS for x in primes),
        "prime bit length outside 16-40",
    )

    rows = []
    for p in primes:
        for m in M_VALUES:
            row = subfield_lattice(p, m)
            rows.append(row)
            check(row["tau"] == tau(m), "tau mismatch for p=%d m=%d" % (p, m))
            check(
                row["descent_degree"] == row["tau"],
                "descent degree != tau for p=%d m=%d" % (p, m),
            )
            if m == 1:
                check(
                    row["one_subfield"] and row["divisors"] == (1,),
                    "prime-field row is not a single subfield for p=%d" % p,
                )
                check(
                    row["descent_degree"] == 1,
                    "prime-field descent degree != 1 for p=%d" % p,
                )
            else:
                check(
                    row["proper_subfields"] == row["tau"] - 1,
                    "proper subfield count mismatch for p=%d m=%d" % (p, m),
                )

    prime_rows = [r for r in rows if r["m"] == 1]
    extension_rows = [r for r in rows if r["m"] != 1]
    check(
        len(prime_rows) >= 20,
        "fewer than 20 prime-field rows",
    )
    check(
        all(r["one_subfield"] and r["descent_degree"] == 1 for r in prime_rows),
        "not all prime-field rows have exactly one subfield",
    )
    check(
        all(
            r["tau"] == tau(r["m"])
            and r["descent_degree"] == tau(r["m"])
            for r in extension_rows
        ),
        "not all extension-field rows match tau(m)",
    )

    toy = run_toy()
    check(toy["tau"] == 3, "toy subfield count is not 3")
    check(toy["descent_degree"] == 3, "toy descent degree is not 3")
    check(
        toy["fixed_field_sizes"] == (7, 49, 2401),
        "toy fixed-field sizes are not (7,49,2401)",
    )
    check(
        toy["proper_subfields"] == 2,
        "toy proper subfield count is not 2",
    )

    elapsed = time.perf_counter() - started
    try:
        peak_mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    except Exception:
        peak_mb = 0.0

    ok = not failures
    result = {
        "ok": ok,
        "task": "T-10052",
        "seed": SEED,
        "evidence": "experimental",
        "prime_count": len(primes),
        "distinct_prime_count": len(set(primes)),
        "min_prime_bits": min(x.bit_length() for x in primes),
        "max_prime_bits": max(x.bit_length() for x in primes),
        "m_values": "1,2,3,4,6,8",
        "rows_total": len(rows),
        "prime_field_rows": len(prime_rows),
        "prime_field_rows_one_subfield": sum(
            1 for r in prime_rows if r["one_subfield"]
        ),
        "prime_field_rows_ok": all(
            r["one_subfield"] and r["descent_degree"] == 1
            for r in prime_rows
        ),
        "extension_rows": len(extension_rows),
        "extension_rows_tau_match": sum(
            1
            for r in extension_rows
            if r["tau"] == tau(r["m"])
            and r["descent_degree"] == tau(r["m"])
        ),
        "extension_rows_ok": all(
            r["tau"] == tau(r["m"])
            and r["descent_degree"] == tau(r["m"])
            for r in extension_rows
        ),
        "all_prime_rows_descent_degree_1": all(
            r["one_subfield"] and r["descent_degree"] == 1
            for r in prime_rows
        ),
        "all_extension_rows_tau_match": all(
            r["tau"] == tau(r["m"])
            and r["descent_degree"] == tau(r["m"])
            for r in extension_rows
        ),
        "toy_p": toy["p"],
        "toy_m": toy["m"],
        "toy_divisor_string": "1,2,4",
        "toy_tau": toy["tau"],
        "toy_subfield_count": toy["tau"],
        "toy_descent_degree": toy["descent_degree"],
        "toy_proper_subfield_count": toy["proper_subfields"],
        "toy_fixed_field_sizes": "7,49,2401",
        "toy_fixed_field_degrees": "1,2,4",
        "toy_nested_chain": True,
        "toy_distinct_subfields": True,
        "toy_ok": toy["ok"],
        "runtime_s": round(elapsed, 6),
        "peak_mb": round(peak_mb, 3),
        "no_sub_square_root_dlp_claim": True,
    }

    if failures:
        result["ok"] = False
        result["failure_count"] = len(failures)
        # Keep the final object flat: encode failure text in one scalar.
        result["failure_summary"] = "; ".join(failures[:5])

    # The final stdout line is the flat JSON object.  Human-readable details
    # go to stderr only when T10052_VERBOSE=1, so stdout stays clean.
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    if failures:
        for message in failures[:20]:
            print("FAIL: " + message, file=sys.stderr)
        sys.stderr.flush()
        sys.exit(1)


if __name__ == "__main__":
    main()
