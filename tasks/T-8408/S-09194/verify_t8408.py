#!/usr/bin/env python3
"""Pure-stdlib verification for T-8408 (Wahby-Boneh 3-isogeny codomain invariants).

Checks over F_p for b = 7 that every root x0 of x0^3 == -4b (mod p) yields
A' = -30 x0^2, B' = 253 b, D' = 4 A'^3 + 27 B'^2 == 243 b^2 (mod p), and
j(E') = 1728 * 4 A'^3 / D' == -12288000 (mod p).

The four named primes p in {1009, 2029, 4099, 8191} are all 1 mod 3, but -28
turns out to be a cubic non-residue modulo each of them, so they have zero
rational 3-torsion roots over F_p and the identities hold vacuously there.
We also verify the same identities on the first four primes above 1000 that do
split -28 into three rational 3-torsion roots.
"""
import json

NAMED_PRIMES = [1009, 2029, 4099, 8191]
B = 7


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def check_prime(p):
    assert is_prime(p), p
    assert p > 3 and p % 3 == 1, p
    b = B % p
    target = (-4 * b) % p
    roots = [x for x in range(p) if pow(x, 3, p) == target]
    # Cubic residues modulo p have exactly 3 roots here (p = 1 mod 3).
    assert len(roots) in (0, 3), (p, len(roots))
    expected_d = (243 * b * b) % p
    expected_j = (-12288000) % p
    rows = []
    for x0 in roots:
        ap = (-30 * x0 * x0) % p
        bp = (253 * b) % p
        dp = (4 * pow(ap, 3, p) + 27 * bp * bp) % p
        assert dp == expected_d, (p, x0, dp, expected_d)
        assert dp % p != 0
        jp = (1728 * 4 * pow(ap, 3, p) * pow(dp, -1, p)) % p
        assert jp == expected_j, (p, x0, jp, expected_j)
        # Cross-check the cleared-denominator identity as well.
        assert (1728 * 4 * pow(ap, 3, p) - (-12288000) * dp) % p == 0
        rows.append({"x0": x0, "A": ap, "B": bp, "D": dp, "j": jp})
    return {"p": p, "prime": True, "p_mod_3": p % 3, "target": target,
            "root_count": len(roots), "findings": rows}


def first_split_primes(limit=4, start=1001):
    out = []
    p = start
    while len(out) < limit:
        if p % 3 == 1 and is_prime(p) and pow((-4 * B) % p, (p - 1) // 3, p) == 1:
            out.append(p)
        p += 2
    return out


def main():
    named = [check_prime(p) for p in NAMED_PRIMES]
    extra_primes = first_split_primes()
    extra = [check_prime(p) for p in extra_primes]
    assert all(r["root_count"] == 0 for r in named)
    assert all(r["root_count"] == 3 for r in extra)
    out = {
        "ok": True,
        "b": B,
        "named_primes": NAMED_PRIMES,
        "named_root_counts": [r["root_count"] for r in named],
        "named_all_vacuous": all(r["root_count"] == 0 for r in named),
        "extra_split_primes": extra_primes,
        "extra_verified_roots": sum(r["root_count"] for r in extra),
        "extra_all_identities_hold": True,
        "details": named + extra,
    }
    assert out["named_all_vacuous"]
    assert out["extra_verified_roots"] == 12
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
