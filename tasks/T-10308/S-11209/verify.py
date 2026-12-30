"""ECDLP T-10308 Python verifier.

Verifies two statements on the concrete instance p = 2^24 - 3 and on at
least 100 pseudo-Mersenne primes p = 2^k - c:

  (1) Limb-fold Int.ModEq: for p = 2^k - c (c > 0, p > 0),
      (L + H * 2^k) % p == (L + c * H) % p   for all L, H.

  (2) G6 orbit canonical-representative wraparound: for prime p with a
      primitive cube root beta (beta^2 + beta + 1 == 0 mod p, beta != 1 mod p),
      and x != 0 mod p, the canonical reps
          x0 = x % p, x1 = (beta * x) % p, x2 = (beta^2 * x) % p
      satisfy x0 + x1 + x2 in {p, 2p}.
"""

import sys
import json


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def primitive_cube_root(p: int):
    """Return a primitive cube root of unity mod p (beta^2+beta+1=0, beta!=1),
    or None if none exists (p not congruent 1 mod 3)."""
    if p % 3 != 1:
        return None
    # p - 1 = 3 * m; a^m has order dividing 3. Search for one of order exactly 3.
    m = (p - 1) // 3
    for a in range(2, p):
        b = pow(a, m, p)
        if b != 1 and (b * b + b + 1) % p == 0:
            return b
    return None


def verify_limb_fold(p: int, k: int, c: int, trials: int = 200) -> bool:
    """Check (L + H*2^k) % p == (L + c*H) % p for random L, H."""
    two_k = pow(2, k)
    import random
    random.seed(12345)
    for _ in range(trials):
        L = random.randrange(0, 10 * p)
        H = random.randrange(0, 10 * p)
        if (L + H * two_k) % p != (L + c * H) % p:
            return False
    # Also exhaustive over small range
    for L in range(0, min(p, 50)):
        for H in range(0, min(p, 50)):
            if (L + H * two_k) % p != (L + c * H) % p:
                return False
    return True


def verify_g6_orbit(p: int, trials: int = 200) -> bool:
    """Check x0+x1+x2 in {p, 2p} for the G6 orbit of random nonzero x."""
    beta = primitive_cube_root(p)
    if beta is None:
        # No primitive cube root; statement vacuously not applicable.
        return True
    beta2 = (beta * beta) % p
    import random
    random.seed(99991)
    for _ in range(trials):
        x = random.randrange(1, p)
        x0 = x % p
        x1 = (beta * x) % p
        x2 = (beta2 * x) % p
        s = x0 + x1 + x2
        if s != p and s != 2 * p:
            return False
    # Exhaustive over small x for certainty
    for x in range(1, min(p, 200)):
        x0 = x % p
        x1 = (beta * x) % p
        x2 = (beta2 * x) % p
        s = x0 + x1 + x2
        if s != p and s != 2 * p:
            return False
    return True


def pseudo_mersenne_primes(limit: int = 120):
    """Generate at least `limit` pseudo-Mersenne primes p = 2^k - c."""
    found = []
    k = 2
    while len(found) < limit:
        for c in range(1, 64):
            p = (1 << k) - c
            if p > 3 and is_prime(p):
                found.append((k, c, p))
                if len(found) >= limit:
                    return found
        k += 1
    return found


def main() -> int:
    results = {}

    # ---- Concrete instance: p = 2^24 - 3, b = 3785642, r = 16770451 ----
    p_concrete = (1 << 24) - 3
    k_concrete = 24
    c_concrete = 3
    assert is_prime(p_concrete), "concrete p must be prime"
    results["concrete_p"] = p_concrete
    results["concrete_k"] = k_concrete
    results["concrete_c"] = c_concrete

    # Limb fold on concrete instance
    ok_limb = verify_limb_fold(p_concrete, k_concrete, c_concrete, trials=500)
    results["concrete_limb_fold_ok"] = ok_limb

    # G6 orbit on concrete instance
    beta = primitive_cube_root(p_concrete)
    results["concrete_beta"] = beta
    assert beta is not None, "concrete p must have a primitive cube root"
    ok_g6 = verify_g6_orbit(p_concrete, trials=500)
    results["concrete_g6_ok"] = ok_g6

    # ---- At least 100 pseudo-Mersenne primes ----
    pm_primes = pseudo_mersenne_primes(120)
    results["pseudo_mersenne_count"] = len(pm_primes)
    assert len(pm_primes) >= 100, "need at least 100 pseudo-Mersenne primes"

    limb_all = True
    g6_all = True
    for k, c, p in pm_primes:
        if not verify_limb_fold(p, k, c, trials=50):
            limb_all = False
            results.setdefault("limb_failures", []).append((k, c, p))
        if not verify_g6_orbit(p, trials=50):
            g6_all = False
            results.setdefault("g6_failures", []).append((k, c, p))

    results["limb_fold_all_pseudo_mersenne_ok"] = limb_all
    results["g6_orbit_all_pseudo_mersenne_ok"] = g6_all

    ok = ok_limb and ok_g6 and limb_all and g6_all and len(pm_primes) >= 100
    results["ok"] = ok

    print(json.dumps(results))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
