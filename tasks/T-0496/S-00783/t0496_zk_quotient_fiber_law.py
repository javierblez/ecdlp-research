#!/usr/bin/env python3
"""
Exact verification for Task T-0496 (Direction D-08):
Exact Z/p^kZ valuation-layer fiber law of the order-6 quotient map t = x^3
on smooth j = 0 CM models E_b : y^2 = x^3 + b (p = 1 mod 3, p > 3).

Pure Python stdlib only, deterministic, no external dependencies.
Prints a human-readable summary followed by a compact single-line JSON object
on the final stdout line.
"""

import json
import time


def p_val(n: int, p: int, k: int) -> int:
    if n == 0:
        return k
    v = 0
    while v < k and n % p == 0:
        n //= p
        v += 1
    return v


def is_qr_mod_p(a: int, p: int) -> bool:
    return pow(a % p, (p - 1) // 2, p) == 1


def is_cr_mod_p(a: int, p: int) -> bool:
    return pow(a % p, (p - 1) // 3, p) == 1


def pred_N3(t: int, p: int, k: int) -> int:
    """Exact theoretical count of x in Z/p^kZ with x^3 = t (mod p^k), for p = 1 mod 3."""
    t %= p ** k
    v = p_val(t, p, k)
    if v >= k:
        # p^k | x^3 <=> p^ceil(k/3) | x
        return p ** (k - (k + 2) // 3)
    if v % 3 != 0:
        return 0
    h = v // 3
    t0 = (t // (p ** v)) % p
    return 3 * (p ** (2 * h)) if is_cr_mod_p(t0, p) else 0


def pred_N2(u: int, p: int, k: int) -> int:
    """Exact theoretical count of y in Z/p^kZ with y^2 = u (mod p^k), for odd p."""
    u %= p ** k
    v = p_val(u, p, k)
    if v >= k:
        return p ** (k - (k + 1) // 2)
    if v % 2 != 0:
        return 0
    j = v // 2
    u0 = (u // (p ** v)) % p
    return 2 * (p ** j) if is_qr_mod_p(u0, p) else 0


def pred_fiber(t: int, b: int, p: int, k: int) -> int:
    return pred_N3(t, p, k) * pred_N2(t + b, p, k)


def main():
    t0 = time.time()

    primes = [7, 13, 19, 31, 37, 43]
    total_targets_checked = 0
    mismatches = 0
    models_checked = 0
    nonres_v6_orbits_checked = 0

    for p in primes:
        assert p % 3 == 1 and p > 3
        # Pick 3 representative b values per prime:
        #   b_sq: square but not cube (tests x=0 ramification disk)
        #   b_cu: cube but not square (tests y=0 ramification disk)
        #   b_nr: neither square nor cube (prime-order j=0 benchmark family)
        b_sq = next(b for b in range(1, p) if is_qr_mod_p(b, p) and not is_cr_mod_p(b, p))
        b_cu = next(b for b in range(1, p) if not is_qr_mod_p(b, p) and is_cr_mod_p(b, p))
        b_nr = next(b for b in range(1, p) if not is_qr_mod_p(b, p) and not is_cr_mod_p(b, p))

        for k in (1, 2, 3):
            mod = p ** k
            # Precompute exact counts of x^3 = t and y^2 = u over all Z/p^kZ in O(p^k)
            cnt3 = [0] * mod
            cnt2 = [0] * mod
            for x in range(mod):
                cnt3[pow(x, 3, mod)] += 1
                cnt2[(x * x) % mod] += 1

            for kind, b in (("sq_ram_x0", b_sq), ("cu_ram_y0", b_cu), ("nonres_6th", b_nr)):
                models_checked += 1
                for t in range(mod):
                    obs = cnt3[t] * cnt2[(t + b) % mod]
                    exp = pred_fiber(t, b, p, k)
                    if obs != exp:
                        mismatches += 1
                    total_targets_checked += 1

                # For 6th-power non-residue b: verify zero ramified points & exact 6*p^(k-1) per V_6 orbit
                if kind == "nonres_6th":
                    # Check x = 0 mod p and y = 0 mod p disks have 0 points
                    for t in range(0, mod, p):
                        assert cnt3[t] * cnt2[(t + b) % mod] == 0
                    for t in range((-b) % p, mod, p):
                        assert cnt3[t] * cnt2[(t + b) % mod] == 0
                    # Check each rational orbit t_bar in V_6 has exact total 6 * p^(k-1) lifts
                    for t_bar in range(1, p):
                        if is_cr_mod_p(t_bar, p) and is_qr_mod_p(t_bar + b, p):
                            lift_sum = sum(cnt3[t] * cnt2[(t + b) % mod] for t in range(t_bar, mod, p))
                            assert lift_sum == 6 * (p ** (k - 1))
                            # Every individual lift t = t_bar mod p has exact fiber size 6
                            assert all(cnt3[t] * cnt2[(t + b) % mod] == 6 for t in range(t_bar, mod, p))
                            nonres_v6_orbits_checked += 1

    elapsed = round(time.time() - t0, 3)
    print(f"T-0496 Z/p^kZ Order-6 Quotient Fiber Law Verification ({elapsed}s)")
    print(f"  Primes checked (p = 1 mod 3): {primes}, precisions k in {{1, 2, 3}}")
    print(f"  Smooth models checked (sq/cu/nonres): {models_checked}")
    print(f"  Total (t, p^k, b) target fibers checked: {total_targets_checked}, mismatches: {mismatches}")
    print(f"  6th-power non-residue V_6 orbit uniform-lift checks: {nonres_v6_orbits_checked} (0 errors)")

    out = {
        "ok": mismatches == 0 and models_checked == 54,
        "primes_checked": len(primes),
        "models_checked": models_checked,
        "total_targets_checked": total_targets_checked,
        "nonres_v6_orbits_checked": nonres_v6_orbits_checked,
        "mismatches": mismatches,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
