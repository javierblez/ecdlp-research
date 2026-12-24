#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7837: polynomial root-count bounds
by degree, finite root sets, and low-degree zero-polynomial criterion over
ZMod p for monic degree 1-3 polynomials across small prime fields p in {2,3,5,7,11}.

Emits flat timing-free scalar ECDLP_RESULT_JSON. Pure algebra; no named curves
and no ECDLP complexity or security claim.
"""
import itertools
import json


def eval_poly(coeffs, x, p):
    # coeffs = [c0, c1, ..., cd]
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def main() -> None:
    primes = [2, 3, 5, 7, 11]
    violations = 0

    polys_checked = 0
    deg1_checked = 0
    deg2_checked = 0
    deg3_checked = 0
    sharp_bound_hits = 0
    all_roots_deg_lt_p_checked = 0

    for p in primes:
        for deg in (1, 2, 3):
            for lower in itertools.product(range(p), repeat=deg):
                coeffs = list(lower) + [1]  # monic of exact degree deg
                polys_checked += 1
                if deg == 1:
                    deg1_checked += 1
                elif deg == 2:
                    deg2_checked += 1
                else:
                    deg3_checked += 1

                roots = [x for x in range(p) if eval_poly(coeffs, x, p) == 0]
                if len(roots) > deg:
                    violations += 1
                if len(roots) == deg:
                    sharp_bound_hits += 1
                if deg < p:
                    all_roots_deg_lt_p_checked += 1
                    # Nonzero polynomial of degree < p cannot vanish on all of ZMod p
                    if len(roots) == p:
                        violations += 1

        # Confirm that the Frobenius polynomial x^p - x (degree p) vanishes on all of ZMod p
        frob_roots = [x for x in range(p) if (pow(x, p, p) - x) % p == 0]
        if len(frob_roots) != p:
            violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "polys_checked": polys_checked,
        "deg1_checked": deg1_checked,
        "deg2_checked": deg2_checked,
        "deg3_checked": deg3_checked,
        "sharp_bound_hits": sharp_bound_hits,
        "all_roots_deg_lt_p_checked": all_roots_deg_lt_p_checked,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7837 Polynomial root bound verifier: ZMod p (p in {2,3,5,7,11}), monic deg 1-3.")
    print(
        f"polys={polys_checked} sharp_hits={sharp_bound_hits} "
        f"deg_lt_p={all_roots_deg_lt_p_checked} violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
