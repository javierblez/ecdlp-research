#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9293:
Cross-checks CM beta endomorphism order-3, curve preservation y^2 = x^3 + b,
and exact x-orbit partition {x, beta*x, beta^2*x} (size 3 for x != 0, size 1
for x = 0) over finite fields F_p with p == 1 (mod 3), p in {103, 1009, 10009}.
"""

import json
import sys
import time

PRIMES = (103, 1009, 10009)
B_COEFF = 7


def find_beta(p: int) -> int:
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1 and (b * b + b + 1) % p == 0:
            return b
    raise RuntimeError(f"No cube root of unity mod {p}")


def main() -> int:
    t0 = time.perf_counter()
    violations = 0
    total_x_checked = 0
    total_size3_orbits = 0
    total_curve_pts_checked = 0
    per_prime = {}

    for p in PRIMES:
        assert p % 3 == 1
        beta = find_beta(p)
        beta2 = (beta * beta) % p
        assert pow(beta, 3, p) == 1 and beta != 1 and beta2 != 1 and beta2 != beta

        # Exhaustive x-orbit partition over all x in F_p
        orbits = {}
        for x in range(p):
            total_x_checked += 1
            orb = frozenset((x, (beta * x) % p, (beta2 * x) % p))
            if x == 0:
                if len(orb) != 1 or orb != frozenset((0,)):
                    violations += 1
            else:
                if len(orb) != 3:
                    violations += 1
            # Every element in orbit has identical x^3
            x3 = pow(x, 3, p)
            if any(pow(u, 3, p) != x3 for u in orb):
                violations += 1
            orbits[orb] = x3

        # Verify exact partition: 1 orbit of size 1 + (p-1)/3 disjoint orbits of size 3
        size1 = sum(1 for o in orbits if len(o) == 1)
        size3 = sum(1 for o in orbits if len(o) == 3)
        union_size = sum(len(o) for o in orbits)
        if size1 != 1 or size3 != (p - 1) // 3 or union_size != p:
            violations += 1
        if len(set(orbits.values())) != len(orbits):
            violations += 1
        total_size3_orbits += size3

        # Verify phi(x, y) = (beta*x, y) curve preservation and order 3 on y^2 = x^3 + 7
        pts_checked = 0
        for x in range(min(p, 500)):
            rhs = (pow(x, 3, p) + B_COEFF) % p
            if rhs == 0 or pow(rhs, (p - 1) // 2, p) == 1:
                # Test symbolic y^2 == rhs preservation and phi^3 == id
                x1 = (beta * x) % p
                x2 = (beta * x1) % p
                x3 = (beta * x2) % p
                if (pow(x1, 3, p) + B_COEFF) % p != rhs:
                    violations += 1
                if (pow(x2, 3, p) + B_COEFF) % p != rhs:
                    violations += 1
                if x3 != x:
                    violations += 1
                if (x1 == x) != (x == 0):
                    violations += 1
                pts_checked += 1
        total_curve_pts_checked += pts_checked
        per_prime[f"p{p}_beta"] = beta
        per_prime[f"p{p}_size3_orbits"] = size3
        per_prime[f"p{p}_pts_checked"] = pts_checked

    elapsed_s = time.perf_counter() - t0
    print(f"[verify_t9293] elapsed_s={elapsed_s:.6f} violations={violations}", file=sys.stderr)

    result = {
        "task": "T-9293",
        "primes_tested": len(PRIMES),
        "total_x_checked": total_x_checked,
        "total_size3_orbits": total_size3_orbits,
        "total_curve_pts_checked": total_curve_pts_checked,
        "violations": violations,
        "ok": violations == 0 and total_x_checked == sum(PRIMES),
    }
    result.update(per_prime)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
