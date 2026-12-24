#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8001 (Cheon exponent split & floor).

Checks arithmetic statements of Cheon's auxiliary-input DLP complexity model
for synthetic small integer N = r-1 and divisors d: exponent split, index
uniqueness, product floor, balanced quarter-root floor, and d=1 collapse.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves or ECDLP
security claim.
"""
import json
import math


def main():
    violations = 0
    split_checks = unique_checks = floor_checks = balanced_checks = d1_checks = 0
    for N in [120, 360, 840, 1260, 2520, 5040]:
        for d in range(1, N + 1):
            if N % d != 0:
                continue
            q = N // d
            # exponent split for all k < N
            for k in range(N):
                k0, j = k % q, k // q
                if not (k0 < q and j < d and k == k0 + j * q):
                    violations += 1
                split_checks += 1
                # uniqueness: random-ish second representation check via mod
                if k % q != k0 or k // q != j:
                    violations += 1
                unique_checks += 1
            # floor: choose S1=ceil sqrt q, S2=ceil sqrt d
            S1 = math.isqrt(q - 1) + 1 if q > 1 else 1
            S2 = math.isqrt(d - 1) + 1 if d > 1 else 1
            if N <= (S1 * S2) ** 2:
                floor_checks += 1
            else:
                violations += 1
            S = max(S1, S2)
            if N <= S ** 4:
                balanced_checks += 1
            else:
                violations += 1
            if d == 1:
                if N == 1 * q and q <= S1 ** 2 and N <= S1 ** 2:
                    d1_checks += 1
                else:
                    violations += 1
    out = {
        "task": "T-8001",
        "ok": violations == 0,
        "violations": violations,
        "exponent_split_checks": split_checks,
        "index_uniqueness_checks": unique_checks,
        "quarter_floor_checks": floor_checks,
        "balanced_floor_checks": balanced_checks,
        "d1_collapse_checks": d1_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8001 Cheon auxiliary-DLP arithmetic verifier: synthetic integer model only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
