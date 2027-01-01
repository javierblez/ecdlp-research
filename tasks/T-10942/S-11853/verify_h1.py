#!/usr/bin/env python3
"""Deterministic arithmetic verifier for ECDLP.R1126.H1.

Checks the Shoup GGM pairwise-collision implication:
if e_num >= 1, 2*e_num*r <= e_den*Q^2, and e_den <= c*e_num,
then 2*r <= c*Q^2, and when c == 2 also r <= Q^2.

Prints a compact JSON object on the final stdout line.
"""
import json


def main():
    bound = 12
    cases = 0
    violations = 0
    for r in range(bound + 1):
        for Q in range(bound + 1):
            q2 = Q * Q
            for e_num in range(1, bound + 1):
                for e_den in range(bound + 1):
                    if 2 * e_num * r > e_den * q2:
                        continue
                    for c in range(bound + 1):
                        if e_den > c * e_num:
                            continue
                        cases += 1
                        if 2 * r > c * q2:
                            violations += 1
                        if c == 2 and r > q2:
                            violations += 1
    result = {"ok": violations == 0, "cases": cases, "violations": violations}
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
