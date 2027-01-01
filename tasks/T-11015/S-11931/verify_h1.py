#!/usr/bin/env python3
"""Deterministic finite-range check of the arithmetic implication ECDLP.R1029.H1.

This is a fresh tiny verifier written from scratch.  It enumerates bounded
natural-number instances satisfying the hypotheses of H1 and checks all three
conjuncts, including the G_6-floor branch.  It performs no curve arithmetic and
executes no external code.
"""

import json


def main():
    total = 0
    floor_cases = 0
    violations = 0

    for c_op in range(1, 5):
        for b in range(1, 5):
            cpb = c_op * b
            for extra_q in range(3):
                Q_CDH = cpb + extra_q
                for C_CDH in range(1, 4):
                    base_ora = Q_CDH * C_CDH
                    for extra_ora in range(3):
                        W_ora = base_ora + extra_ora
                        for W_sub in range(5):
                            for B in range(W_sub * W_sub + 1):
                                for extra_tot in range(3):
                                    W_tot = W_ora + W_sub + extra_tot
                                    for c in range(1, 4):
                                        cap = 6 * c * C_CDH * C_CDH
                                        r_values = list(range(0, 9)) + [cap, cap + 1]
                                        for r in r_values:
                                            total += 1
                                            # Conjunct (i)
                                            if cpb * C_CDH + W_sub > W_tot:
                                                violations += 1
                                            # Conjunct (ii)
                                            if (cpb * C_CDH) ** 2 + B > W_tot ** 2:
                                                violations += 1
                                            # Conjunct (iii), conditional on the floor
                                            if r - 1 <= cap:
                                                floor_cases += 1
                                                if (c_op * b) ** 2 * (r - 1) + 6 * c * B > 6 * c * W_tot ** 2:
                                                    violations += 1
                                                if r - 1 > 6 * c * W_tot ** 2:
                                                    violations += 1

    result = {
        "ok": violations == 0,
        "total_cases": total,
        "floor_cases": floor_cases,
        "violations": violations,
        "theorem": "ECDLP.R1029.H1",
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
