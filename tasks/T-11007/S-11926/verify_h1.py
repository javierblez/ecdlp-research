#!/usr/bin/env python3
"""Fresh deterministic verifier for ECDLP.R1129.H1 (Maurer query conservation).

The Lean file reductions/R1129.lean proves, for natural numbers
c_op, b, Q_CDH, C_CDH, W_ora, W_sub, W_tot, B, r,

  (H1) c_op*b*C_CDH + W_sub <= W_tot
  (H2) (c_op*b*C_CDH)^2 + B <= W_tot^2
  (H3) r <= C_CDH^2  ==>  (c_op*b)^2*r + B <= W_tot^2  and  r <= W_tot^2

under the hypotheses
  1 <= c_op, 1 <= b, c_op*b <= Q_CDH, 1 <= C_CDH,
  Q_CDH*C_CDH <= W_ora, B <= W_sub^2, W_ora + W_sub <= W_tot.

This script performs two independent checks:

Part A: exhaustive brute force over the complete Cartesian grid
        {0,...,6}^9 for all nine variables, counting every tuple that satisfies
        the hypotheses and checking all three conclusions.

Part B: exhaustive worst-case profile check over larger ranges.  For each fixed
        (c_op, b, Q_CDH, C_CDH, W_ora, W_sub) profile, all three conclusions
        are monotone in W_tot (increasing), B (increasing) and, when the
        implication fires, in r (increasing).  Hence it suffices to test the
        minimal W_tot = W_ora + W_sub, maximal B = W_sub^2 and maximal firing
        r = C_CDH^2; if those hold, every smaller W_tot, B and r holds too.

The script prints diagnostics and ends with the compact JSON line consumed by
the ECDLP pre-flight checker.
"""

import sys

N_SMALL = 6          # Part A complete-grid bound
N_Q = 35             # Part B Q_CDH bound
N_CCDH = 8           # Part B C_CDH bound
N_WORA = 60          # Part B W_ora bound
N_WSUB = 25          # Part B W_sub bound


def check_tuple(c_op, b, Q_CDH, C_CDH, W_ora, W_sub, W_tot, B, r):
    """Return True iff all three H1 clauses hold for one hypothesis-satisfying tuple."""
    if not (1 <= c_op and 1 <= b and c_op * b <= Q_CDH and 1 <= C_CDH):
        return None
    if not (Q_CDH * C_CDH <= W_ora):
        return None
    if not (B <= W_sub * W_sub):
        return None
    if not (W_ora + W_sub <= W_tot):
        return None
    t = c_op * b * C_CDH
    ok1 = t + W_sub <= W_tot
    ok2 = t * t + B <= W_tot * W_tot
    ok3 = True
    if r <= C_CDH * C_CDH:
        ok3 = (c_op * b) * (c_op * b) * r + B <= W_tot * W_tot and r <= W_tot * W_tot
    return ok1 and ok2 and ok3


def main():
    # ---------------- Part A: exhaustive complete grid {0..N_SMALL}^9 --------
    checked_a = 0
    violations_a = 0
    first_violation_a = None
    for c_op in range(N_SMALL + 1):
        for b in range(N_SMALL + 1):
            for Q_CDH in range(N_SMALL + 1):
                for C_CDH in range(N_SMALL + 1):
                    for W_ora in range(N_SMALL + 1):
                        for W_sub in range(N_SMALL + 1):
                            base = W_ora + W_sub
                            if base > N_SMALL:
                                continue
                            for W_tot in range(base, N_SMALL + 1):
                                for B in range(N_SMALL + 1):
                                    if B > W_sub * W_sub:
                                        continue
                                    for r in range(N_SMALL + 1):
                                        if check_tuple(c_op, b, Q_CDH, C_CDH,
                                                       W_ora, W_sub, W_tot, B, r) is not True:
                                            # Not a hypothesis-satisfying tuple, or a violation.
                                            if (1 <= c_op and 1 <= b and c_op * b <= Q_CDH
                                                    and 1 <= C_CDH and Q_CDH * C_CDH <= W_ora
                                                    and B <= W_sub * W_sub
                                                    and W_ora + W_sub <= W_tot):
                                                violations_a += 1
                                                if first_violation_a is None:
                                                    first_violation_a = (c_op, b, Q_CDH, C_CDH,
                                                                        W_ora, W_sub, W_tot, B, r)
                                            continue
                                        checked_a += 1

    # ---------------- Part B: worst-case profiles over larger ranges ----------
    checked_b = 0
    violations_b = 0
    first_violation_b = None
    for c_op in range(1, 11):
        for b in range(1, 11):
            cb = c_op * b
            for Q_CDH in range(cb, N_Q + 1):
                for C_CDH in range(1, N_CCDH + 1):
                    for W_ora in range(Q_CDH * C_CDH, N_WORA + 1):
                        for W_sub in range(0, N_WSUB + 1):
                            base = W_ora + W_sub
                            t = cb * C_CDH
                            # (i) hardest: W_tot minimal.
                            if t + W_sub > base:
                                violations_b += 1
                                if first_violation_b is None:
                                    first_violation_b = ("i", c_op, b, Q_CDH, C_CDH,
                                                         W_ora, W_sub, base)
                            # (ii) hardest: B maximal and W_tot minimal.
                            if t * t + W_sub * W_sub > base * base:
                                violations_b += 1
                                if first_violation_b is None:
                                    first_violation_b = ("ii", c_op, b, Q_CDH, C_CDH,
                                                         W_ora, W_sub, base)
                            # (iii) hardest: r maximal firing and B maximal, W_tot minimal.
                            r = C_CDH * C_CDH
                            if cb * cb * r + W_sub * W_sub > base * base:
                                violations_b += 1
                                if first_violation_b is None:
                                    first_violation_b = ("iii-a", c_op, b, Q_CDH, C_CDH,
                                                         W_ora, W_sub, base, r)
                            if r > base * base:
                                violations_b += 1
                                if first_violation_b is None:
                                    first_violation_b = ("iii-b", c_op, b, Q_CDH, C_CDH,
                                                         W_ora, W_sub, base, r)
                            checked_b += 1

    total_checked = checked_a + checked_b
    total_violations = violations_a + violations_b
    print(f"Part A exhaustive grid 0..{N_SMALL}: hypothesis-satisfying tuples checked = {checked_a}")
    print(f"Part B worst-case profiles (larger ranges): profiles checked = {checked_b}")
    print(f"Total checked = {total_checked}, total violations = {total_violations}")
    if first_violation_a is not None:
        print("First Part A violation:", first_violation_a)
    if first_violation_b is not None:
        print("First Part B violation:", first_violation_b)

    ok = (violations_a == 0 and violations_b == 0 and total_checked > 0)
    # Explicit edge cases (tiny and boundary values).
    edge_cases = [
        (1, 1, 1, 1, 1, 1, 2, 1, 1),
        (1, 2, 2, 1, 2, 1, 3, 1, 1),
        (2, 3, 6, 2, 12, 4, 16, 16, 4),
        (5, 7, 35, 3, 105, 9, 114, 81, 9),
    ]
    edge_ok = all(check_tuple(*e) is True for e in edge_cases)
    print(f"Edge cases verified = {sum(1 for e in edge_cases if check_tuple(*e) is True)}/{len(edge_cases)}")
    ok = ok and edge_ok

    if not ok:
        print("ECDLP_RESULT_JSON: {\"ok\": false}")
        sys.exit(1)
    print("ECDLP_RESULT_JSON: {\"ok\": true}")


if __name__ == "__main__":
    main()
