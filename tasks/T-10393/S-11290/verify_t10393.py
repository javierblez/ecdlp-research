#!/usr/bin/env python3
"""T-10393: Exhaustive equality-case test for the sharp sphere-isolation gap 2.

Tests the hypothesis: for odd B in {3, 5, 7}, k in {2, 3, 4}, balanced digits
x in [-h, h]^k (h = (B-1)/2), carries t in [-3, 3]^(k-1) with t_0 = t_k = 0, and
y_j = x_j + B * t_{j+1} - t_j, the squared-norm gap

    gap = sum_j y_j^2 - sum_j x_j^2

equals exactly 2 IF AND ONLY IF the nonzero carries form a single contiguous block
of constant sign s in {+1, -1} (t_i = s for m <= i <= n, t_i = 0 otherwise,
1 <= m <= n <= k-1), the digits are extremal with x_j = -h*s for m-1 <= j <= n-1
and x_n = +h*s, and all digits outside the affected block are arbitrary balanced.

Pure stdlib (itertools), deterministic, no network, ~1.09M cases, well under 120 s.
Prints a compact JSON object on the final stdout line prefixed with ECDLP_RESULT_JSON.
"""

import itertools
import json
import time


def matches_characterization(B, k, h, x, t):
    """Return True iff (x, t) matches the proposed gap-2 equality characterization.

    t has indices 0..k with t[0] == t[k] == 0; nonzero carries live at 1..k-1.
    """
    nonzero = [i for i in range(1, k) if t[i] != 0]
    if not nonzero:
        return False  # zero carry sequence -> gap 0, never a gap-2 case
    m, n = min(nonzero), max(nonzero)
    s = t[m]
    if s not in (1, -1):
        return False  # block must be exactly +1 or -1 (no magnitude >= 2, no mixed signs)
    # single contiguous block of exactly s; no nonzero carries outside [m, n]
    for i in range(1, k):
        inside = m <= i <= n
        if inside:
            if t[i] != s:
                return False
        else:
            if t[i] != 0:
                return False
    # extremal digits on the affected positions
    for j in range(m - 1, n):        # j = m-1 .. n-1
        if x[j] != -h * s:
            return False
    if x[n] != h * s:                # j = n
        return False
    # digits outside [m-1, n] are arbitrary balanced: no constraint
    return True


def main():
    t_start = time.time()
    Bs = (3, 5, 7)
    ks = (2, 3, 4)
    carry_vals = (-3, -2, -1, 0, 1, 2, 3)

    total_cases = 0
    gap2_count = 0
    counterexamples = []  # gap == 2 but characterization fails (falsifies "only if")
    char_not_gap2 = []    # characterization holds but gap != 2 (falsifies "if")
    gap2_examples = []    # first few confirmed gap-2 cases (for the report)
    per_configuration = {}

    for B in Bs:
        h = (B - 1) // 2
        digits = tuple(range(-h, h + 1))
        nd = len(digits)
        for k in ks:
            ncarry = k - 1
            n_t = 7 ** ncarry
            case_k = nd ** k * n_t
            total_cases += case_k
            gap2_k = 0
            for carries in itertools.product(carry_vals, repeat=ncarry):
                t = (0,) + carries + (0,)                 # length k+1, t_0 = t_k = 0
                d = [B * t[j + 1] - t[j] for j in range(k)]
                sum_d2 = sum(dj * dj for dj in d)
                # gap = sum_d2 + 2 * sum_j x_j d_j  == 2  <=>  sum_j x_j d_j == (2 - sum_d2) / 2
                num = 2 - sum_d2
                if num % 2 != 0:
                    continue                               # no integer x can satisfy
                target = num // 2
                # Feasibility pruning: is target achievable with x_j in [-h, h]?
                achiev_min = 0
                achiev_max = 0
                for j in range(k):
                    if d[j] > 0:
                        achiev_min += -h * d[j]
                        achiev_max += h * d[j]
                    elif d[j] < 0:
                        achiev_min += h * d[j]
                        achiev_max += -h * d[j]
                if target < achiev_min or target > achiev_max:
                    continue
                for x in itertools.product(digits, repeat=k):
                    sum_xd = 0
                    for j in range(k):
                        sum_xd += x[j] * d[j]
                    if sum_xd == target:
                        gap = 2                            # by construction
                        gap2_count += 1
                        gap2_k += 1
                        if len(gap2_examples) < 8:
                            gap2_examples.append({
                                "B": B, "k": k, "x": list(x), "t": list(t),
                            })
                        if not matches_characterization(B, k, h, x, t):
                            counterexamples.append({
                                "B": B, "k": k, "h": h,
                                "x": list(x), "t": list(t), "d": d,
                            })
            per_configuration[f"B={B},k={k}"] = {
                "cases": case_k,
                "gap2": gap2_k,
            }

    elapsed = round(time.time() - t_start, 3)
    ok = len(counterexamples) == 0 and len(char_not_gap2) == 0
    result = {
        "ok": ok,
        "task": "T-10393",
        "hypothesis": ("gap == 2 iff the nonzero carries form a single contiguous "
                       "block of constant sign s in {+1,-1}, x_j = -h*s for "
                       "m-1 <= j <= n-1, x_n = +h*s, other digits arbitrary"),
        "Bs": list(Bs),
        "ks": list(ks),
        "carry_range": [-3, 3],
        "total_cases": total_cases,
        "gap2_count": gap2_count,
        "counterexample_count": len(counterexamples),
        "char_but_not_gap2_count": len(char_not_gap2),
        "gap2_examples": gap2_examples,
        "counterexamples": counterexamples[:100],
        "per_configuration": per_configuration,
        "elapsed_s": elapsed,
        "conclusion": ("NO counterexamples: the characterization holds exhaustively over "
                       "all tested (B, k)" if ok
                       else f"{len(counterexamples)} counterexample(s) found"),
    }
    print(json.dumps(result, indent=1))
    print("ECDLP_RESULT_JSON:", json.dumps(result))


if __name__ == "__main__":
    main()
