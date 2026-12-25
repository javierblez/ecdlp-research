#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8520 (Pell recurrence identities over Z)."""

import hashlib
import json


def build_pell_table(max_n: int):
    """Compute exact (x_n, y_n) for 0 <= n <= max_n via the defining recurrence."""
    xs = [1]
    ys = [0]
    for _ in range(max_n):
        xn, yn = xs[-1], ys[-1]
        xs.append(xn + 2 * yn)
        ys.append(xn + yn)
    return xs, ys


def main() -> None:
    norm_max_n = 500
    add_max = 100
    double_max_n = 250
    max_n = max(norm_max_n + 1, 2 * add_max, 2 * double_max_n)

    xs, ys = build_pell_table(max_n)

    violations = 0

    # 1. Base cases and recurrence check
    if xs[0] != 1 or ys[0] != 0:
        violations += 1
    recurrence_checked = 0
    for n in range(max_n):
        recurrence_checked += 1
        if xs[n + 1] != xs[n] + 2 * ys[n] or ys[n + 1] != xs[n] + ys[n]:
            violations += 1

    # 2. Norm preservation: x_n^2 - 2*y_n^2 == (-1)^n for 0 <= n <= 500
    norm_checked = 0
    norm_passed = 0
    for n in range(norm_max_n + 1):
        norm_checked += 1
        rhs = 1 if (n % 2 == 0) else -1
        if xs[n] * xs[n] - 2 * ys[n] * ys[n] == rhs:
            norm_passed += 1
        else:
            violations += 1

    # 3. Simultaneous addition laws for 0 <= m <= 100, 0 <= n <= 100
    add_pairs_checked = 0
    add_x_passed = 0
    add_y_passed = 0
    for m in range(add_max + 1):
        for n in range(add_max + 1):
            add_pairs_checked += 1
            lhs_x = xs[m + n]
            rhs_x = xs[m] * xs[n] + 2 * ys[m] * ys[n]
            lhs_y = ys[m + n]
            rhs_y = xs[m] * ys[n] + ys[m] * xs[n]
            if lhs_x == rhs_x:
                add_x_passed += 1
            else:
                violations += 1
            if lhs_y == rhs_y:
                add_y_passed += 1
            else:
                violations += 1

    # 4. Determinant identity: x_n*y_{n+1} - x_{n+1}*y_n == (-1)^n for 0 <= n <= 500
    det_checked = 0
    det_passed = 0
    for n in range(norm_max_n + 1):
        det_checked += 1
        rhs = 1 if (n % 2 == 0) else -1
        if xs[n] * ys[n + 1] - xs[n + 1] * ys[n] == rhs:
            det_passed += 1
        else:
            violations += 1

    # 5. Generalized determinant: x_m*y_{m+n} - x_{m+n}*y_m == (-1)^m * y_n
    det_gen_checked = 0
    det_gen_passed = 0
    for m in range(add_max + 1):
        sign_m = 1 if (m % 2 == 0) else -1
        for n in range(add_max + 1):
            det_gen_checked += 1
            if xs[m] * ys[m + n] - xs[m + n] * ys[m] == sign_m * ys[n]:
                det_gen_passed += 1
            else:
                violations += 1

    # 6. Doubling laws and even-index positive Pell norm for 0 <= n <= 250
    double_checked = 0
    double_passed = 0
    even_norm_passed = 0
    for n in range(double_max_n + 1):
        double_checked += 1
        ok_x = xs[2 * n] == xs[n] * xs[n] + 2 * ys[n] * ys[n]
        ok_y = ys[2 * n] == 2 * xs[n] * ys[n]
        if ok_x and ok_y:
            double_passed += 1
        else:
            violations += 1
        if xs[2 * n] * xs[2 * n] - 2 * ys[2 * n] * ys[2 * n] == 1:
            even_norm_passed += 1
        else:
            violations += 1

    # Deterministic digest of (x_500, y_500)
    digest_500 = hashlib.sha256(f"{xs[500]}:{ys[500]}".encode("ascii")).hexdigest()[:16]

    result = {
        "task_id": "T-8520",
        "max_index_computed": max_n,
        "recurrence_checked": recurrence_checked,
        "norm_checked": norm_checked,
        "norm_passed": norm_passed,
        "add_pairs_checked": add_pairs_checked,
        "add_x_passed": add_x_passed,
        "add_y_passed": add_y_passed,
        "det_checked": det_checked,
        "det_passed": det_passed,
        "det_gen_checked": det_gen_checked,
        "det_gen_passed": det_gen_passed,
        "double_checked": double_checked,
        "double_passed": double_passed,
        "even_norm_passed": even_norm_passed,
        "x_10": xs[10],
        "y_10": ys[10],
        "x_500_bit_length": xs[500].bit_length(),
        "y_500_bit_length": ys[500].bit_length(),
        "pair_500_sha256_16": digest_500,
        "violations": violations,
        "all_passed": violations == 0,
    }

    print(f"ECDLP_RESULT_JSON: {json.dumps(result, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
