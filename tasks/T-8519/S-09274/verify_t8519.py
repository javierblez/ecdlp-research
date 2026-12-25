#!/usr/bin/env python3
"""
T-8519 Verifier: Exact Integer Verification of Fibonacci Addition Formula,
Cassini Identity, and Prefix-Sum Identity over Z (pure Python stdlib).

No named curves and no complexity or security claims.
"""

import json

ADD_MAX = 100
CASSINI_MAX = 500
PREFIX_MAX = 500
DOUBLE_MAX = 250


def build_fib(max_idx):
    fib = [0] * (max_idx + 1)
    if max_idx >= 1:
        fib[1] = 1
    for i in range(2, max_idx + 1):
        fib[i] = fib[i - 1] + fib[i - 2]
    return fib


def main():
    violations = 0
    max_needed = max(2 * ADD_MAX + 1, CASSINI_MAX + 2, PREFIX_MAX + 1, 2 * DOUBLE_MAX + 1)
    F = build_fib(max_needed)

    # 1. Base recurrence checks
    recurrence_ok = (F[0] == 0 and F[1] == 1)
    for i in range(max_needed - 1):
        if i >= 2 and F[i] != F[i - 1] + F[i - 2]:
            recurrence_ok = False
            violations += 1

    # 2. Addition formula: F(m + n + 1) = F(m + 1)*F(n + 1) + F(m)*F(n)
    add_total = 0
    add_ok = 0
    for m in range(ADD_MAX + 1):
        for n in range(ADD_MAX + 1):
            add_total += 1
            if F[m + n + 1] == F[m + 1] * F[n + 1] + F[m] * F[n]:
                add_ok += 1
            else:
                violations += 1

    # 3. Cassini identity: F(k + 2)*F(k) - F(k + 1)^2 = (-1)^(k + 1)
    cassini_total = 0
    cassini_ok = 0
    for k in range(CASSINI_MAX + 1):
        cassini_total += 1
        rhs = -1 if (k + 1) % 2 == 1 else 1
        if F[k + 2] * F[k] - F[k + 1] * F[k + 1] == rhs:
            cassini_ok += 1
        else:
            violations += 1

    # 4. Prefix-sum identity: sum_{k=0}^{n-1} F(k) = F(n + 1) - 1
    prefix_total = 0
    prefix_ok = 0
    running = 0
    for n in range(PREFIX_MAX + 1):
        prefix_total += 1
        if running == F[n + 1] - 1:
            prefix_ok += 1
        else:
            violations += 1
        running += F[n]

    # 5. Odd-doubling corollary: F(2n + 1) = F(n + 1)^2 + F(n)^2
    double_total = 0
    double_ok = 0
    for n in range(DOUBLE_MAX + 1):
        double_total += 1
        if F[2 * n + 1] == F[n + 1] * F[n + 1] + F[n] * F[n]:
            double_ok += 1
        else:
            violations += 1

    out = {
        "task": "T-8519",
        "recurrence_ok": recurrence_ok,
        "add_range_max": ADD_MAX,
        "add_total": add_total,
        "add_ok": add_ok,
        "cassini_range_max": CASSINI_MAX,
        "cassini_total": cassini_total,
        "cassini_ok": cassini_ok,
        "prefix_range_max": PREFIX_MAX,
        "prefix_total": prefix_total,
        "prefix_ok": prefix_ok,
        "double_range_max": DOUBLE_MAX,
        "double_total": double_total,
        "double_ok": double_ok,
        "f10": F[10],
        "f20": F[20],
        "f50": F[50],
        "f500_digits": len(str(F[500])),
        "violations": violations,
        "ok": (
            violations == 0
            and recurrence_ok
            and add_ok == add_total
            and cassini_ok == cassini_total
            and prefix_ok == prefix_total
            and double_ok == double_total
        ),
    }

    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
