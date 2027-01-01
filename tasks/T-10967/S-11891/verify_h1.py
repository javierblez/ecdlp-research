#!/usr/bin/env python3
"""Deterministic arithmetic verifier for ECDLP.R1127.H1 (and H2/H3).

Checks the integer inequalities proved in reductions/R1127.lean over bounded
grids and independently simulates exact-LSB adaptive modular halving over
Z/rZ for small prime orders r.  Pure Python standard library only.
"""

import json


def check_h1():
    cases = 0
    violations = 0
    for r in range(0, 11):
        for b in range(1, 7):
            for c_ora in range(1, 7):
                for w_red in range(0, 60):
                    if b * (c_ora + 1) > w_red:
                        continue
                    cases += 1
                    if not (b * c_ora + b <= w_red):
                        violations += 1
                    if not (b * b * c_ora * c_ora <= w_red * w_red):
                        violations += 1
                    if r <= c_ora * c_ora:
                        if not (b * b * r <= w_red * w_red):
                            violations += 1
                        if not (r <= w_red * w_red):
                            violations += 1
    return cases, violations


def check_h2():
    cases = 0
    violations = 0
    for b in range(1, 5):
        for c_ora in range(1, 5):
            for d_num in range(1, 5):
                for d_den in range(d_num, 7):
                    for m in range(0, 9):
                        if d_den * d_den > m * d_num * d_num:
                            continue
                        for q_tot in range(0, 16):
                            if b * m > q_tot:
                                continue
                            for w_amp in range(0, 40):
                                if q_tot * c_ora > w_amp:
                                    continue
                                cases += 1
                                if not (b * d_den * d_den <= q_tot * d_num * d_num):
                                    violations += 1
                                if not (b * c_ora * d_den * d_den
                                        <= w_amp * d_num * d_num):
                                    violations += 1
                                if not (b * c_ora <= w_amp):
                                    violations += 1
    return cases, violations


def check_h3():
    cases = 0
    violations = 0
    for b in range(1, 5):
        for m in range(1, 5):
            for c_ora in range(0, 7):
                w_amp = b * m * c_ora
                for r in range(0, 41):
                    if r > w_amp * w_amp:
                        continue
                    cases += 1
                    if not (r <= (b * m) ** 2 * c_ora ** 2):
                        violations += 1
                    if r <= c_ora * c_ora:
                        if not (b * b * m * m * r <= w_amp * w_amp):
                            violations += 1
                        if not (r <= w_amp * w_amp):
                            violations += 1
    return cases, violations


def check_modular_halving():
    # Exact-LSB adaptive modular halving over Z/rZ:
    # q_{i+1} = 2^{-1} * (q_i - bit_i) mod r, bit_i = q_i mod 2.
    primes = [251, 1009, 10007]
    total_instances = 0
    recovered = 0
    total_oracle_calls = 0
    total_halving_steps = 0
    for r in primes:
        bits_needed = (r - 1).bit_length()
        inv2 = pow(2, -1, r)
        for n in range(r):
            q = n
            bits = []
            for _ in range(bits_needed):
                bit = q & 1
                bits.append(bit)
                q = ((q - bit) * inv2) % r
                total_oracle_calls += 1
                total_halving_steps += 1
            rebuilt = 0
            for i, bit in enumerate(bits):
                rebuilt += bit << i
            rebuilt %= r
            if q == 0 and rebuilt == n:
                recovered += 1
            total_instances += 1
    return {
        "primes": primes,
        "instances": total_instances,
        "recovered": recovered,
        "all_recovered": recovered == total_instances,
        "oracle_calls": total_oracle_calls,
        "halving_steps": total_halving_steps,
    }


def main():
    c1, v1 = check_h1()
    c2, v2 = check_h2()
    c3, v3 = check_h3()
    halving = check_modular_halving()
    violations = v1 + v2 + v3
    result = {
        "ok": violations == 0 and halving["all_recovered"],
        "violations": violations,
        "h1_cases": c1,
        "h2_cases": c2,
        "h3_cases": c3,
        "h1_violations": v1,
        "h2_violations": v2,
        "h3_violations": v3,
        "halving_instances": halving["instances"],
        "halving_recovered": halving["recovered"],
        "oracle_calls": halving["oracle_calls"],
        "halving_steps": halving["halving_steps"],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
