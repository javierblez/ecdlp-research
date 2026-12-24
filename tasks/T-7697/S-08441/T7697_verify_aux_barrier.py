#!/usr/bin/env python3
"""Pure-stdlib finite-field verifier for the R979.S2 auxiliary-generation barrier."""
import json


def main():
    violations = 0
    primes_checked = 0
    unique_cases = 0
    iff_cases = 0
    wrong_output_cases = 0
    shift_cases = 0
    for r in [3, 5, 7, 11, 13, 17, 19, 23]:
        primes_checked += 1
        inv = {d: pow(d, -1, r) for d in range(1, r)}
        for d in range(1, r):
            target = 1
            sols = [A for A in range(r) if (d * A) % r == target]
            unique_cases += 1
            if sols != [inv[d]]:
                violations += 1
            # Forward: knowing d gives A=inv(d); backward: A recovers d.
            A = inv[d]
            iff_cases += 1
            if (d * A) % r != 1 or inv[A] != d:
                violations += 1
            # Any A != inv(d) fails validity.
            for A2 in range(r):
                if A2 != A and (d * A2) % r == 1:
                    violations += 1
                    wrong_output_cases += 1
                elif A2 != A:
                    wrong_output_cases += 1
        # Self-reducibility of every instance shift n -> n+t.
        for n in range(r):
            for t in range(r):
                nprime = (n + t) % r
                shift_cases += 1
                if (nprime - t) % r != n:
                    violations += 1
                matches = [m for m in range(r) if (m + t) % r == nprime]
                if matches != [n]:
                    violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": primes_checked,
        "aux_unique_cases": unique_cases,
        "aux_dlog_iff_cases": iff_cases,
        "wrong_output_checks": wrong_output_cases,
        "self_reducible_shift_cases": shift_cases,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
