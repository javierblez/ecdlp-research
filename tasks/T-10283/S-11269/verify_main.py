#!/usr/bin/env python3
"""
Fresh deterministic Python verifier for T-10283 (ECDLP.R1099Stage2):
full multi-digit carry-sequence sphere-isolation norm gap.

For odd B >= 3, balanced digits |x_j| <= (B-1)/2, carries t_0 = t_k = 0,
and y_j = x_j + B*t_{j+1} - t_j, checks
    sum(y_j^2) >= sum(x_j^2) + 2
for every nonzero carry sequence, over digit lengths 1..8.
"""
import json
import random


def check_case(B, x, t):
    k = len(x)
    assert len(t) == k + 1
    assert t[0] == 0 and t[-1] == 0
    half = (B - 1) // 2
    for xj in x:
        assert -half <= xj <= half
    y = [x[j] + B * t[j + 1] - t[j] for j in range(k)]
    # Same integer value with zero boundary carries.
    vx = sum(x[j] * (B ** j) for j in range(k))
    vy = sum(y[j] * (B ** j) for j in range(k))
    assert vx == vy
    nx = sum(v * v for v in x)
    ny = sum(v * v for v in y)
    nonzero = any(t[j] != 0 for j in range(1, k))
    if nonzero:
        assert ny >= nx + 2, (B, x, t, y, nx, ny)
    else:
        assert ny == nx
    return ny - nx


def main():
    rng = random.Random(10283)
    cases = 0
    min_positive_gap = None
    attained_gap_two = 0

    # Exhaustive small cases: B in {3,5}, k = 1..4, carries in [-2,2],
    # all balanced digits.
    for B in (3, 5):
        half = (B - 1) // 2
        for k in range(1, 5):
            carry_vectors = [()]
            for _ in range(k - 1):
                carry_vectors = [c + (v,) for c in carry_vectors for v in range(-2, 3)]
            # balanced digit vectors
            digit_vectors = [()]
            for _ in range(k):
                digit_vectors = [d + (v,) for d in digit_vectors for v in range(-half, half + 1)]
            for tmid in carry_vectors:
                t = (0,) + tmid + (0,)
                for x in digit_vectors:
                    gap = check_case(B, x, t)
                    cases += 1
                    if any(v != 0 for v in tmid):
                        if min_positive_gap is None or gap < min_positive_gap:
                            min_positive_gap = gap
                        if gap == 2:
                            attained_gap_two += 1

    # Deterministic random cases over B (including radix B = 2^m + 1) and k=1..8.
    radices = [3, 5, 7, 9, 11, 17, 33, 65]
    trials_per = 400
    for B in radices:
        half = (B - 1) // 2
        for k in range(1, 9):
            for _ in range(trials_per):
                if k == 1:
                    tmid = ()
                else:
                    while True:
                        tmid = tuple(rng.randint(-4, 4) for _ in range(k - 1))
                        if any(v != 0 for v in tmid):
                            break
                t = (0,) + tmid + (0,)
                x = tuple(rng.randint(-half, half) for _ in range(k))
                gap = check_case(B, x, t)
                cases += 1
                if any(v != 0 for v in tmid):
                    if min_positive_gap is None or gap < min_positive_gap:
                        min_positive_gap = gap
                    if gap == 2:
                        attained_gap_two += 1

    # Boundary-radix B = 2^m + 1 specialization, k = 1..8.
    boundary_cases = 0
    for m in range(1, 8):
        B = 2 ** m + 1
        half = (B - 1) // 2
        for k in range(1, 9):
            for _ in range(100):
                if k == 1:
                    tmid = ()
                else:
                    while True:
                        tmid = tuple(rng.randint(-3, 3) for _ in range(k - 1))
                        if any(v != 0 for v in tmid):
                            break
                t = (0,) + tmid + (0,)
                # Bias digits to boundary values often.
                x = tuple(rng.choice([-half, half, rng.randint(-half, half)]) for _ in range(k))
                check_case(B, x, t)
                boundary_cases += 1

    # Explicit witness attaining the sharp gap 2: B=5, k=2, x=(2,-2), t=(0,-1,0).
    gap_witness = check_case(5, (2, -2), (0, -1, 0))
    assert gap_witness == 2

    out = {
        "ok": True,
        "cases": cases,
        "boundary_radix_cases": boundary_cases,
        "min_positive_gap": min_positive_gap,
        "attained_gap_two": attained_gap_two,
        "explicit_gap_two_witness": gap_witness,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
