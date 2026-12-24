#!/usr/bin/env python3
"""Pure-stdlib deterministic exhaustive completeness verifier for T-7919:
Bernstein-Birkner-Joye-Lange-Peters twisted Edwards completeness when a is a
square and d is a non-square, plus an explicit incomplete-curve witness when
d is a square.

Uses only Python stdlib and emits flat timing-free scalar ECDLP_RESULT_JSON.
No named curves and no ECDLP complexity/security claim.
"""
import json

# Five deterministic small primes p == 1 mod 4, each with a = -1 a square
# and the inline d a non-square.  Incomplete control uses p=101, a=-1, d=1
# (square), with an explicit pair whose 1 + d*x1*x2*y1*y2 denominator vanishes.
COMPLETE_CURVES = [
    (101, 2),
    (109, 2),
    (113, 3),
    (137, 3),
    (149, 2),
]
INCOMPLETE = {
    "p": 101,
    "a": 100,  # -1 mod 101
    "d": 1,    # square in F_101
    "p1": (3, 23),
    "p2": (22, 67),
}


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def on_curve(P, a: int, d: int, p: int) -> bool:
    x, y = P
    return (a * x * x + y * y - (1 + d * x * x * y * y)) % p == 0


def edwards_add(P1, P2, a: int, d: int, p: int):
    x1, y1 = P1
    x2, y2 = P2
    t = (d * x1 * x2 * y1 * y2) % p
    dp = (1 + t) % p
    dm = (1 - t) % p
    x3 = ((x1 * y2 + y1 * x2) * pow(dp, -1, p)) % p
    y3 = ((y1 * y2 - a * x1 * x2) * pow(dm, -1, p)) % p
    return (x3, y3)


def enumerate_points(a: int, d: int, p: int):
    return [
        (x, y)
        for x in range(p)
        for y in range(p)
        if (a * x * x + y * y - (1 + d * x * x * y * y)) % p == 0
    ]


def main() -> None:
    violations = 0
    complete_curves_tested = 0
    total_ordered_pairs = 0
    zero_denominator_exceptions = 0
    addition_on_curve_failures = 0

    out = {
        "task": "T-7919",
        "ok": True,
        "violations": 0,
        "complete_curves_tested": 0,
        "complete_total_ordered_pairs": 0,
        "complete_zero_denominator_exceptions": 0,
        "complete_addition_on_curve_failures": 0,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    for idx, (p, d) in enumerate(COMPLETE_CURVES):
        a = p - 1  # -1 mod p; p == 1 mod 4 => a is a square
        if not (p % 4 == 1 and is_prime(p)):
            violations += 1
        if legendre(a, p) != 1 or legendre(d, p) != -1:
            violations += 1
        pts = enumerate_points(a, d, p)
        order = len(pts)
        pairs = 0
        bad_den = 0
        bad_on_curve = 0
        for P1 in pts:
            x1, y1 = P1
            for P2 in pts:
                x2, y2 = P2
                pairs += 1
                t = (d * x1 * x2 * y1 * y2) % p
                if (1 + t) % p == 0 or (1 - t) % p == 0:
                    bad_den += 1
                else:
                    S = edwards_add(P1, P2, a, d, p)
                    if not on_curve(S, a, d, p):
                        bad_on_curve += 1
        total_ordered_pairs += pairs
        zero_denominator_exceptions += bad_den
        addition_on_curve_failures += bad_on_curve
        violations += bad_den + bad_on_curve
        complete_curves_tested += 1
        out[f"c{idx}_p"] = p
        out[f"c{idx}_a"] = a
        out[f"c{idx}_d"] = d
        out[f"c{idx}_order"] = order
        out[f"c{idx}_ordered_pairs"] = pairs
        out[f"c{idx}_zero_denominators"] = bad_den
        out[f"c{idx}_addition_failures"] = bad_on_curve

    # Explicit incomplete control where d is a square and 1 + t vanishes.
    p = INCOMPLETE["p"]
    a = INCOMPLETE["a"]
    d = INCOMPLETE["d"]
    P1 = INCOMPLETE["p1"]
    P2 = INCOMPLETE["p2"]
    if not (p == 101 and is_prime(p) and p % 4 == 1):
        violations += 1
    if legendre(a, p) != 1 or legendre(d, p) != 1:
        violations += 1
    p1_on = on_curve(P1, a, d, p)
    p2_on = on_curve(P2, a, d, p)
    t_val = (d * P1[0] * P2[0] * P1[1] * P2[1]) % p
    dp_zero = ((1 + t_val) % p == 0)
    dm_zero = ((1 - t_val) % p == 0)
    if not (p1_on and p2_on and dp_zero):
        violations += 1

    out.update({
        "complete_curves_tested": complete_curves_tested,
        "complete_total_ordered_pairs": total_ordered_pairs,
        "complete_zero_denominator_exceptions": zero_denominator_exceptions,
        "complete_addition_on_curve_failures": addition_on_curve_failures,
        "incomplete_p": p,
        "incomplete_a": a,
        "incomplete_d": d,
        "incomplete_d_is_square": legendre(d, p) == 1,
        "incomplete_p1_x": P1[0],
        "incomplete_p1_y": P1[1],
        "incomplete_p2_x": P2[0],
        "incomplete_p2_y": P2[1],
        "incomplete_p1_on_curve": p1_on,
        "incomplete_p2_on_curve": p2_on,
        "incomplete_t_value": t_val,
        "incomplete_one_plus_t_zero": dp_zero,
        "incomplete_one_minus_t_zero": dm_zero,
        "incomplete_witness_exhibited": p1_on and p2_on and dp_zero,
    })
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and complete_curves_tested == len(COMPLETE_CURVES)
        and zero_denominator_exceptions == 0
        and addition_on_curve_failures == 0
        and out["incomplete_witness_exhibited"]
    )
    print(
        f"T-7919 twisted Edwards completeness: complete_curves={complete_curves_tested}/5 "
        f"pairs={total_ordered_pairs} zero_den={zero_denominator_exceptions} "
        f"add_fail={addition_on_curve_failures}; incomplete witness p={p} "
        f"P1={P1} P2={P2} 1+t=0:{dp_zero}; violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
