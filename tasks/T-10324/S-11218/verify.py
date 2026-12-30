#!/usr/bin/env python3
"""Independent deterministic verifier for ECDLP.R1100.H1.

Checks:
  (a) r <= S*T and S <= P  =>  4*r <= (P+T)^2
  (b) r <= S*T^2 and S <= P => 27*r <= 4*(P+T)^3
on an exhaustive small grid and seeded random samples, plus exact checks of
the two polynomial identities used in the Lean proof.
Final stdout line is a compact JSON object.
"""
import random


def check_identity_sample():
    for S in range(0, 30):
        for T in range(0, 30):
            lhs_q = (S + T) ** 2 - 4 * S * T
            rhs_q = (S - T) ** 2
            assert lhs_q == rhs_q, ("quadratic identity", S, T, lhs_q, rhs_q)
            lhs_c = 4 * (S + T) ** 3 - 27 * S * T * T
            rhs_c = (S + 4 * T) * (2 * S - T) ** 2
            assert lhs_c == rhs_c, ("cubic identity", S, T, lhs_c, rhs_c)


def main():
    check_identity_sample()
    checks = 0

    # Exhaustive small grid.
    for P in range(0, 14):
        for S in range(0, P + 1):
            for T in range(0, 10):
                lim1 = S * T
                lim2 = S * T * T
                lim = max(lim1, lim2)
                for r in range(0, lim + 1):
                    # Clause (a) when its hypothesis holds.
                    if r <= lim1:
                        assert 4 * r <= (P + T) ** 2, ("a", P, S, T, r)
                    # Clause (b) when its hypothesis holds.
                    if r <= lim2:
                        assert 27 * r <= 4 * (P + T) ** 3, ("b", P, S, T, r)
                    checks += 1

    # Seeded random large samples.
    rng = random.Random(20261230)
    for _ in range(50000):
        P = rng.randint(0, 10 ** 6)
        S = rng.randint(0, P)
        T = rng.randint(0, 10 ** 3)
        r = rng.randint(0, S * T * T)
        if r <= S * T:
            assert 4 * r <= (P + T) ** 2, ("a-rand", P, S, T, r)
        assert 27 * r <= 4 * (P + T) ** 3, ("b-rand", P, S, T, r)
        checks += 1

    print("ECDLP_RESULT_JSON: {\"ok\": true, \"checks\": %d}" % checks)


if __name__ == "__main__":
    main()
