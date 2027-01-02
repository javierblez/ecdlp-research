#!/usr/bin/env python3
"""Deterministic verifier for T-11083 (ECDLP.R1132.H2).

Pure-stdlib checks of:
  * Hasse-trace coupling (p+1-t)+(p+1+t)=2p+2 over integer grid/random;
  * cofactor conservation implication
      (c>=1, M_crt<=h_t<=c, M_crt*W_rem^2>=r, W_tot>=W_rem)
      => c*W_rem^2>=r and c*W_tot^2>=r.
Also numerically checks |E(F_p)|+|E^d(F_p)|=2p+2 for a small example.
"""
import json
import random


def check_arith(r, M, h, c, Wrem, Wtot):
    if not (c >= 1 and M <= h <= c and M * Wrem * Wrem >= r
            and Wtot >= Wrem):
        return True
    return c * Wrem * Wrem >= r and c * Wtot * Wtot >= r


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def point_count(a, b, p):
    s = 1
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        if v == 0:
            s += 1
        elif pow(v, (p - 1) // 2, p) == 1:
            s += 2
    return s


def main():
    coupling_cases = 0
    coupling_ok = 0
    for p in range(-20, 21):
        for t in range(-20, 21):
            coupling_cases += 1
            if (p + 1 - t) + (p + 1 + t) == 2 * p + 2:
                coupling_ok += 1
    rng = random.Random(113232)
    for _ in range(2000):
        p = rng.randint(-10**9, 10**9)
        t = rng.randint(-10**9, 10**9)
        coupling_cases += 1
        if (p + 1 - t) + (p + 1 + t) == 2 * p + 2:
            coupling_ok += 1

    arith_cases = 0
    arith_ok = 0
    for r in range(0, 50):
        for M in range(0, 6):
            for h in range(M, 7):
                for c in range(h, 9):
                    if c < 1:
                        continue
                    for Wrem in range(0, 8):
                        if M * Wrem * Wrem < r:
                            continue
                        for extra in (0, 1, 4):
                            Wtot = Wrem + extra
                            arith_cases += 1
                            if check_arith(r, M, h, c, Wrem, Wtot):
                                arith_ok += 1
    big_cases = 0
    big_ok = 0
    for _ in range(5000):
        r = rng.randint(0, 10**9)
        M = rng.randint(1, 10**5)
        h = rng.randint(M, M + 10**5)
        c = rng.randint(h, h + 10**5)
        Wrem = rng.randint(1, 10**6)
        if M * Wrem * Wrem < r:
            Wrem = int((r + M - 1) // M) ** 0.5 + 1
            while M * Wrem * Wrem < r:
                Wrem += 1
        Wtot = Wrem + rng.randint(0, 10**6)
        big_cases += 1
        if check_arith(r, M, h, c, Wrem, Wtot):
            big_ok += 1

    # Small real-curve twist-order sum example: p=101, E: y^2=x^3+x+1,
    # d=2 non-square mod 101; twist y^2=x^3+4x+8.
    p, a, b, d = 101, 1, 1, 2
    assert is_prime(p) and pow(d, (p - 1) // 2, p) == p - 1
    E = point_count(a, b, p)
    Ed = point_count((a * d * d) % p, (b * d ** 3) % p, p)
    t_ex = p + 1 - E
    twist_example_ok = (E + Ed == 2 * p + 2 and Ed == p + 1 + t_ex)

    summary = {
        "ok": (coupling_cases == coupling_ok
               and arith_cases == arith_ok
               and big_cases == big_ok and twist_example_ok),
        "coupling_cases_checked": coupling_cases,
        "coupling_cases_passed": coupling_ok,
        "cofactor_grid_cases_checked": arith_cases,
        "cofactor_grid_cases_passed": arith_ok,
        "large_samples_checked": big_cases,
        "large_samples_passed": big_ok,
        "twist_example_ok": twist_example_ok,
        "twist_example_p": p,
        "twist_example_E_order": E,
        "twist_example_Et_order": Ed,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
