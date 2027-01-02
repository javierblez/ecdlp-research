#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11284 (ECDLP.R1149.H2).

Checks Pohlig-Hellman work conservation for N = h*r:
  hWr:  r <= c*Wr^2
  hWph: Wr + (Wcof + Ccrt) <= Wph
  implies
    r <= c*Wph^2
    r + c*(Wcof+Ccrt)^2 <= c*Wph^2
    N <= c*h*Wph^2.

Exhaustive small grid, deterministic random cases, identity checks, and
actual composite-cofactor order examples.  Flat timing-free scalar JSON.
"""
import json
import math
import random

SEED = 114902


def check(N, r, h, c, Wr, Wcof, Ccrt, Wph):
    if not (N == h * r
            and r <= c * Wr * Wr
            and Wr + (Wcof + Ccrt) <= Wph):
        return True, False
    ok1 = r <= c * Wph * Wph
    ok2 = r + c * (Wcof + Ccrt) ** 2 <= c * Wph * Wph
    ok3 = N <= c * h * Wph * Wph
    return bool(ok1 and ok2 and ok3), True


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


def main():
    grid = grid_ok = active = 0
    for c in range(0, 4):
        for h in range(0, 4):
            for r in range(0, 7):
                N = h * r
                for Wr in range(0, 5):
                    for Wcof in range(0, 3):
                        for Ccrt in range(0, 3):
                            base = Wr + Wcof + Ccrt
                            for ex in (0, 1, 2):
                                Wph = base + ex
                                ok, act = check(N, r, h, c, Wr, Wcof, Ccrt, Wph)
                                grid += 1
                                if ok:
                                    grid_ok += 1
                                if act:
                                    active += 1
    rng = random.Random(SEED)
    rnd = rnd_ok = rnd_active = 0
    for _ in range(5000):
        c = rng.randint(0, 2000)
        h = rng.randint(0, 1000)
        r = rng.randint(0, 2000)
        N = h * r
        # Choose Wr satisfying c*Wr^2 >= r sometimes.
        if c > 0 and rng.random() < 0.7:
            Wr = math.isqrt((r + c - 1) // c)
            if c * Wr * Wr < r:
                Wr += 1
            Wr += rng.randint(0, 5)
        else:
            Wr = rng.randint(0, 100)
        Wcof = rng.randint(0, 500)
        Ccrt = rng.randint(0, 500)
        Wph = Wr + Wcof + Ccrt + rng.randint(0, 50)
        ok, act = check(N, r, h, c, Wr, Wcof, Ccrt, Wph)
        rnd += 1
        if ok:
            rnd_ok += 1
        if act:
            rnd_active += 1
    # Algebraic identity checks.
    id_checks = id_ok = 0
    for Wr in (0, 1, 2, 5, 11):
        for Wcof in (0, 1, 3):
            for Ccrt in (0, 2, 7):
                R = Wcof + Ccrt
                for c in (0, 1, 2, 7):
                    id_checks += 1
                    if (c * Wr * Wr + c * R * R <=
                            c * (Wr + R) ** 2):
                        id_ok += 1
                    id_checks += 1
                    if c * (Wr + R) ** 2 == (
                            c * Wr * Wr + 2 * c * Wr * R + c * R * R):
                        id_ok += 1
                    id_checks += 1
                    if c * Wr * Wr + c * R * R == c * (Wr * Wr + R * R):
                        id_ok += 1
    # Actual N=h*r examples with prime r and composite/small cofactor h.
    order_checks = order_ok = 0
    for (r, h) in ((101, 1), (101, 2), (1009, 4), (9973, 6), (65537, 12)):
        if not is_prime(r):
            continue
        N = h * r
        for c in (1, 2, 3):
            Wr = math.isqrt((r + c - 1) // c)
            if c * Wr * Wr < r:
                Wr += 1
            for Wcof, Ccrt in ((0, 0), (17, 5), (100, 50)):
                Wph = Wr + Wcof + Ccrt
                ok, act = check(N, r, h, c, Wr, Wcof, Ccrt, Wph)
                if act:
                    order_checks += 1
                    if ok:
                        order_ok += 1
    out = {
        "task": "T-11284",
        "seed": SEED,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "grid_nontrivial_cases": active,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "random_nontrivial_cases": rnd_active,
        "identity_checks": id_checks,
        "identity_passed": id_ok,
        "order_example_checks": order_checks,
        "order_example_passed": order_ok,
        "violations": ((grid - grid_ok) + (rnd - rnd_ok) +
                       (id_checks - id_ok) + (order_checks - order_ok)),
        "ok": (grid == grid_ok and rnd == rnd_ok and
               id_checks == id_ok and order_checks == order_ok and
               grid > 0 and rnd > 0 and order_checks > 0),
    }
    print("T-11284 R1149.H2 Pohlig-Hellman work-conservation verifier")
    print(f"grid={grid}/{grid_ok} active={active} random={rnd}/{rnd_ok} "
          f"active_r={rnd_active} identity={id_ok}/{id_checks} "
          f"orders={order_ok}/{order_checks} violations={out['violations']} "
          f"ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
