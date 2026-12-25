#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9066 (ECDLP.R959.H2):
soundness of G_6-folded class-collision discrete-log extraction.

Works modulo the small prime r = 1009 (r = 1 mod 3, with primitive cube
root of unity lambda) and the six GLV units
{1, -1, lambda, -lambda, lambda^2, -lambda^2}.  Tests:
  - 250 deterministic non-degenerate collisions constructed with random
    hidden n, scalar pairs, and unit u with u*b_i - b_j != 0; verifies
    n = (a_j - u*a_i) * (u*b_i - b_j)^{-1} mod r every time;
  - 100 deterministic degenerate cases (u*b_i = b_j, a_j = u*a_i);
    verifies the collision holds identically for multiple n, the
    denominator is zero, and the trivial self-collision pair condition
    holds;
  - verifies the degenerate branch never fires on non-degenerate cases.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9066
R = 1009
N_NONDEG = 250
N_DEG = 100


def is_prime_trial(n):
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
    t0 = time.perf_counter()
    r = R
    violations = 0
    prime_ok = is_prime_trial(r)
    r_mod3 = r % 3
    if not (prime_ok and r_mod3 == 1):
        violations += 1

    lam = None
    for x in range(2, r):
        if (x * x + x + 1) % r == 0:
            lam = x
            break
    lam_ok = (lam is not None and
              (lam * lam + lam + 1) % r == 0 and
              pow(lam, 3, r) == 1 and lam != 1)
    if not lam_ok:
        violations += 1
        lam = 0
    units = [1, (-1) % r, lam, (-lam) % r,
             lam * lam % r, (-(lam * lam)) % r]
    # Exact check of all six units as roots of x^6=1 with distinctness.
    units_ok = (len(set(units)) == 6 and
                all(pow(u, 6, r) == 1 for u in units))
    if not units_ok:
        violations += 1

    rng = random.Random(SEED)
    nondeg_total = 0
    nondeg_ok = 0
    spurious_deg = 0
    for _ in range(N_NONDEG):
        u = rng.choice(units)
        n = rng.randrange(0, r)
        ai = rng.randrange(0, r)
        bi = rng.randrange(0, r)
        bj = rng.randrange(0, r)
        d = (u * bi - bj) % r
        if d == 0:
            bj = (bj + 1) % r
            d = (u * bi - bj) % r
        # Construct genuine collision: a_j = u*a_i + n*(u*b_i - b_j).
        aj = (u * ai + n * d) % r
        nondeg_total += 1
        collision = ((aj + n * bj - u * (ai + n * bi)) % r == 0)
        # Degenerate condition u*bi == bj must not hold here.
        if (u * bi - bj) % r == 0:
            spurious_deg += 1
        if collision and d != 0:
            n_rec = ((aj - u * ai) % r) * pow(d, -1, r) % r
            if n_rec == n:
                nondeg_ok += 1
            else:
                violations += 1
        else:
            violations += 1

    deg_total = 0
    deg_ok = 0
    for _ in range(N_DEG):
        u = rng.choice(units)
        ai = rng.randrange(0, r)
        bi = rng.randrange(0, r)
        bj = (u * bi) % r
        aj = (u * ai) % r
        deg_total += 1
        # Collision holds for every n (test several including random).
        n1 = rng.randrange(0, r)
        n2 = (n1 + 1) % r
        collision_all = all(
            (aj + nn * bj - u * (ai + nn * bi)) % r == 0
            for nn in (0, 1, n1, n2)
        )
        d = (u * bi - bj) % r
        pair_ok = (aj == (u * ai) % r and bj == (u * bi) % r)
        if collision_all and d == 0 and pair_ok:
            deg_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and prime_ok and r_mod3 == 1 and lam_ok and units_ok
        and nondeg_total == N_NONDEG
        and nondeg_ok == N_NONDEG
        and spurious_deg == 0
        and deg_total == N_DEG
        and deg_ok == N_DEG
    )
    out = {
        "task_id": "T-9066",
        "seed": SEED,
        "r": r,
        "r_mod3": r_mod3,
        "prime_ok": prime_ok,
        "lambda": lam,
        "lambda_root_ok": lam_ok,
        "glv_units": ",".join(str(u) for u in units),
        "glv_units_six_distinct_ok": units_ok,
        "nondegenerate_cases": nondeg_total,
        "nondegenerate_extraction_ok": nondeg_ok,
        "spurious_degenerate_branch_count": spurious_deg,
        "degenerate_cases": deg_total,
        "degenerate_no_info_ok": deg_ok,
        "total_cases": nondeg_total + deg_total,
        "at_least_200_cases_ok": nondeg_total + deg_total >= 200,
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9066 in {elapsed:.3f}s; r={r}, lambda={lam}, "
        f"nondeg={nondeg_ok}/{nondeg_total}, spurious_deg={spurious_deg}, "
        f"deg={deg_ok}/{deg_total}, verdict={out['hypothesis_verdict']}, "
        f"violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
