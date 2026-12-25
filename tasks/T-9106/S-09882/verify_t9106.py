#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9106 (ECDLP.R388.H2):
General Semaev f_3 discriminant identity and complete (E,twist)
irreducibility across 5 prime-field curves.

For 5 deterministic prime-field curves E_{a,b}: y^2 = x^3 + a*x + b
with nonsingular cubic g(x)=x^3+a*x+b and no rational 2-torsion
(g(x) != 0 for all x in F_p):
  - for every pair (x1,x2) in F_p^2, computes the quadratic
    discriminant of f3(x1,x2,X) directly and checks it equals
    16*g(x1)*g(x2) mod p;
  - verifies splitting over F_p iff Legendre(g(x1)*g(x2)) = +1,
    i.e. both x-coordinates on E (both quadratic residues) or both on
    the quadratic twist (both non-residues); mixed pairs are irreducible.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import sys
import time

SEED_NOTE = "deterministic"
PRIMES = (1009, 1013, 1019, 1021, 1031)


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


def legendre_table(p):
    exp = (p - 1) // 2
    leg = [0] * p
    for x in range(1, p):
        leg[x] = 1 if pow(x, exp, p) == 1 else -1
    return leg


def find_curve_no_2torsion(p, leg):
    for a in range(1, 100):
        for b in range(1, 100):
            if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                continue
            if all((pow(x, 3, p) + a * x + b) % p != 0 for x in range(p)):
                return a, b
    raise RuntimeError(f"no 2-torsion-free curve found for p={p}")


def main():
    t0 = time.perf_counter()
    violations = 0
    total_pairs = 0
    total_disc_ok = 0
    total_split_ok = 0
    total_mixed_irred = 0
    records = []
    for idx, p in enumerate(PRIMES):
        prime_ok = is_prime_trial(p)
        leg = legendre_table(p)
        a, b = find_curve_no_2torsion(p, leg)
        disc_curve = (4 * pow(a, 3, p) + 27 * b * b) % p
        g = [(pow(x, 3, p) + a * x + b) % p for x in range(p)]
        sgn = [leg[g[x]] for x in range(p)]
        no_2tor = all(sgn[x] != 0 for x in range(p))

        disc_ok = 0
        split_ok = 0
        mixed_irred = 0
        ee_count = 0
        tt_count = 0
        mixed_count = 0
        for x1 in range(p):
            g1 = g[x1]
            s1 = sgn[x1]
            for x2 in range(p):
                g2 = g[x2]
                s2 = sgn[x2]
                # Direct quadratic discriminant of f3(x1,x2,X):
                # A X^2 - 2 B X + C with A=(x1-x2)^2,
                # B=(x1+x2)(x1*x2+a)+2b, C=(x1*x2-a)^2-4b(x1+x2).
                d12 = (x1 - x2) % p
                A = (d12 * d12) % p
                B = ((x1 + x2) * (x1 * x2 + a) + 2 * b) % p
                C = ((x1 * x2 - a) ** 2 - 4 * b * (x1 + x2)) % p
                disc_direct = (4 * B * B - 4 * A * C) % p
                disc_formula = (16 * g1 * g2) % p
                if disc_direct == disc_formula:
                    disc_ok += 1
                else:
                    violations += 1
                # Splits iff discriminant is a square (including 0; here
                # nonzero because g(x1),g(x2) != 0). Legendre(disc)=+1 iff
                # s1*s2=+1: both on E (s=+1) or both on twist (s=-1).
                splits_from_disc = (leg[disc_direct] >= 0)
                both_same = (s1 * s2 == 1)
                if s1 == 1 and s2 == 1:
                    ee_count += 1
                elif s1 == -1 and s2 == -1:
                    tt_count += 1
                else:
                    mixed_count += 1
                if splits_from_disc == both_same:
                    split_ok += 1
                else:
                    violations += 1
                if (not splits_from_disc) and s1 * s2 == -1:
                    mixed_irred += 1
        p2 = p * p
        local_ok = (prime_ok and disc_curve != 0 and no_2tor
                    and disc_ok == p2 and split_ok == p2
                    and mixed_irred == mixed_count)
        if not local_ok:
            violations += 1
        total_pairs += p2
        total_disc_ok += disc_ok
        total_split_ok += split_ok
        total_mixed_irred += mixed_irred
        records.append((p, a, b, disc_curve, p2, disc_ok, split_ok,
                        ee_count, tt_count, mixed_count, mixed_irred,
                        local_ok))

    hyp_ok = (
        violations == 0 and len(records) == 5
        and total_disc_ok == total_pairs
        and total_split_ok == total_pairs
        and total_mixed_irred == sum(r[9] for r in records)
    )
    out = {
        "task": "T-9106",
        "primes": ",".join(str(p) for p in PRIMES),
        "curves_total": len(records),
        "total_pairs_tested": total_pairs,
        "all_prime_ok": all(is_prime_trial(p) for p in PRIMES),
        "all_nonsingular_no_2torsion_ok": all(r[3] != 0 for r in records),
        "disc_identity_pass": total_disc_ok,
        "disc_identity_total": total_pairs,
        "disc_identity_all_ok": total_disc_ok == total_pairs,
        "split_equiv_pass": total_split_ok,
        "split_equiv_all_ok": total_split_ok == total_pairs,
        "total_E_E_split_pairs": sum(r[7] for r in records),
        "total_twist_twist_split_pairs": sum(r[8] for r in records),
        "total_mixed_irreducible_pairs": total_mixed_irred,
        "total_mixed_pairs": sum(r[9] for r in records),
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "computation_ok": violations == 0,
        "hypothesis_verdict": "verified" if hyp_ok else "falsified",
        "ok": hyp_ok,
    }
    for i, rec in enumerate(records):
        p, a, b, disc_curve, p2, disc_ok, split_ok, ee, tt, mixed, mi, ok = rec
        out.update({
            f"p{i}": p,
            f"a{i}": a,
            f"b{i}": b,
            f"pairs{i}": p2,
            f"disc_ok{i}": disc_ok,
            f"split_ok{i}": split_ok,
            f"ee_split{i}": ee,
            f"tt_split{i}": tt,
            f"mixed_irred{i}": mi,
            f"ok{i}": ok,
        })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print("| p | a | b | pairs | disc ok | split equiv | EE | TT | "
          "mixed irred | ok |", file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
          file=sys.stderr)
    for rec in records:
        p, a, b, disc_curve, p2, disc_ok, split_ok, ee, tt, mixed, mi, ok = rec
        print(f"| {p} | {a} | {b} | {p2} | {disc_ok}/{p2} | "
              f"{split_ok}/{p2} | {ee} | {tt} | {mi}/{mixed} | {ok} |",
              file=sys.stderr)
    print(f"Completed T-9106 in {elapsed:.3f}s; pairs={total_pairs}, "
          f"disc_ok={total_disc_ok}, split_ok={total_split_ok}, "
          f"verdict={out['hypothesis_verdict']}, violations={violations}",
          file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if hyp_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
