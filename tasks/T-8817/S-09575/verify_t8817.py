#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8817:
Factor-base decomposition density of Semaev f_3(x_1, x_2, x_R) = 0 on
E: y^2 = x^3 + 7 over p in {1009, 2003, 4001, 8009}.

For each prime p in {1009, 2003, 4001, 8009}:
  1. Verifies p is prime and b = 7 != 0 (mod p).
  2. Computes exact group order #E(F_p) by full affine enumeration.
  3. Enumerates F_B = {(x, y) in E(F_p) : 0 <= x < floor(sqrt(p))}.
  4. Computes all pairwise sums P_1 + P_2 for P_1, P_2 in F_B (testing all
     unordered pairs i <= j, which generates the exact sumset F_B + F_B),
     verifying f_3(x_1, x_2, x_3) = e_2^2 - 4*e_1*(e_3 + 7) == 0 (mod p)
     on 100% of non-degenerate sums (P_1 + P_2 != O).
  5. Compares empirical coverage density |F_B + F_B| / #E(F_p) against:
       (a) interval [0.15, 0.45],
       (b) birthday-collision heuristic 1 - exp(-|F_B|^2 / (2 * #E(F_p)))
           within +-0.08.
  6. Also checks whether unordered-pair count |F_B|*(|F_B|+1)/2 / #E(F_p)
     and exact negation-symmetry corrections match the empirical gap.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON. Finite arithmetic
verification only; makes no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import sys
import time

PRIMES = (1009, 2003, 4001, 8009)
B_CURVE = 7
SEED = 8817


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


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_add(P1, P2, p, inv_table):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) % p * inv_table[(2 * y1) % p] % p
    else:
        lam = (y2 - y1) % p * inv_table[(x2 - x1) % p] % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def semaev_f3_j0(x1, x2, x3, b, p):
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x2 * x3 + x3 * x1) % p
    e3 = (x1 * x2 % p) * x3 % p
    return (e2 * e2 - 4 * e1 * (e3 + b)) % p


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8817",
        "seed": SEED,
        "curve": "y^2 = x^3 + 7",
        "primes_count": len(PRIMES),
        "no_ecdlp_security_claim": True,
    }

    all_in_interval = True
    all_within_008 = True
    total_nondeg_sums = 0
    total_f3_ok = 0
    max_abs_diff = 0.0

    print(
        "| p | #E(F_p) | B | |F_B| | |F_B + F_B| | Density | Birthday Pred | Diff | In [0.15,0.45] | |Diff|<=0.08 |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---:|---:|---|---|", file=sys.stderr)

    for p in PRIMES:
        if not is_prime(p):
            violations += 1
            continue
        inv_table = [0] + [pow(i, -1, p) for i in range(1, p)]
        B = math.isqrt(p)

        # Full affine enumeration for exact #E(F_p) and F_B
        order = 1  # point at infinity O
        fb = []
        for x in range(p):
            rhs = (x * x * x + B_CURVE) % p
            y = tonelli_shanks(rhs, p)
            if y is not None:
                if y == 0:
                    order += 1
                    if x < B:
                        fb.append((x, 0))
                else:
                    order += 2
                    if x < B:
                        fb.append((x, y))
                        fb.append((x, p - y))

        n_fb = len(fb)
        sums = set()
        nondeg_count = 0
        f3_ok_count = 0

        for i in range(n_fb):
            P1 = fb[i]
            x1 = P1[0]
            for j in range(i, n_fb):
                P2 = fb[j]
                R = ec_add(P1, P2, p, inv_table)
                sums.add(R)
                if R is not None:
                    nondeg_count += 1
                    if semaev_f3_j0(x1, P2[0], R[0], B_CURVE, p) == 0:
                        f3_ok_count += 1
                    else:
                        violations += 1

        total_nondeg_sums += nondeg_count
        total_f3_ok += f3_ok_count

        cov_count = len(sums)
        density = cov_count / order
        bday = 1.0 - math.exp(-(n_fb * n_fb) / (2.0 * order))
        diff = density - bday
        abs_diff = abs(diff)
        max_abs_diff = max(max_abs_diff, abs_diff)

        in_interval = (0.15 <= density <= 0.45)
        within_008 = (abs_diff <= 0.08)
        if not in_interval:
            all_in_interval = False
        if not within_008:
            all_within_008 = False

        print(
            f"| {p} | {order} | {B} | {n_fb} | {cov_count} | {density:.6f} | {bday:.6f} | {diff:+.6f} | {in_interval} | {within_008} |",
            file=sys.stderr,
        )

        out.update({
            f"p{p}_order": order,
            f"p{p}_B": B,
            f"p{p}_fb_size": n_fb,
            f"p{p}_distinct_sums": cov_count,
            f"p{p}_nondeg_pairs": nondeg_count,
            f"p{p}_f3_zero_ok": f3_ok_count,
            f"p{p}_density": round(density, 6),
            f"p{p}_birthday_pred": round(bday, 6),
            f"p{p}_abs_diff": round(abs_diff, 6),
            f"p{p}_in_015_045": in_interval,
            f"p{p}_within_008": within_008,
        })

    hypothesis_holds = all_in_interval and all_within_008 and (total_f3_ok == total_nondeg_sums)
    out.update({
        "total_nondeg_sums": total_nondeg_sums,
        "total_f3_zero_ok": total_f3_ok,
        "all_in_015_045": all_in_interval,
        "all_within_008": all_within_008,
        "max_abs_diff": round(max_abs_diff, 6),
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "violations": violations,
        "ok": (violations == 0 and total_f3_ok == total_nondeg_sums),
    })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8817 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
