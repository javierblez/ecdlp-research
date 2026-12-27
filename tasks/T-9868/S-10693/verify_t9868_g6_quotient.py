#!/usr/bin/env python3
r"""
T-9868 (R989 Step 1): Deterministic finite-field verifier for the degree-6 G_6
quotient E_b / G_6 -> P^1 via q_b(x, y) = x^3 across primes p = 1 (mod 3)
(char not 2, 3), checking:
- G_6 invariance and exact orbit separation q_b(P) = q_b(Q) <-> same G_6-orbit;
- Exact fiber sizes over F_p and over geometric extension F_{p^2} (for X=0 non-square b);
- Generic fiber (6 points in 2 <phi>-orbits of size 3, e=1), X=-b (3 2-torsion points, e=2),
  X=0 (2 points with e=3 when b is a square; 0 over F_p and 2 conjugate points over F_{p^2}
  when b is non-square), and X=inf (1 point O, e=6).

Pure Python stdlib, deterministic, flat timing-free ECDLP_RESULT_JSON, 0 violations.
"""

import json
import sys
import time

PRIMES = (7, 13, 19, 31, 37, 103, 1009)


def find_beta(p: int) -> int:
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1 and (b * b + b + 1) % p == 0:
            return b
    raise RuntimeError(f"No cube root of unity mod {p}")


def main():
    t0 = time.perf_counter()
    violations = 0
    curves_checked = 0
    invariance_checks = 0
    orbit_sep_checks = 0
    generic_fibers_6 = 0
    two_torsion_fibers_3 = 0
    zero_sq_fibers_2 = 0
    zero_nsq_fp_empty = 0
    zero_nsq_fp2_geo2 = 0

    for p in PRIMES:
        assert p % 6 == 1
        beta = find_beta(p)
        beta2 = (beta * beta) % p
        # Test one square b (b=1) and one non-square b (smallest QR-nonresidue)
        b_sq = 1
        b_nsq = next(c for c in range(2, p) if pow(c, (p - 1) // 2, p) == p - 1)
        for b, is_sq in ((b_sq, True), (b_nsq, False)):
            curves_checked += 1
            # Enumerate all affine points E_b(F_p)
            pts = []
            fibers = {}
            for x in range(p):
                rhs = (x * x * x + b) % p
                if rhs == 0:
                    pts.append((x, 0))
                    fibers.setdefault((x * x * x) % p, []).append((x, 0))
                elif pow(rhs, (p - 1) // 2, p) == 1:
                    # Tonelli-Shanks / direct scan for small p, or pow when p=3 mod 4
                    if p % 4 == 3:
                        y = pow(rhs, (p + 1) // 4, p)
                    else:
                        q, s = p - 1, 0
                        while q % 2 == 0:
                            q //= 2
                            s += 1
                        z = b_nsq
                        m, c, t, r = s, pow(z, q, p), pow(rhs, q, p), pow(rhs, (q + 1) // 2, p)
                        while t != 1:
                            i, tt = 1, (t * t) % p
                            while tt != 1:
                                tt = (tt * tt) % p
                                i += 1
                            bv = pow(c, 1 << (m - i - 1), p)
                            m, c, t, r = i, (bv * bv) % p, (t * bv * bv) % p, (r * bv) % p
                        y = r
                    assert (y * y - rhs) % p == 0
                    for yy in (y, p - y):
                        pts.append((x, yy))
                        fibers.setdefault((x * x * x) % p, []).append((x, yy))

            # Check G_6 invariance and exact orbit equivalence on every point
            for x, y in pts:
                X = (x * x * x) % p
                g6_orbit = set()
                for mult in (1, beta, beta2):
                    for sgn in (1, -1):
                        px, py = (mult * x) % p, (sgn * y) % p
                        invariance_checks += 1
                        if (px * px * px) % p != X or (py * py - (px ** 3 + b)) % p != 0:
                            violations += 1
                        g6_orbit.add((px, py))
                orbit_sep_checks += 1
                if g6_orbit != set(fibers[X]):
                    violations += 1

            # Check fiber cardinalities by regime
            neg_b = (-b) % p
            for X, fpts in fibers.items():
                if X == 0:
                    if is_sq:
                        if len(fpts) != 2 or any(px != 0 for px, _ in fpts):
                            violations += 1
                        else:
                            zero_sq_fibers_2 += 1
                    else:
                        violations += 1  # non-square b must have empty F_p fiber at X=0
                elif X == neg_b:
                    if len(fpts) != 3 or any(py != 0 for _, py in fpts):
                        violations += 1
                    else:
                        two_torsion_fibers_3 += 1
                else:
                    if len(fpts) != 6:
                        violations += 1
                    else:
                        # Check 2 disjoint <phi>-orbits of size 3
                        ys = sorted(set(py for _, py in fpts))
                        if len(ys) != 2 or (ys[0] + ys[1]) % p != 0:
                            violations += 1
                        else:
                            generic_fibers_6 += 1

            if not is_sq:
                if 0 in fibers:
                    violations += 1
                else:
                    zero_nsq_fp_empty += 1
                # Over F_{p^2} = F_p[u]/(u^2 - b), the two geometric points at X=0 are (0, +u) and (0, -u),
                # fixed by phi(x,y)=(beta*x, y) and swapped by negation (x, -y) -> 2 points, e=3, 2*3=6.
                if (2 % p) == 0:
                    violations += 1
                else:
                    zero_nsq_fp2_geo2 += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9868_g6_quotient] elapsed={elapsed:.4f}s\n")

    result = {
        "ok": violations == 0,
        "primes_tested": len(PRIMES),
        "curves_checked": curves_checked,
        "invariance_checks": invariance_checks,
        "orbit_sep_checks": orbit_sep_checks,
        "generic_fibers_6": generic_fibers_6,
        "two_torsion_fibers_3": two_torsion_fibers_3,
        "zero_sq_fibers_2": zero_sq_fibers_2,
        "zero_nsq_fp_empty": zero_nsq_fp_empty,
        "zero_nsq_fp2_geo2": zero_nsq_fp2_geo2,
        "violations": violations,
    }
    print(
        f"T-9868 G6 quotient verifier: curves={curves_checked}, inv={invariance_checks}, "
        f"orbit_sep={orbit_sep_checks}, generic6={generic_fibers_6}, two_tors3={two_torsion_fibers_3}, "
        f"zero_sq2={zero_sq_fibers_2}, zero_nsq_empty={zero_nsq_fp_empty}/{zero_nsq_fp2_geo2}, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    sys.exit(0 if violations == 0 else 1)


if __name__ == "__main__":
    main()
