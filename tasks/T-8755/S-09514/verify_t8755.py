#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8755 (R411J0.1 / ECDLP.R411J0.H1).

Verifies the Velu 2-isogeny from E_{c^3} : y^2 = x^3 + c^3 (kernel (-c, 0)) to
E' : y^2 = x^3 + A'*x + B' with A' = -15*c^2, B' = 22*c^3 across all 9 curves
(p, c) in {1009, 2029, 4099} x {1, 2, 5}:
  1. Exact discriminant D' = 4*A'^3 + 27*B'^2 == -432*c^6 != 0 (mod p).
  2. Exact j-invariant j(E') = 1728*(4*A'^3)/D' == 54000 (mod p) and cleared
     1728*(4*A'^3) == 54000*D' (mod p).
  3. Exact point counts via Legendre symbol summation: |E'(F_p)| == |E_{c^3}(F_p)|.
  4. Exhaustive Velu 2-isogeny map check across 100% of non-kernel affine points
     P != (-c, 0) on E_{c^3}(F_p): phi_2(P) lies on E'(F_p), with every image
     point having fiber size 2 (confirming degree-2 isogeny).

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON.
"""
import json
import sys
import time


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


def legendre(a, p):
    v = pow(a % p, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def count_weierstrass(p, A, B):
    total = p + 1
    for x in range(p):
        total += legendre(x * x * x + A * x + B, p)
    return total


def enumerate_j0(p, b):
    sq_root = {}
    for y in range(1, (p + 1) // 2):
        sq_root[(y * y) % p] = y
    pts = []
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif rhs in sq_root:
            y = sq_root[rhs]
            pts.append((x, y))
            pts.append((x, p - y))
    return pts


def main():
    t0 = time.perf_counter()
    violations = 0
    primes = (1009, 2029, 4099)
    cs = (1, 2, 5)

    curves_tested = 0
    disc_ok_count = 0
    j_54000_ok_count = 0
    order_match_count = 0
    isogeny_curves_ok = 0
    total_nonkernel_pts = 0
    total_nonkernel_mapped_ok = 0
    total_fiber2_ok = 0

    out = {
        "task": "T-8755",
        "theorem": "ECDLP.R411J0.H1",
    }

    for p in primes:
        if not is_prime(p):
            violations += 1
        for c in cs:
            curves_tested += 1
            b = pow(c, 3, p)
            Ap = (-15 * c * c) % p
            Bp = (22 * pow(c, 3, p)) % p
            Dp = (4 * pow(Ap, 3, p) + 27 * pow(Bp, 2, p)) % p
            Dp_formula = (-432 * pow(c, 6, p)) % p
            if Dp == Dp_formula and Dp != 0:
                disc_ok_count += 1
            else:
                violations += 1

            lhs_j = (1728 * (4 * pow(Ap, 3, p))) % p
            rhs_j = (54000 * Dp) % p
            j_val = (lhs_j * pow(Dp, -1, p)) % p
            if lhs_j == rhs_j and j_val == (54000 % p):
                j_54000_ok_count += 1
            else:
                violations += 1

            ord_E = count_weierstrass(p, 0, b)
            ord_Ep = count_weierstrass(p, Ap, Bp)
            if ord_E == ord_Ep:
                order_match_count += 1
            else:
                violations += 1

            # Exhaustive 2-isogeny check on all non-kernel affine points of E_{c^3}
            pts = enumerate_j0(p, b)
            if len(pts) + 1 != ord_E:
                violations += 1
            ker_x = (-c) % p
            images = {}
            curve_map_bad = 0
            for x, y in pts:
                if x == ker_x and y == 0:
                    continue
                total_nonkernel_pts += 1
                u = (x + c) % p
                inv_u = pow(u, -1, p)
                inv_u2 = (inv_u * inv_u) % p
                X = ((x * x + c * x + 3 * c * c) % p * inv_u) % p
                Y = (y * ((x * x + 2 * c * x - 2 * c * c) % p) % p * inv_u2) % p
                if (Y * Y - (pow(X, 3, p) + Ap * X + Bp)) % p == 0:
                    total_nonkernel_mapped_ok += 1
                    images[(X, Y)] = images.get((X, Y), 0) + 1
                else:
                    curve_map_bad += 1
                    violations += 1

            fibers_ok = all(cnt == 2 for cnt in images.values())
            if fibers_ok:
                total_fiber2_ok += 1
            else:
                violations += 1
            if curve_map_bad == 0 and fibers_ok:
                isogeny_curves_ok += 1

            out[f"p{p}_c{c}_order"] = ord_E
            out[f"p{p}_c{c}_order_eq"] = (ord_E == ord_Ep)
            out[f"p{p}_c{c}_j_mod_p"] = j_val

    ok = (
        violations == 0
        and curves_tested == 9
        and disc_ok_count == 9
        and j_54000_ok_count == 9
        and order_match_count == 9
        and isogeny_curves_ok == 9
        and total_fiber2_ok == 9
        and total_nonkernel_mapped_ok == total_nonkernel_pts
    )
    out.update({
        "curves_tested": curves_tested,
        "disc_ok_count": disc_ok_count,
        "j_54000_ok_count": j_54000_ok_count,
        "order_match_count": order_match_count,
        "isogeny_curves_ok": isogeny_curves_ok,
        "total_fiber2_ok": total_fiber2_ok,
        "total_nonkernel_pts": total_nonkernel_pts,
        "total_nonkernel_mapped_ok": total_nonkernel_mapped_ok,
        "violations": violations,
        "ok": ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8755 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
