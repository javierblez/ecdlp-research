#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-9138 (ECDLP.R391.H3):
Exact Edwards isogeny phi : E_d -> E'_{d-1,-1},
  X = 2*x*y / (y^2 - x^2),  Y = (1 - d*x^2*y^2) / (1 + d*x^2*y^2).

Across 6 prime-field complete Edwards curves E_d (d nonsquare) covering all
4 sign quadrants of (Legendre(-1, p), Legendre(1 - d, p)):
  (1009, 11) (+,+), (1009, 23) (+,-), (1013, 3) (+,-),
  (1019, 7)  (-,+), (1021, 2)  (+,+), (1031, 7) (-,-):
- certifies primality, nonsingularity, and nonsquare d;
- enumerates E_d(F_p) completely and verifies every finite image lies on
  E'_{d-1,-1}: (d - 1)*X^2 + Y^2 = 1 - X^2*Y^2;
- verifies phi(0, 1) = phi(0, -1) = (0, 1) AND enumerates the FULL kernel
  ker(phi) = {(0, 1), (0, -1), (1, 0), (-1, 0)} (size 4) plus uniform fiber
  size 4 across all affine image points and pole cosets (documenting that phi
  is a degree-4 isogeny, not a 2-isogeny; Phi_2(j(E_d), j(E'_{d-1,-1})) != 0
  on all 5 generic d != 2 curves);
- verifies exact separate infinity-point laws:
    domain_poles = 4 if leg(1 - d) == 1 else 0 (1 coset mapping 4-to-1 to a
      single infinity point with Y_0^2 = 1 - d),
    target_infinity_pts = 2*(leg(-1) == 1) + 2*(leg(1 - d) == 1) in {0, 2, 4};
- verifies exact Tate order equality #E'_{d-1,-1}(F_p) = #E_d(F_p) via the
  birational Montgomery model;
- verifies j(E'_{d-1,-1}) = j(E_{1-d}) on all 6 curves;
- verifies homomorphism phi(P + Q) = phi(P) + phi(Q) on 200 seeded pairs per
  curve (1,200/1,200 total).

Emits flat, timing-free ECDLP_RESULT_JSON on the last stdout line.
Finite arithmetic verification only; no ECDLP complexity/security claim.
"""
import json
import random
import sys
import time
from collections import Counter

SEED = 9138
CURVES = (
    (1009, 11),  # leg(-1)=+1, leg(1-d)=+1, target_inf=4, domain_poles=4
    (1009, 23),  # leg(-1)=+1, leg(1-d)=-1, target_inf=2, domain_poles=0
    (1013, 3),   # leg(-1)=+1, leg(1-d)=-1, target_inf=2, domain_poles=0
    (1019, 7),   # leg(-1)=-1, leg(1-d)=+1, target_inf=2, domain_poles=4
    (1021, 2),   # leg(-1)=+1, leg(1-d)=+1, target_inf=4, domain_poles=4 (j'=1728)
    (1031, 7),   # leg(-1)=-1, leg(1-d)=-1, target_inf=0, domain_poles=0
)
PAIRS_PER_CURVE = 200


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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_table(p):
    sq = [None] * p
    for y in range(p):
        v = (y * y) % p
        if sq[v] is None:
            sq[v] = y
    return sq


def enumerate_edwards(p, d, sq):
    pts = []
    for x in range(p):
        den = (1 - d * x * x) % p
        num = (1 - x * x) % p
        if den == 0:
            continue
        rhs = (num * pow(den, -1, p)) % p
        y = sq[rhs]
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (p - y) % p))
    return pts


def add_twisted_edwards(P, Q, a, d, p):
    x1, y1 = P
    x2, y2 = Q
    t = (d * x1 * x2 * y1 * y2) % p
    den1 = (1 + t) % p
    den2 = (1 - t) % p
    if den1 == 0 or den2 == 0:
        return None
    x3 = ((x1 * y2 + y1 * x2) * pow(den1, -1, p)) % p
    y3 = ((y1 * y2 - a * x1 * x2) * pow(den2, -1, p)) % p
    return (x3, y3)


def phi_map(P, d, p):
    x, y = P
    denx = (y * y - x * x) % p
    deny = (1 + d * x * x * y * y) % p
    if denx == 0 or deny == 0:
        return None
    X = (2 * x * y * pow(denx, -1, p)) % p
    Y = ((1 - d * x * x * y * y) * pow(deny, -1, p)) % p
    return (X, Y)


def full_order_via_montgomery(p, a, d):
    inv_den = pow((a - d) % p, -1, p)
    A = (2 * (a + d) * inv_den) % p
    B = (4 * inv_den) % p
    legB = legendre(B, p)
    total = p + 1
    for u in range(p):
        rhs = (pow(u, 3, p) + A * u * u + u) % p
        if rhs != 0:
            total += legendre(rhs, p) * legB
    return total


def affine_twisted_edwards_count(p, a, d):
    count = 0
    for x in range(p):
        den = (1 - d * x * x) % p
        num = (1 - a * x * x) % p
        if den == 0:
            if num == 0:
                count += p
        else:
            rhs = (num * pow(den, -1, p)) % p
            if rhs == 0:
                count += 1
            elif legendre(rhs, p) == 1:
                count += 2
    return count


def edwards_j(d, p):
    num = (16 * pow((d * d + 14 * d + 1) % p, 3, p)) % p
    den = (d * pow((1 - d) % p, 4, p)) % p
    return (num * pow(den, -1, p)) % p


def mont_j_from_twisted(a, d, p):
    inv_den = pow((a - d) % p, -1, p)
    A = (2 * (a + d) * inv_den) % p
    num = (256 * pow((A * A - 3) % p, 3, p)) % p
    den = (A * A - 4) % p
    return (num * pow(den, -1, p)) % p


def phi2_mod_p(j1, j2, p):
    return (
        pow(j1, 3, p) + pow(j2, 3, p)
        - (j1 * j1 % p) * (j2 * j2 % p)
        + 1488 * j1 * j2 * (j1 + j2)
        - 162000 * (j1 * j1 + j2 * j2)
        + 40773375 * j1 * j2
        + 8748000000 * (j1 + j2)
        - 157464000000000
    ) % p


def main():
    t0 = time.perf_counter()
    violations = 0
    quadrants_seen = set()
    generic_phi2_nonzero_count = 0

    out = {
        "task_id": "T-9138",
        "seed": SEED,
        "curves_total": len(CURVES),
        "pairs_per_curve": PAIRS_PER_CURVE,
        "all_prime_nonsingular_d_nonsquare_ok": True,
        "all_kernel_zero_pm1_ok": True,
        "all_full_kernel_size4_ok": True,
        "all_uniform_fiber4_ok": True,
        "all_image_on_target_ok": True,
        "all_pole_law_ok": True,
        "all_target_infinity_law_ok": True,
        "all_tate_order_equal_ok": True,
        "all_codomain_j_eq_j1md_ok": True,
        "all_homomorphism_pairs_ok": True,
        "total_domain_points": 0,
        "total_finite_images_checked": 0,
        "total_domain_poles": 0,
        "total_pairs_checked": 0,
        "total_pairs_ok": 0,
        "isogeny_true_degree": 4,
        "no_ecdlp_security_claim": True,
    }

    print(
        "| p | d | (leg(-1),leg(1-d)) | #E_d | #E' | #E'_aff | inf_t | poles | "
        "|ker| | fib | Phi2!=0 | hom |",
        file=sys.stderr,
    )
    print("|---:|---:|:---:|---:|---:|---:|---:|---:|---:|:---:|:---:|---:|", file=sys.stderr)

    for idx, (p, d) in enumerate(CURVES):
        prime_ok = is_prime_trial(p)
        d_ok = (d % p != 0 and d % p != 1 and legendre(d, p) == -1)
        sq = sqrt_table(p)
        pts = enumerate_edwards(p, d, sq)
        domain_order = len(pts)

        a_t = (d - 1) % p
        d_t = (p - 1) % p
        target_full = full_order_via_montgomery(p, a_t, d_t)
        target_affine = affine_twisted_edwards_count(p, a_t, d_t)
        target_inf = target_full - target_affine
        order_ok = (target_full == domain_order)

        leg_m1 = legendre(-1, p)
        leg_1md = legendre(1 - d, p)
        quadrants_seen.add((leg_m1, leg_1md))
        exp_target_inf = (2 if leg_m1 == 1 else 0) + (2 if leg_1md == 1 else 0)
        exp_domain_poles = 4 if leg_1md == 1 else 0
        target_inf_law_ok = (target_inf == exp_target_inf)

        # Kernel checks: both requested (0, +-1) and full preimage of (0, 1)
        ker_zero_pm1_ok = (
            phi_map((0, 1), d, p) == (0, 1)
            and phi_map((0, p - 1), d, p) == (0, 1)
        )
        full_ker = [P for P in pts if phi_map(P, d, p) == (0, 1)]
        exp_ker = {(0, 1), (0, p - 1), (1, 0), (p - 1, 0)}
        full_ker_ok = (set(full_ker) == exp_ker and len(full_ker) == 4)

        # Map every domain point and check curve membership, fibers, and pole coset
        finite_imgs = []
        pole_pts = []
        img_on_target_ok = True
        for P in pts:
            Q = phi_map(P, d, p)
            if Q is None:
                pole_pts.append(P)
            else:
                X, Y = Q
                if (a_t * X * X + Y * Y - 1 - d_t * X * X * Y * Y) % p != 0:
                    img_on_target_ok = False
                    violations += 1
                finite_imgs.append(Q)

        fiber_counts = Counter(finite_imgs)
        uniform_fib4_ok = (
            all(c == 4 for c in fiber_counts.values())
            and len(pole_pts) == exp_domain_poles
            and (len(fiber_counts) + (1 if pole_pts else 0)) * 4 == domain_order
        )

        # Verify pole coset law: when poles exist, they form 1 <(1,0)>-coset
        # with identical Y_0 satisfying Y_0^2 = 1 - d mod p
        pole_law_ok = (len(pole_pts) == exp_domain_poles)
        if pole_pts:
            x0, y0 = pole_pts[0]
            coset = {
                (x0, y0),
                (y0, (-x0) % p),
                ((-x0) % p, (-y0) % p),
                ((-y0) % p, x0),
            }
            y_vals = set()
            for x, y in pole_pts:
                deny = (1 + d * x * x * y * y) % p
                if (y * y - x * x) % p != 0 or deny == 0:
                    pole_law_ok = False
                else:
                    Y0 = ((1 - d * x * x * y * y) * pow(deny, -1, p)) % p
                    y_vals.add(Y0)
                    if (Y0 * Y0) % p != (1 - d) % p:
                        pole_law_ok = False
            if set(pole_pts) != coset or len(y_vals) != 1:
                pole_law_ok = False

        # Codomain j-invariant identity j(E'_{d-1,-1}) == j(E_{1-d}) and Phi_2 check
        j_dom = edwards_j(d, p)
        j_cod = mont_j_from_twisted(a_t, d_t, p)
        j_1md = edwards_j((1 - d) % p, p)
        cod_j_ok = (j_cod == j_1md)
        phi2_val = phi2_mod_p(j_dom, j_cod, p)
        if d != 2 and phi2_val != 0:
            generic_phi2_nonzero_count += 1

        # Seeded homomorphism checks (including kernel elements explicitly)
        rng = random.Random(SEED * 1000 + idx * 31 + p)
        special_pairs = [
            ((0, 1), (0, p - 1)),
            ((0, p - 1), (1, 0)),
            ((1, 0), (p - 1, 0)),
        ]
        checked = 0
        pair_ok = 0
        attempts = 0
        while checked < PAIRS_PER_CURVE and attempts < 10000:
            if attempts < len(special_pairs):
                P1, P2 = special_pairs[attempts]
            else:
                P1 = pts[rng.randrange(domain_order)]
                P2 = pts[rng.randrange(domain_order)]
            attempts += 1
            S = add_twisted_edwards(P1, P2, 1, d, p)
            if S is None:
                continue
            q1 = phi_map(P1, d, p)
            q2 = phi_map(P2, d, p)
            qs = phi_map(S, d, p)
            if q1 is None or q2 is None or qs is None:
                continue
            R = add_twisted_edwards(q1, q2, a_t, d_t, p)
            if R is None:
                continue
            checked += 1
            if R == qs:
                pair_ok += 1
            else:
                violations += 1

        local_ok = (
            prime_ok and d_ok and order_ok and target_inf_law_ok
            and ker_zero_pm1_ok and full_ker_ok and img_on_target_ok
            and uniform_fib4_ok and pole_law_ok and cod_j_ok
            and checked == PAIRS_PER_CURVE and pair_ok == checked
        )
        if not local_ok:
            violations += 1

        out["all_prime_nonsingular_d_nonsquare_ok"] &= (prime_ok and d_ok)
        out["all_kernel_zero_pm1_ok"] &= ker_zero_pm1_ok
        out["all_full_kernel_size4_ok"] &= full_ker_ok
        out["all_uniform_fiber4_ok"] &= uniform_fib4_ok
        out["all_image_on_target_ok"] &= img_on_target_ok
        out["all_pole_law_ok"] &= pole_law_ok
        out["all_target_infinity_law_ok"] &= target_inf_law_ok
        out["all_tate_order_equal_ok"] &= order_ok
        out["all_codomain_j_eq_j1md_ok"] &= cod_j_ok
        out["all_homomorphism_pairs_ok"] &= (pair_ok == checked == PAIRS_PER_CURVE)
        out["total_domain_points"] += domain_order
        out["total_finite_images_checked"] += len(finite_imgs)
        out["total_domain_poles"] += len(pole_pts)
        out["total_pairs_checked"] += checked
        out["total_pairs_ok"] += pair_ok

        out.update({
            f"p{idx}": p,
            f"d{idx}": d,
            f"order{idx}": domain_order,
            f"target_order{idx}": target_full,
            f"target_affine{idx}": target_affine,
            f"target_inf{idx}": target_inf,
            f"domain_poles{idx}": len(pole_pts),
            f"kernel_size{idx}": len(full_ker),
            f"distinct_affine_imgs{idx}": len(fiber_counts),
            f"j_dom{idx}": j_dom,
            f"j_cod{idx}": j_cod,
            f"phi2_nonzero{idx}": (phi2_val != 0),
            f"pairs_ok{idx}": pair_ok,
            f"ok{idx}": local_ok,
        })

        print(
            f"| {p} | {d} | ({leg_m1:+d},{leg_1md:+d}) | {domain_order} | "
            f"{target_full} | {target_affine} | {target_inf} | {len(pole_pts)} | "
            f"{len(full_ker)} | 4 | {phi2_val != 0} | {pair_ok}/{checked} |",
            file=sys.stderr,
        )

    out["quadrants_covered"] = len(quadrants_seen)
    out["generic_d_ne_2_phi2_nonzero_count"] = generic_phi2_nonzero_count
    all_ok = (
        violations == 0
        and len(quadrants_seen) == 4
        and generic_phi2_nonzero_count == 5
        and out["all_prime_nonsingular_d_nonsquare_ok"]
        and out["all_kernel_zero_pm1_ok"]
        and out["all_full_kernel_size4_ok"]
        and out["all_uniform_fiber4_ok"]
        and out["all_image_on_target_ok"]
        and out["all_pole_law_ok"]
        and out["all_target_infinity_law_ok"]
        and out["all_tate_order_equal_ok"]
        and out["all_codomain_j_eq_j1md_ok"]
        and out["all_homomorphism_pairs_ok"]
    )
    out["violations"] = violations
    out["computation_ok"] = all_ok
    out["ok"] = all_ok

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9138 in {elapsed:.3f}s; curves={len(CURVES)}, "
        f"quadrants={len(quadrants_seen)}/4, pairs={out['total_pairs_ok']}/{out['total_pairs_checked']}, "
        f"generic_phi2_nonzero={generic_phi2_nonzero_count}/5, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
