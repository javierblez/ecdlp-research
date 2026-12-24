#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7846:
Hessian elliptic curves H_d: X^3 + Y^3 + Z^3 = 3*d*X*Y*Z (d^3 != 1),
Sylvester / Joye-Quisquater chord-tangent group law, order-3 subgroup at
infinity (Z = 0), and explicit AddEquiv to short Weierstrass curve
W_d: Y^2 = X^3 - 27*d*(d^3 + 8)*X + 54*(d^6 - 20*d^3 - 8).

Checks across 6 prime fields F_p (3 with p == 1 mod 3 containing cube roots
of unity -> cyclic order-3 subgroup at Z = 0, and 3 with p == 2 mod 3 ->
trivial Z = 0 subgroup {O}) and multiple parameters d with d^3 != 1.

Emits flat, timing-free ECDLP_RESULT_JSON. Makes no ECDLP complexity or
security claims.
"""

import json
import time

# 3 primes p == 1 (mod 3) and 3 primes p == 2 (mod 3), all > 3
PRIMES_1_MOD_3 = (37, 61, 109)
PRIMES_2_MOD_3 = (41, 59, 83)
ALL_PRIMES = PRIMES_1_MOD_3 + PRIMES_2_MOD_3


def norm_proj(pt, p: int):
    x, y, z = pt[0] % p, pt[1] % p, pt[2] % p
    assert (x, y, z) != (0, 0, 0)
    if z != 0:
        inv = pow(z, -1, p)
        return (x * inv % p, y * inv % p, 1)
    if y != 0:
        inv = pow(y, -1, p)
        return (x * inv % p, 1, 0)
    return (1, 0, 0)


def on_hessian(pt, d: int, p: int) -> bool:
    x, y, z = pt
    return (x * x * x + y * y * y + z * z * z - 3 * d * x * y * z) % p == 0


def hess_neg(pt, p: int):
    return norm_proj((pt[1], pt[0], pt[2]), p)


def sylvester_add(p1, p2, p: int):
    x1, y1, z1 = p1
    x2, y2, z2 = p2
    x3 = (y1 * y1 * x2 * z2 - y2 * y2 * x1 * z1) % p
    y3 = (x1 * x1 * y2 * z2 - x2 * x2 * y1 * z1) % p
    z3 = (z1 * z1 * x2 * y2 - z2 * z2 * x1 * y1) % p
    if (x3, y3, z3) == (0, 0, 0):
        return None
    return norm_proj((x3, y3, z3), p)


def jq_dbl(pt, p: int):
    x, y, z = pt
    x2 = (y * (z * z * z - x * x * x)) % p
    y2 = (x * (y * y * y - z * z * z)) % p
    z2 = (z * (x * x * x - y * y * y)) % p
    if (x2, y2, z2) == (0, 0, 0):
        return None
    return norm_proj((x2, y2, z2), p)


def weierstrass_params(d: int, p: int):
    d3 = pow(d, 3, p)
    a = (-27 * d * (d3 + 8)) % p
    b = (54 * (d3 * d3 - 20 * d3 - 8)) % p
    delta = (-16 * (4 * pow(a, 3, p) + 27 * b * b)) % p
    c4 = (-48 * a) % p
    return a, b, delta, c4


def on_weierstrass(wpt, a: int, b: int, p: int) -> bool:
    if wpt is None:
        return True
    u, v = wpt
    return (v * v - (u * u * u + a * u + b)) % p == 0


def w_add(q1, q2, a: int, p: int):
    if q1 is None:
        return q2
    if q2 is None:
        return q1
    u1, v1 = q1
    u2, v2 = q2
    if u1 == u2:
        if (v1 + v2) % p == 0:
            return None
        lam = ((3 * u1 * u1 + a) * pow((2 * v1) % p, -1, p)) % p
    else:
        lam = ((v2 - v1) * pow((u2 - u1) % p, -1, p)) % p
    u3 = (lam * lam - u1 - u2) % p
    v3 = (lam * (u1 - u3) - v1) % p
    return (u3, v3)


def w_neg(q, p: int):
    return None if q is None else (q[0], (-q[1]) % p)


def phi_map(pt, d: int, p: int):
    x, y, z = pt
    den = (x + y + d * z) % p
    if den == 0:
        return None
    d3m1 = (pow(d, 3, p) - 1) % p
    inv = pow(den, -1, p)
    u = (12 * d3m1 * z * inv - 9 * d * d) % p
    v = (36 * d3m1 * (x - y) * inv) % p
    return (u, v)


def psi_map(wpt, d: int, p: int):
    if wpt is None:
        return norm_proj((1, -1, 0), p)
    u, v = wpt
    d3m1 = (pow(d, 3, p) - 1) % p
    t = (u + 9 * d * d) % p
    base = (36 * d3m1 - 3 * d * t) % p
    x = (base + v) % p
    y = (base - v) % p
    z = (6 * t) % p
    return norm_proj((x, y, z), p)


def enumerate_hessian(d: int, p: int):
    pts = []
    # Z = 0 points: X^3 + Y^3 = 0
    for x in range(p):
        if (pow(x, 3, p) + 1) % p == 0:
            pts.append(norm_proj((x, 1, 0), p))
    # Z = 1 affine points: X^3 + Y^3 + 1 = 3*d*X*Y
    # Group by s = X + Y to enumerate in O(p) instead of O(p^2):
    # Actually p <= 109 so O(p^2) is ~10,000 iterations (< 2 ms)
    for x in range(p):
        x3_1 = (x * x * x + 1) % p
        for y in range(p):
            if (x3_1 + y * y * y - 3 * d * x * y) % p == 0:
                pts.append((x, y, 1))
    return pts


def main():
    t0 = time.monotonic()
    violations = 0

    curves_tested = 0
    disc_j_checks = 0
    bijection_checks = 0
    negation_checks = 0
    jq_dbl_checks = 0
    sylvester_add_checks = 0
    assoc_checks = 0
    inf_order3_curves = 0
    inf_trivial_curves = 0
    inf_3torsion_pts_verified = 0

    for p in ALL_PRIMES:
        # Test 3 distinct valid parameters d with d^3 != 1 mod p
        ds = []
        for cand in range(2, p):
            if (pow(cand, 3, p) - 1) % p != 0:
                ds.append(cand)
            if len(ds) == 3:
                break

        for d in ds:
            curves_tested += 1
            a, b, delta, c4 = weierstrass_params(d, p)
            d3m1 = (pow(d, 3, p) - 1) % p
            exp_delta = (80621568 * pow(d3m1, 3, p)) % p
            exp_j = (27 * pow(d, 3, p) * pow((pow(d, 3, p) + 8) % p, 3, p) % p
                     * pow(pow(d3m1, 3, p), -1, p)) % p
            got_j = (pow(c4, 3, p) * pow(delta, -1, p)) % p
            if delta != 0 and delta == exp_delta and got_j == exp_j:
                disc_j_checks += 1
            else:
                violations += 1

            pts = enumerate_hessian(d, p)
            zero_pt = norm_proj((1, -1, 0), p)
            if zero_pt not in pts or phi_map(zero_pt, d, p) is not None:
                violations += 1

            # Verify bijection, negation, and JQ doubling on ALL points of H_d
            w_pts = {}
            for pt in pts:
                w = phi_map(pt, d, p)
                if not on_weierstrass(w, a, b, p):
                    violations += 1
                if psi_map(w, d, p) != pt:
                    violations += 1
                else:
                    bijection_checks += 1
                w_pts[pt] = w

                if phi_map(hess_neg(pt, p), d, p) != w_neg(w, p):
                    violations += 1
                else:
                    negation_checks += 1

                dbl_pt = jq_dbl(pt, p)
                if dbl_pt is None or not on_hessian(dbl_pt, d, p) or phi_map(dbl_pt, d, p) != w_add(w, w, a, p):
                    violations += 1
                else:
                    jq_dbl_checks += 1

            # Verify Z = 0 subgroup is exact 3-torsion (size 3 when p = 1 mod 3, size 1 when p = 2 mod 3)
            inf_pts = [pt for pt in pts if pt[2] == 0]
            if p % 3 == 1:
                if len(inf_pts) == 3:
                    inf_order3_curves += 1
                else:
                    violations += 1
            else:
                if len(inf_pts) == 1:
                    inf_trivial_curves += 1
                else:
                    violations += 1
            for ipt in inf_pts:
                w = w_pts[ipt]
                w2 = w_add(w, w, a, p)
                w3 = w_add(w2, w, a, p)
                if w3 is not None:
                    violations += 1
                elif ipt != zero_pt and (w is None or w[0] != (-9 * d * d) % p or w2 != w_neg(w, p)):
                    violations += 1
                else:
                    inf_3torsion_pts_verified += 1

            # Verify Sylvester addition agreement & AddEquiv homomorphism on sample grid
            sample = pts[:20]
            for p1 in sample:
                for p2 in sample:
                    s = sylvester_add(p1, p2, p)
                    if s is not None:
                        if on_hessian(s, d, p) and phi_map(s, d, p) == w_add(w_pts[p1], w_pts[p2], a, p):
                            sylvester_add_checks += 1
                        else:
                            violations += 1

            # Verify associativity on transported Hessian group law across triples
            for i in range(min(5, len(sample))):
                for j in range(min(5, len(sample))):
                    for k in range(min(4, len(sample))):
                        p1, p2, p3 = sample[i], sample[j], sample[k]
                        lhs = psi_map(w_add(w_add(w_pts[p1], w_pts[p2], a, p), w_pts[p3], a, p), d, p)
                        rhs = psi_map(w_add(w_pts[p1], w_add(w_pts[p2], w_pts[p3], a, p), a, p), d, p)
                        if lhs == rhs:
                            assoc_checks += 1
                        else:
                            violations += 1

    elapsed = time.monotonic() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-7846 Hessian curves={curves_tested}, disc/j={disc_j_checks}/{curves_tested}, "
        f"bijection={bijection_checks}, neg={negation_checks}, jq_dbl={jq_dbl_checks}, "
        f"sylvester={sylvester_add_checks}, assoc={assoc_checks}, "
        f"inf_Z0_order3_curves={inf_order3_curves}, inf_Z0_trivial_curves={inf_trivial_curves}, "
        f"inf_3torsion_pts={inf_3torsion_pts_verified}, violations={violations}"
    )

    out = {
        "task": "T-7846",
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(ALL_PRIMES),
        "curves_tested": curves_tested,
        "disc_and_j_verified": disc_j_checks,
        "bijection_checks": bijection_checks,
        "negation_checks": negation_checks,
        "jq_doubling_checks": jq_dbl_checks,
        "sylvester_add_checks": sylvester_add_checks,
        "associativity_checks": assoc_checks,
        "inf_order3_curves_p1_mod3": inf_order3_curves,
        "inf_trivial_curves_p2_mod3": inf_trivial_curves,
        "inf_3torsion_pts_verified": inf_3torsion_pts_verified,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
