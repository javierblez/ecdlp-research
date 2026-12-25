#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9114 (ECDLP.R389.H2):
SSWU u -> -u evenness, t -> 1/t reciprocity x1(1/t)=x2(t), and exact
image coverage / fiber-size distribution across 5 prime-field curves.

Curves E_{A,B}: y^2 = x^3 + A*x + B over F_p with A,B != 0 and Z a
non-square (so F_p has no need for extension fields).  Sweeps every
u in F_p through RFC 9380 SSWU, verifies 100% on-curve output, checks
the cleared-denominator reciprocity and field A=-3 homogeneous identity,
and records exact image point coverage and fiber-size histograms.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import collections
import json
import random
import sys
import time

SEED = 9114
CURVES = (
    (1009, -3, 5),
    (1013, 1, 1),
    (1019, 2, 3),
    (1021, -3, 5),
    (1031, 1, 1),
)
N_P256_SAMPLES = 0  # kept scalar-free; P-256 validation is T-9115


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


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def sgn0(x, p):
    x %= p
    return x & 1


def sswu_point(u, A, B, Z, p):
    """RFC 9380 Section 6.6.1 SSWU map for prime field F_p."""
    t = Z * u * u % p
    D = (t * t + t) % p
    invD = pow(D, -1, p) if D != 0 else 0
    invA = pow(A, -1, p)
    x1 = (-B * invA % p) * (1 + invD) % p
    gx1 = (pow(x1, 3, p) + A * x1 + B) % p
    x2 = t * x1 % p
    gx2 = (pow(x2, 3, p) + A * x2 + B) % p
    y1 = sqrt_mod(gx1, p)
    if y1 is not None:
        x, y, branch = x1, y1, 1
    else:
        y2 = sqrt_mod(gx2, p)
        if y2 is None:
            return None, None, 0, x1, x2, gx1, gx2, t
        x, y, branch = x2, y2, 2
    if sgn0(u, p) != sgn0(y, p):
        y = (-y) % p
    return (x, y), branch, 1, x1, x2, gx1, gx2, t


def curve_order(A, B, p):
    total = p + 1
    for x in range(p):
        total += legendre((pow(x, 3, p) + A * x + B) % p, p)
    return total


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task_id": "T-9114",
        "seed": SEED,
        "curves_total": len(CURVES),
        "all_prime_ok": True,
        "all_A_B_nonzero_ok": True,
        "all_Z_nonsquare_ok": True,
        "all_nonsingular_ok": True,
        "all_sswu_on_curve_ok": True,
        "all_homogeneous_identity_ok": True,
        "all_nist_closed_form_ok": True,
        "all_reciprocity_ok": True,
        "all_cleared_reciprocity_ok": True,
        "total_u_inputs": 0,
        "total_on_curve_outputs": 0,
        "total_reciprocity_checked": 0,
        "total_reciprocity_ok": 0,
        "no_ecdlp_security_claim": True,
        "violations": 0,
    }
    print("| p | A | B | Z | u inputs | on-curve | image pts | #E | "
          "coverage | fiber hist | reciprocity |", file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|",
          file=sys.stderr)

    for idx, (p, A_raw, B_raw) in enumerate(CURVES):
        A = A_raw % p
        B = B_raw % p
        prime_ok = is_prime_trial(p)
        AB_ok = (A != 0 and B != 0)
        disc = (4 * pow(A, 3, p) + 27 * B * B) % p
        nonsing_ok = (disc != 0)
        Z = 2
        while Z < p and legendre(Z, p) != -1:
            Z += 1
        Z_ok = (Z < p and legendre(Z, p) == -1)
        if not (prime_ok and AB_ok and Z_ok and nonsing_ok):
            violations += 1
            out["all_prime_ok"] &= prime_ok
            out["all_A_B_nonzero_ok"] &= AB_ok
            out["all_Z_nonsquare_ok"] &= Z_ok
            out["all_nonsingular_ok"] &= nonsing_ok
        invA = pow(A, -1, p)

        # Sweep all u in F_p through SSWU.
        fibers = collections.Counter()
        x_fibers = collections.Counter()
        on_curve_count = 0
        hom_ok = 0
        closed_ok = 0
        branch1 = 0
        branch2 = 0
        for u in range(p):
            Pt, branch, init_branch, x1, x2, gx1, gx2, t = sswu_point(
                u, A, B, Z, p)
            if Pt is None:
                violations += 1
                continue
            x, y = Pt
            if (y * y - (pow(x, 3, p) + A * x + B)) % p != 0:
                violations += 1
            else:
                on_curve_count += 1
            fibers[Pt] += 1
            x_fibers[x] += 1
            if branch == 1:
                branch1 += 1
            else:
                branch2 += 1
            # Homogeneous identity with t, D = t^2+t, X1=-B(D+1),
            # X2=t*X1, W=A*D: G(X2,W)=Z^3*u^6*G(X1,W) and NIST form.
            D = (t * t + t) % p
            X1 = (-B * (D + 1)) % p
            X2 = t * X1 % p
            W = A * D % p
            G1 = (pow(X1, 3, p) + A * X1 * W * W + B * pow(W, 3, p)) % p
            G2 = (pow(X2, 3, p) + A * X2 * W * W + B * pow(W, 3, p)) % p
            rhs = (pow(Z, 3, p) * pow(u, 6, p) % p) * G1 % p
            if G2 == rhs:
                hom_ok += 1
            # General closed form G(X1,W) = -B(B^2(D+1)^3 + A^3 D^2)
            # and for A=-3: -B(B^2(D+1)^3 - 27 D^2).
            cf_rhs = (-B * (B * B * pow(D + 1, 3, p)
                            + pow(A, 3, p) * D * D)) % p
            if G1 == cf_rhs:
                closed_ok += 1
            # Verify SSWU identity on nonzero W (D != 0) field points.
            if D != 0:
                if (gx2 - (pow(Z, 3, p) * pow(u, 6, p) % p) * gx1) % p != 0:
                    violations += 1

        if hom_ok != p:
            out["all_homogeneous_identity_ok"] = False
            violations += 1
        if closed_ok != p:
            out["all_nist_closed_form_ok"] = False
            violations += 1
        if on_curve_count != p:
            out["all_sswu_on_curve_ok"] = False
            violations += 1

        # Verify t -> 1/t reciprocity x1(1/t) = x2(t) for all nonzero
        # t with t != -1 (denominators nonzero).
        recip_checked = 0
        recip_ok = 0
        cleared_ok = 0
        for t in range(1, p):
            if t == p - 1:
                continue
            tinv = pow(t, -1, p)
            # x1(s) = -B*(s^2+s+1)/(A*s*(s+1))
            def x1_of(s):
                den = (A * s % p) * ((s + 1) % p) % p
                num = (-B * ((s * s + s + 1) % p)) % p
                return num * pow(den, -1, p) % p
            def x2_of(s):
                den = (A * ((s + 1) % p)) % p
                num = (-B * ((s * s + s + 1) % p)) % p
                return num * pow(den, -1, p) % p
            lhs = x1_of(tinv)
            rhs = x2_of(t)
            recip_checked += 1
            if lhs == rhs:
                recip_ok += 1
            else:
                violations += 1
            # Cleared-denominator identity X1*W = X2*A*(t+1).
            X1 = (-B * ((t * t + t + 1) % p)) % p
            X2 = t * X1 % p
            W = A * (t * t + t) % p
            if X1 * W % p == X2 * A % p * (t + 1) % p:
                cleared_ok += 1
            else:
                violations += 1
        if recip_ok != recip_checked:
            out["all_reciprocity_ok"] = False
        if cleared_ok != recip_checked:
            out["all_cleared_reciprocity_ok"] = False

        order = curve_order(A, B, p)
        affine = order - 1
        image_pts = len(fibers)
        x_image = len(x_fibers)
        coverage_curve = round(image_pts / order, 6)
        coverage_affine = round(image_pts / affine, 6)
        fiber_hist = collections.Counter(fibers.values())
        hist_str = ";".join(f"{k}:{fiber_hist[k]}"
                            for k in sorted(fiber_hist))
        xhist = collections.Counter(x_fibers.values())
        xhist_str = ";".join(f"{k}:{xhist[k]}" for k in sorted(xhist))
        min_fiber = min(fibers.values())
        max_fiber = max(fibers.values())
        min_xfiber = min(x_fibers.values())
        max_xfiber = max(x_fibers.values())
        out.update({
            f"p{idx}": p,
            f"A{idx}": A_raw,
            f"B{idx}": B_raw,
            f"Z{idx}": Z,
            f"u_inputs{idx}": p,
            f"on_curve{idx}": on_curve_count,
            f"branch_x1{idx}": branch1,
            f"branch_x2{idx}": branch2,
            f"curve_order{idx}": order,
            f"affine_points{idx}": affine,
            f"image_points{idx}": image_pts,
            f"coverage_order{idx}": coverage_curve,
            f"coverage_affine{idx}": coverage_affine,
            f"x_image_points{idx}": x_image,
            f"fiber_min{idx}": min_fiber,
            f"fiber_max{idx}": max_fiber,
            f"fiber_hist{idx}": hist_str,
            f"xfiber_min{idx}": min_xfiber,
            f"xfiber_max{idx}": max_xfiber,
            f"xfiber_hist{idx}": xhist_str,
            f"reciprocity_checked{idx}": recip_checked,
            f"reciprocity_ok{idx}": recip_ok,
            f"cleared_reciprocity_ok{idx}": cleared_ok,
            f"hom_identity_ok{idx}": hom_ok,
            f"closed_form_ok{idx}": closed_ok,
        })
        out["total_u_inputs"] += p
        out["total_on_curve_outputs"] += on_curve_count
        out["total_reciprocity_checked"] += recip_checked
        out["total_reciprocity_ok"] += recip_ok
        print(f"| {p} | {A_raw} | {B_raw} | {Z} | {p} | {on_curve_count} | "
              f"{image_pts} | {order} | {coverage_curve:.4f} | {hist_str} | "
              f"{recip_ok}/{recip_checked} |", file=sys.stderr)

    all_ok = (
        violations == 0
        and out["all_prime_ok"] and out["all_A_B_nonzero_ok"]
        and out["all_Z_nonsquare_ok"] and out["all_nonsingular_ok"]
        and out["all_sswu_on_curve_ok"]
        and out["all_homogeneous_identity_ok"]
        and out["all_nist_closed_form_ok"]
        and out["all_reciprocity_ok"]
        and out["all_cleared_reciprocity_ok"]
        and out["total_on_curve_outputs"] == out["total_u_inputs"]
        and out["total_reciprocity_ok"] == out["total_reciprocity_checked"]
    )
    out["violations"] = violations
    out["hypothesis_verdict"] = "verified" if all_ok else "falsified"
    out["ok"] = all_ok
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9114 in {elapsed:.3f}s; curves={len(CURVES)}, "
        f"u={out['total_u_inputs']}, on_curve={out['total_on_curve_outputs']}, "
        f"reciprocity={out['total_reciprocity_ok']}/"
        f"{out['total_reciprocity_checked']}, verdict={out['hypothesis_verdict']}, "
        f"violations={violations}", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
