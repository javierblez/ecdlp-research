#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8561 (ECDLP.R1029.H2):
Huff unified doubling and Weierstrass birational equivalence
H_{a,b}: a*x*(y^2-1)=b*y*(x^2-1)  <->  E_{a,b}: v^2=u*(u+a^2)*(u+b^2).

Exhaustively verifies across (p,a,b,r) in {(1009,1,23,131),
(2029,1,6,257), (4099,1,18,509)}:
  - |E_{a,b}(F_p)| = 8*r and |H_{a,b}(F_p)| + 3 = 8*r;
  - forward map psi(u,v)=(b*(u+a^2)/v, a*(u+b^2)/v) lands on H for all
    7,164 affine v!=0 points and is a bijection onto H \\ {(0,0)};
  - inverse map psi_inv(x,y)=(a*b*(a*y-b*x)/(a*x-b*y),
    a*b*(a^2-b^2)/(a*x-b*y)) lands on E (v!=0) for all 7,164 H\\{(0,0)};
  - both round-trip compositions psi_inv(psi(P))=P and
    psi(psi_inv(Q))=Q hold on all 7,164 points in each direction;
  - uncompressed affine Huff doubling curve preservation.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental finite
check only; no ECDLP complexity or security claim.
"""
import json
import time

CURVES = (
    (1009, 1, 23, 131),
    (2029, 1, 6, 257),
    (4099, 1, 18, 509),
)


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


def sqrt_table(p):
    tab = {}
    for y in range(p):
        tab.setdefault((y * y) % p, y)
    return tab


def enumerate_huff(a, b, p, sq):
    pts = {(0, 0)}
    for x in range(1, p):
        disc = (b * b * (x * x - 1) * (x * x - 1) + 4 * a * a * x * x) % p
        if disc not in sq:
            continue
        s = sq[disc]
        invden = pow((2 * a * x) % p, -1, p)
        for sign in (1, -1):
            y = (b * (x * x - 1) + sign * s) * invden % p
            if (a * x * (y * y - 1) - b * y * (x * x - 1)) % p == 0:
                pts.add((x, y))
    return sorted(pts)


def enumerate_weier(a, b, p, sq):
    a2 = a * a % p
    b2 = b * b % p
    all_pts = []
    v_nonzero = []
    for u in range(p):
        rhs = (u * (u + a2) * (u + b2)) % p
        if rhs not in sq:
            continue
        s = sq[rhs]
        pts_here = [(u, s)] if s == 0 else [(u, s), (u, p - s)]
        for pt in pts_here:
            all_pts.append(pt)
            if pt[1] != 0:
                v_nonzero.append(pt)
    return all_pts, v_nonzero


def huff_eq(a, b, x, y, p):
    return (a * x * (y * y - 1) - b * y * (x * x - 1)) % p == 0


def psi(u, v, a, b, p):
    invv = pow(v, -1, p)
    x = b * (u + a * a) % p * invv % p
    y = a * (u + b * b) % p * invv % p
    return (x, y)


def psi_inv(x, y, a, b, p):
    D = (a * x - b * y) % p
    invD = pow(D, -1, p)
    u = a * b % p * ((a * y - b * x) % p) % p * invD % p
    v = a * b % p * ((a * a - b * b) % p) % p * invD % p
    return (u, v), D


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8561",
        "theorem": "ECDLP.R1029.H2",
        "no_security_claim": True,
    }
    total_E_points = 0
    total_H_points = 0
    total_v_nonzero = 0
    total_forward_curve_ok = 0
    total_inverse_curve_ok = 0
    total_rt1_ok = 0
    total_rt2_ok = 0
    total_doubling_ok = 0

    for p, a, b, r in CURVES:
        p_ok = is_prime(p)
        r_ok = is_prime(r)
        if not (p_ok and r_ok):
            violations += 1
        sq = sqrt_table(p)
        E_aff, E_vnz = enumerate_weier(a, b, p, sq)
        H_aff = enumerate_huff(a, b, p, sq)
        E_ord = len(E_aff) + 1  # plus O
        H_ord = len(H_aff)
        expected_8r = 8 * r
        E_order_ok = (E_ord == expected_8r)
        H_order_ok = (H_ord + 3 == expected_8r)
        if not E_order_ok:
            violations += 1
        if not H_order_ok:
            violations += 1
        total_E_points += E_ord
        total_H_points += H_ord
        total_v_nonzero += len(E_vnz)

        # Forward map on all E affine points with v != 0.
        fwd_ok = 0
        images = set()
        for u, v in E_vnz:
            x, y = psi(u, v, a, b, p)
            images.add((x, y))
            if huff_eq(a, b, x, y, p):
                fwd_ok += 1
                total_forward_curve_ok += 1
            else:
                violations += 1
        H_nonid = set(H_aff)
        H_nonid.discard((0, 0))
        bijection_ok = (images == H_nonid and len(images) == len(E_vnz))
        if not bijection_ok:
            violations += 1

        # Inverse map on all H \\ {(0,0)} points.
        inv_ok = 0
        inv_images = set()
        for x, y in H_aff:
            if (x, y) == (0, 0):
                continue
            (u, v), D = psi_inv(x, y, a, b, p)
            if D == 0:
                violations += 1
                continue
            inv_images.add((u, v))
            a2 = a * a % p
            b2 = b * b % p
            if (v * v - u * (u + a2) % p * (u + b2)) % p == 0 and v != 0:
                inv_ok += 1
                total_inverse_curve_ok += 1
            else:
                violations += 1
        inv_cover_ok = (inv_images == set(E_vnz))
        if not inv_cover_ok:
            violations += 1

        # Two-sided round-trips on all 7164 E v!=0 / H nonidentity points.
        rt1_ok = 0
        for u, v in E_vnz:
            x, y = psi(u, v, a, b, p)
            back, D = psi_inv(x, y, a, b, p)
            if D != 0 and back == (u, v):
                rt1_ok += 1
                total_rt1_ok += 1
            else:
                violations += 1
        rt2_ok = 0
        for x, y in H_aff:
            if (x, y) == (0, 0):
                continue
            (u, v), D = psi_inv(x, y, a, b, p)
            if D != 0 and psi(u, v, a, b, p) == (x, y):
                rt2_ok += 1
                total_rt2_ok += 1
            else:
                violations += 1

        # Exhaustive Huff doubling curve preservation (when denominator nonzero).
        dbl_ok = 0
        dbl_tested = 0
        for x, y in H_aff:
            Nx = (2 * x * (1 + y * y)) % p
            Dx = ((1 + x * x) * (1 - y * y)) % p
            Ny = (2 * y * (1 + x * x)) % p
            Dy = ((1 - x * x) * (1 + y * y)) % p
            if Dx == 0 or Dy == 0:
                continue
            dbl_tested += 1
            invDx = pow(Dx, -1, p)
            invDy = pow(Dy, -1, p)
            x2 = Nx * invDx % p
            y2 = Ny * invDy % p
            if huff_eq(a, b, x2, y2, p):
                dbl_ok += 1
                total_doubling_ok += 1
            else:
                violations += 1

        prefix = f"p{p}"
        out[f"{prefix}_prime_r_ok"] = bool(p_ok and r_ok)
        out[f"{prefix}_a"] = a
        out[f"{prefix}_b"] = b
        out[f"{prefix}_r"] = r
        out[f"{prefix}_E_order"] = E_ord
        out[f"{prefix}_E_v_nonzero_points"] = len(E_vnz)
        out[f"{prefix}_H_affine_points"] = H_ord
        out[f"{prefix}_E_order_8r_ok"] = E_order_ok
        out[f"{prefix}_H_order_plus3_8r_ok"] = H_order_ok
        out[f"{prefix}_forward_curve_ok"] = fwd_ok
        out[f"{prefix}_bijection_ok"] = bijection_ok
        out[f"{prefix}_inverse_curve_ok"] = inv_ok
        out[f"{prefix}_inverse_cover_ok"] = inv_cover_ok
        out[f"{prefix}_roundtrip_E_to_H_to_E_ok"] = rt1_ok
        out[f"{prefix}_roundtrip_H_to_E_to_H_ok"] = rt2_ok
        out[f"{prefix}_doubling_tested"] = dbl_tested
        out[f"{prefix}_doubling_curve_ok"] = dbl_ok

        if not (
            p_ok and r_ok
            and E_order_ok and H_order_ok
            and fwd_ok == len(E_vnz)
            and bijection_ok
            and inv_ok == len(E_vnz)
            and inv_cover_ok
            and rt1_ok == len(E_vnz)
            and rt2_ok == len(E_vnz)
            and dbl_ok == dbl_tested
        ):
            violations += 1

    elapsed = time.perf_counter() - t0
    out["total_E_points_projective"] = total_E_points
    out["total_H_affine_points"] = total_H_points
    out["total_E_v_nonzero_points"] = total_v_nonzero
    out["total_forward_curve_ok"] = total_forward_curve_ok
    out["total_inverse_curve_ok"] = total_inverse_curve_ok
    out["total_roundtrip_E_to_H_to_E_ok"] = total_rt1_ok
    out["total_roundtrip_H_to_E_to_H_ok"] = total_rt2_ok
    out["total_doubling_curve_ok"] = total_doubling_ok
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_v_nonzero == 7164
        and total_forward_curve_ok == total_v_nonzero
        and total_inverse_curve_ok == total_v_nonzero
        and total_rt1_ok == total_v_nonzero
        and total_rt2_ok == total_v_nonzero
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"Completed T-8561 verification in {elapsed:.3f}s")
    print(
        f"E_v!=0={total_v_nonzero}, forward={total_forward_curve_ok}, "
        f"inverse={total_inverse_curve_ok}, rt1={total_rt1_ok}, rt2={total_rt2_ok}, "
        f"dbl={total_doubling_ok}, violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
