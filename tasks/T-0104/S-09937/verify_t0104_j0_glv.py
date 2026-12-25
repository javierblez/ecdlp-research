#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-0104:
Exact Eisenstein-Lattice (Z[omega]) Hexagonal Voronoi GLV Bound (N(k1,k2) <= r/3),
Complete 6-Twist Frobenius Trace Spectrum, and Constant-Factor Barrier Verification
across certified prime-order pseudo-Mersenne j = 0 CM curves (k = 16, 20, 24, 28 bits)
plus secp256k1 (k = 256, p = 2^256 - 2^32 - 977).

All group orders, primality, cube roots of unity beta, eigenvalues lambda,
unreduced [r]G = O, and full curve-point equations [n]G == [k1]G + [k2]phi(G)
are verified from scratch with zero k %= r shortcuts.

Emits flat, timing-free ECDLP_RESULT_JSON on the last stdout line.
No o(sqrt(r)) speedup claim; establishes exact constant-factor geometry & barriers.
"""
import json
import math
import random
import sys
import time

SEED = 1042026
GLV_SAMPLES_PER_CURVE = 1000
EC_POINT_CHECKS_SMALL = 40
EC_POINT_CHECKS_SECP = 25

# secp256k1 official parameters (p = 2^256 - 2^32 - 977 = 1 mod 3, y^2 = x^3 + 7)
SECP_P = (1 << 256) - (1 << 32) - 977
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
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


def cornacchia_4p(p):
    """Find integers (c, d) > 0 with 4*p = c^2 + 3*d^2 for prime p = 1 mod 3."""
    assert p % 3 == 1
    r0 = tonelli_shanks((-3) % p, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0
    # Wait: (r0^2 + 3) is divisible by 4*p if r0 is odd!
    # Standard Cornacchia for x^2 + 3*y^2 = 4*p:
    # Start Euclidean algorithm on (2*p, r0) until r <= 2*sqrt(p).
    a, b = 2 * p, r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    d = math.isqrt(rem // 3)
    assert b * b + 3 * d * d == 4 * p
    return b, d


def sextic_twist_traces(c, d):
    assert (c + 3 * d) % 2 == 0
    return (
        c,
        (c + 3 * d) // 2,
        (-c + 3 * d) // 2,
        -c,
        (-c - 3 * d) // 2,
        (c - 3 * d) // 2,
    )


def ec_add(P, Q, p):
    # y^2 = x^3 + b (a = 0)
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 % p) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    # Unreduced double-and-add (supports negative k; NEVER reduces mod r)
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def find_primitive_cube_root(p):
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1:
            assert (b * b + b + 1) % p == 0
            return b
    raise RuntimeError("no cube root")


def find_sextic_nonresidue(p):
    """Find smallest u in F_p^* that is neither a square nor a cube."""
    for u in range(2, p):
        if pow(u, (p - 1) // 2, p) != 1 and pow(u, (p - 1) // 3, p) != 1:
            return u
    raise RuntimeError("no sextic nonresidue")


def find_prime_order_pm_curve(bits):
    """Deterministically find smallest odd c >= 1 such that p = 2^bits - c is prime,
    p = 1 mod 3, and one of the 6 j = 0 twists y^2 = x^3 + b has prime order r."""
    base = 1 << bits
    c = 1
    while c < 100000:
        p = base - c
        if p % 3 == 1 and is_probable_prime(p):
            cm_c, cm_d = cornacchia_4p(p)
            traces = sextic_twist_traces(cm_c, cm_d)
            prime_orders = [p + 1 - t for t in traces if is_probable_prime(p + 1 - t)]
            if prime_orders:
                # Find smallest b >= 1 whose curve has one of these prime orders
                beta = find_primitive_cube_root(p)
                for b in range(1, 200):
                    # Find a non-2-torsion point on y^2 = x^3 + b
                    G = None
                    for x in range(1, 500):
                        y = tonelli_shanks((pow(x, 3, p) + b) % p, p)
                        if y is not None and y != 0:
                            G = (x, y)
                            break
                    if G is None:
                        continue
                    for r in prime_orders:
                        if ec_mul(r, G, p) is None:
                            # Find matching eigenvalue lambda for phi(G) = (beta*x, y)
                            phiG = ((beta * G[0]) % p, G[1])
                            lam1 = tonelli_shanks((-3) % r, r)
                            assert lam1 is not None
                            inv2r = pow(2, -1, r)
                            cand1 = ((-1 + lam1) * inv2r) % r
                            cand2 = ((-1 - lam1) * inv2r) % r
                            if ec_mul(cand1, G, p) == phiG:
                                lam = cand1
                            elif ec_mul(cand2, G, p) == phiG:
                                lam = cand2
                            else:
                                continue
                            return {
                                "bits": bits,
                                "c": c,
                                "p": p,
                                "b": b,
                                "r": r,
                                "G": G,
                                "beta": beta,
                                "lam": lam,
                                "cm_c": cm_c,
                                "cm_d": cm_d,
                            }
        c += 2
    raise RuntimeError(f"no curve for bits={bits}")


def e_norm(u, v):
    return u * u - u * v + v * v


def e_mul(u1, v1, u2, v2):
    return (u1 * u2 - v1 * v2, u1 * v2 + v1 * u2 - v1 * v2)


def find_glv_eisenstein_generator(r, lam):
    """Find (a, b) in Z^2 with eNorm(a, b) == r and a + b*lam == 0 mod r
    using Cornacchia on 4*r = c^2 + 3*d^2."""
    cc, dd = cornacchia_4p(r)
    # Candidates for (a, b) with a^2 - a*b + b^2 = r:
    # 4*(a^2 - a*b + b^2) = (2a - b)^2 + 3*b^2 = cc^2 + 3*dd^2
    cands = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            b = s2 * dd
            num = s1 * cc + b
            if num % 2 == 0:
                a = num // 2
                if e_norm(a, b) == r:
                    cands.append((a, b))
                    cands.append((-b, a - b))
                    cands.append((b - a, -a))
    for a, b in cands:
        if (a + b * lam) % r == 0:
            return a, b
    raise RuntimeError("no Eisenstein generator found")


def hexagonal_voronoi_glv_decompose(n, a, b, r):
    """Exact Hexagonal Voronoi GLV decomposition of n mod r using generator (a, b)
    with a^2 - a*b + b^2 = r and a + b*lam == 0 mod r.
    Guarantees eNorm(k1, k2) <= r / 3 (exact covering radius 1/3)."""
    # Exact rational quotient (x, y) = (n*(a - b) / r, -n*b / r)
    num_x = n * (a - b)
    num_y = -n * b
    fx = num_x // r
    fy = num_y // r
    best_norm = None
    best_k = None
    for dx in (0, 1):
        for dy in (0, 1):
            q1 = fx + dx
            q2 = fy + dy
            p1, p2 = e_mul(q1, q2, a, b)
            k1 = n - p1
            k2 = -p2
            nm = e_norm(k1, k2)
            if best_norm is None or nm < best_norm:
                best_norm = nm
                best_k = (k1, k2)
    return best_k[0], best_k[1], best_norm


def direct_legendre_order(b, p):
    total = 1
    exp = (p - 1) // 2
    for x in range(p):
        v = (pow(x, 3, p) + b) % p
        if v == 0:
            total += 1
        elif pow(v, exp, p) == 1:
            total += 2
    return total


def main():
    t0 = time.perf_counter()
    violations = 0

    small_specs = [find_prime_order_pm_curve(bits) for bits in (16, 20, 24, 28)]
    secp_cm_c, secp_cm_d = cornacchia_4p(SECP_P)
    secp_spec = {
        "bits": 256,
        "c": (1 << 32) + 977,
        "p": SECP_P,
        "b": 7,
        "r": SECP_R,
        "G": (SECP_GX, SECP_GY),
        "beta": SECP_BETA,
        "lam": SECP_LAM,
        "cm_c": secp_cm_c,
        "cm_d": secp_cm_d,
    }
    all_specs = small_specs + [secp_spec]

    out = {
        "task_id": "T-0104",
        "seed": SEED,
        "curves_total": len(all_specs),
        "glv_samples_per_curve": GLV_SAMPLES_PER_CURVE,
        "all_unreduced_order_certs_ok": True,
        "all_cm_eigenvalue_ok": True,
        "all_glv_congruence_ok": True,
        "all_glv_norm_le_r_over_3_ok": True,
        "all_glv_coord_le_2_over_3_sqrt_r_ok": True,
        "all_ec_point_reconstructions_ok": True,
        "all_sextic_twist_spectra_ok": True,
        "total_glv_decompositions": 0,
        "total_ec_point_checks": 0,
        "global_max_norm_ratio_to_r": 0.0,
        "theoretical_hexagonal_bound": 0.333333,
        "no_sub_sqrt_claim": True,
    }

    print(
        "| bits | c | r | max N/r (<=1/3) | mean N/r | max |k|/sqrt(r) | ec_pts | twists_ok |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---:|---:|:---:|", file=sys.stderr)

    global_max_nr = 0.0
    for idx, sp in enumerate(all_specs):
        bits = sp["bits"]
        p = sp["p"]
        b = sp["b"]
        r = sp["r"]
        G = sp["G"]
        beta = sp["beta"]
        lam = sp["lam"]
        cm_c, cm_d = sp["cm_c"], sp["cm_d"]

        # 1. Certify curve, unreduced [r]G = O, beta^2+beta+1 = 0, lam^2+lam+1 = 0, phi(G) = [lam]G
        p_ok = is_probable_prime(p) and (p % 3 == 1) and is_probable_prime(r)
        on_c = (G[1] * G[1] - (pow(G[0], 3, p) + b)) % p == 0
        ord_ok = (ec_mul(r, G, p) is None and ec_mul(r - 1, G, p) == (G[0], (-G[1]) % p))
        beta_ok = ((beta * beta + beta + 1) % p == 0 and beta != 1)
        lam_ok = ((lam * lam + lam + 1) % r == 0 and lam != 1)
        phiG = ((beta * G[0]) % p, G[1])
        eig_ok = (ec_mul(lam, G, p) == phiG)

        if not (p_ok and on_c and ord_ok and beta_ok and lam_ok and eig_ok):
            violations += 1
        out["all_unreduced_order_certs_ok"] &= (p_ok and on_c and ord_ok)
        out["all_cm_eigenvalue_ok"] &= (beta_ok and lam_ok and eig_ok)

        # 2. Sextic-twist trace spectrum verification
        traces = sextic_twist_traces(cm_c, cm_d)
        tw_sum0 = (sum(traces) == 0)
        tw_sumsq = (sum(t * t for t in traces) == 12 * p)
        tw_has_r = (r in [p + 1 - t for t in traces])
        tw_direct_ok = True
        if bits == 16:
            # Exhaustive direct Legendre order check on all 6 sextic twists E_{b*u^i}
            u = find_sextic_nonresidue(p)
            obs_orders = sorted(direct_legendre_order((b * pow(u, i, p)) % p, p) for i in range(6))
            exp_orders = sorted(p + 1 - t for t in traces)
            tw_direct_ok = (obs_orders == exp_orders)
        tw_ok = tw_sum0 and tw_sumsq and tw_has_r and tw_direct_ok
        if not tw_ok:
            violations += 1
        out["all_sextic_twist_spectra_ok"] &= tw_ok

        # 3. Exact Eisenstein generator & Hexagonal Voronoi GLV decompositions
        a_gen, b_gen = find_glv_eisenstein_generator(r, lam)
        assert e_norm(a_gen, b_gen) == r and (a_gen + b_gen * lam) % r == 0

        rng = random.Random(SEED + bits * 101 + idx)
        cong_ok = 0
        norm_ok = 0
        coord_ok = 0
        ec_ok = 0
        ec_target = EC_POINT_CHECKS_SECP if bits == 256 else EC_POINT_CHECKS_SMALL

        max_nr = 0.0
        sum_nr = 0.0
        max_cr = 0.0

        for s_idx in range(GLV_SAMPLES_PER_CURVE):
            n = rng.randrange(1, r)
            k1, k2, nm = hexagonal_voronoi_glv_decompose(n, a_gen, b_gen, r)
            if (k1 + k2 * lam - n) % r == 0:
                cong_ok += 1
            else:
                violations += 1
            if 3 * nm <= r:
                norm_ok += 1
            else:
                violations += 1
            if 9 * k1 * k1 <= 4 * r and 9 * k2 * k2 <= 4 * r and 9 * (k1 - k2) ** 2 <= 4 * r:
                coord_ok += 1
            else:
                violations += 1

            nr = nm / r
            if nr > max_nr:
                max_nr = nr
            sum_nr += nr
            cr = max(abs(k1), abs(k2), abs(k1 - k2)) / math.sqrt(r)
            if cr > max_cr:
                max_cr = cr

            if s_idx < ec_target:
                lhs_pt = ec_mul(n, G, p)
                rhs_pt = ec_add(ec_mul(k1, G, p), ec_mul(k2, phiG, p), p)
                if lhs_pt == rhs_pt:
                    ec_ok += 1
                else:
                    violations += 1

        if max_nr > global_max_nr:
            global_max_nr = max_nr

        mean_nr = sum_nr / GLV_SAMPLES_PER_CURVE
        out["all_glv_congruence_ok"] &= (cong_ok == GLV_SAMPLES_PER_CURVE)
        out["all_glv_norm_le_r_over_3_ok"] &= (norm_ok == GLV_SAMPLES_PER_CURVE)
        out["all_glv_coord_le_2_over_3_sqrt_r_ok"] &= (coord_ok == GLV_SAMPLES_PER_CURVE)
        out["all_ec_point_reconstructions_ok"] &= (ec_ok == ec_target)
        out["total_glv_decompositions"] += GLV_SAMPLES_PER_CURVE
        out["total_ec_point_checks"] += ec_ok

        out.update({
            f"bits{idx}": bits,
            f"c{idx}": sp["c"],
            f"p{idx}": str(p) if p > (1 << 53) - 1 else p,
            f"b{idx}": b,
            f"r{idx}": str(r) if r > (1 << 53) - 1 else r,
            f"max_norm_ratio{idx}": round(max_nr, 6),
            f"mean_norm_ratio{idx}": round(mean_nr, 6),
            f"max_coord_ratio{idx}": round(max_cr, 6),
            f"ec_ok{idx}": ec_ok,
            f"twists_ok{idx}": tw_ok,
            f"ok{idx}": (
                cong_ok == GLV_SAMPLES_PER_CURVE
                and norm_ok == GLV_SAMPLES_PER_CURVE
                and coord_ok == GLV_SAMPLES_PER_CURVE
                and ec_ok == ec_target
                and tw_ok
            ),
        })

        r_disp = f"2^256-..." if bits == 256 else str(r)
        print(
            f"| {bits} | {sp['c']} | {r_disp} | {max_nr:.6f} | {mean_nr:.6f} | "
            f"{max_cr:.6f} | {ec_ok}/{ec_target} | {tw_ok} |",
            file=sys.stderr,
        )

    out["global_max_norm_ratio_to_r"] = round(global_max_nr, 6)
    all_ok = (
        violations == 0
        and out["all_unreduced_order_certs_ok"]
        and out["all_cm_eigenvalue_ok"]
        and out["all_glv_congruence_ok"]
        and out["all_glv_norm_le_r_over_3_ok"]
        and out["all_glv_coord_le_2_over_3_sqrt_r_ok"]
        and out["all_ec_point_reconstructions_ok"]
        and out["all_sextic_twist_spectra_ok"]
    )
    out["violations"] = violations
    out["computation_ok"] = all_ok
    out["ok"] = all_ok

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-0104 verifier in {elapsed:.3f}s; curves={len(all_specs)}, "
        f"glv={out['total_glv_decompositions']}, ec_pts={out['total_ec_point_checks']}, "
        f"global_max_N/r={global_max_nr:.6f} (<=0.333333), violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
