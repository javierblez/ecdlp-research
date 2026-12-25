#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9194 (ECDLP.R418J0.H3):
KSS18 j=0 GLV eigenvalue lambda(w)=343*w^3+18, Z[omega] short basis,
and Babai-rounded 2D GLV scalar decomposition.

Uses the small prime KSS18 family parameter w=512:
  p = p(7w) = 1298166528463937727281622301 (91-bit probable prime)
  r = r(w) = 343*w^6 + 37*w^3 + 1 = 6178938693718376449 (63-bit prime)
  t = t(7w) = 343*w^4 + 16*w + 1 = 23570780528641
  N = p + 1 - t = h*r, h = 210095389.
Curve E/F_p: y^2 = x^3 + 2; point P=(1,y) satisfies [N]P=O and
G=[h]P has exact prime order r.  The primitive cube root beta is chosen
so that phi(x,y)=(beta*x,y) satisfies phi(G)=[lambda(w)]G.

For 25 deterministic scalars k in [1,r-1], Babai rounding in the short
basis v1=(19w^3+1, w^3), v2=(-w^3, 18w^3+1) gives integers k1,k2 with
k = k1 + k2*lambda (mod r), max(|k1|,|k2|) <= 19|w|^3+1, and verifies
[k]G = [k1]G + [k2]phi(G) on the curve.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9194
W = 512
N_SCALARS = 25
MONT = None  # no named production curve; concrete KSS18 parameter only


def is_prime_64(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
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
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def is_probable_prime(n, bases=40):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
             53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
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
    # Deterministic MR bases plus additional primes.
    extra = (101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
             157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
             223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
             277, 281, 283, 293, 307, 311, 313)
    all_bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022) + extra
    for a in all_bases[:bases]:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if r * r % p == n else None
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
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r if r * r % p == n else None


def ec_add(P, Q, p, b):
    """Affine addition on y^2 = x^3 + b."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 % p) * pow((2 * y1) % p, -1, p) % p
    else:
        m = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, b):
    if k < 0:
        if P is None:
            return None
        P = (P[0], (-P[1]) % p)
        k = -k
    if k == 0 or P is None:
        return None
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, b)
        Q = ec_add(Q, Q, p, b)
        k >>= 1
    return R


def nearest_div(n, d):
    """Nearest integer to n/d (ties toward +infinity); d > 0."""
    q, rem = divmod(n, d)
    if 2 * rem > d:
        q += 1
    return q


def babai_decompose(k, w, r):
    """Babai rounding in lattice basis v1=(19w^3+1,w^3), v2=(-w^3,18w^3+1).

    Returns (k1,k2) with k = k1 + k2*lambda(w) (mod r)."""
    w3 = w * w * w
    a1, b1 = 19 * w3 + 1, w3
    a2, b2 = -w3, 18 * w3 + 1
    # Solve B*(c1,c2)=(k,0) then round c1,c2 to nearest integers.
    c1 = nearest_div(k * b2, r)
    c2 = nearest_div(-k * b1, r)
    lat_a = c1 * a1 + c2 * a2
    lat_b = c1 * b1 + c2 * b2
    k1 = k - lat_a
    k2 = -lat_b
    return k1, k2


def main():
    t0 = time.perf_counter()
    violations = 0
    w = W
    # KSS18 p(7w), r(w), t(7w) formulas.
    x = 7 * w
    p_num = (x ** 8 + 5 * x ** 7 + 7 * x ** 6 + 37 * x ** 5 +
             188 * x ** 4 + 259 * x ** 3 + 343 * x ** 2 + 1763 * x + 2401)
    p = p_num // 21
    p_integer_ok = (p_num % 21 == 0)
    r = 343 * w ** 6 + 37 * w ** 3 + 1
    t_trace = 343 * w ** 4 + 16 * w + 1
    lam = 343 * w ** 3 + 18
    N = p + 1 - t_trace
    h = N // r
    h_integer_ok = (N % r == 0 and h > 0)

    r_prime_ok = is_prime_64(r)
    p_prime_ok = is_probable_prime(p, bases=40)
    if not (p_integer_ok and h_integer_ok and r_prime_ok and p_prime_ok):
        violations += 1

    # Algebraic identities from H3 at this parameter.
    lam_poly_ok = (lam * lam + lam + 1 == 343 * r)
    w3 = w ** 3
    v1 = (19 * w3 + 1, w3)
    v2 = (-w3, 18 * w3 + 1)
    basis_membership1_ok = ((19 * w3 + 1) + w3 * lam == r)
    basis_membership2_ok = ((-w3) + (18 * w3 + 1) * lam == 18 * r)
    det = v1[0] * v2[1] - v1[1] * v2[0]
    basis_det_ok = (det == r)
    norm_ok = ((18 * w3 + 1) ** 2 + (18 * w3 + 1) * w3 + w3 * w3 == r)
    bound = 19 * abs(w) ** 3 + 1
    if not (lam_poly_ok and basis_membership1_ok and basis_membership2_ok
            and basis_det_ok and norm_ok):
        violations += 1

    # Curve E: y^2 = x^3 + 2; find point P with [N]P = O and G=[h]P
    # of exact order r.
    b_curve = 2
    P = None
    for xx in range(0, 200):
        rhs = (pow(xx, 3, p) + b_curve) % p
        yy = mod_sqrt(rhs, p)
        if yy is not None:
            P = (xx, yy)
            break
    point_found_ok = (P is not None)
    N_P_ok = point_found_ok and (ec_mul(N, P, p, b_curve) is None)
    G = ec_mul(h, P, p, b_curve) if point_found_ok else None
    G_order_ok = (G is not None and ec_mul(r, G, p, b_curve) is None)
    if not (point_found_ok and N_P_ok and G_order_ok):
        violations += 1

    # Find beta (primitive cube root mod p) matching phi(G)=[lam]G.
    beta0 = None
    c = 2
    while c < 10000:
        cand = pow(c, (p - 1) // 3, p)
        if cand != 1:
            beta0 = cand
            break
        c += 1
    beta_ok = (beta0 is not None and pow(beta0, 3, p) == 1 and
               beta0 != 1 and (beta0 * beta0 + beta0 + 1) % p == 0)
    lamG = ec_mul(lam, G, p, b_curve) if G is not None else None
    beta = None
    phi_matches_lam = False
    if beta_ok and G is not None and lamG is not None:
        for cand_beta in (beta0, beta0 * beta0 % p):
            phiG = (cand_beta * G[0] % p, G[1])
            if phiG == lamG:
                beta = cand_beta
                phi_matches_lam = True
                break
    if not (beta_ok and phi_matches_lam):
        violations += 1

    # 25 deterministic scalars in [1, r-1], GLV decomposition & curve check.
    rng = random.Random(SEED)
    scalars = []
    while len(scalars) < N_SCALARS:
        k = rng.randrange(1, r)
        if k not in scalars:
            scalars.append(k)

    decomp_ok = 0
    on_curve_ok = 0
    max_abs_k1 = 0
    max_abs_k2 = 0
    max_abs_all = 0
    bound_ok_count = 0
    for k in scalars:
        k1, k2 = babai_decompose(k, w, r)
        decomp_mod_ok = ((k1 + k2 * lam - k) % r == 0)
        ab1 = abs(k1)
        ab2 = abs(k2)
        if ab1 > max_abs_k1:
            max_abs_k1 = ab1
        if ab2 > max_abs_k2:
            max_abs_k2 = ab2
        if max(ab1, ab2) > max_abs_all:
            max_abs_all = max(ab1, ab2)
        bnd_ok = (max(ab1, ab2) <= bound)
        if bnd_ok:
            bound_ok_count += 1
        if G is None or beta is None:
            violations += 1
            continue
        Q = ec_mul(k, G, p, b_curve)
        T1 = ec_mul(k1, G, p, b_curve)
        phiG = (beta * G[0] % p, G[1])
        T2 = ec_mul(k2, phiG, p, b_curve)
        rhs = ec_add(T1, T2, p, b_curve)
        curve_ok = (Q is not None and Q == rhs and decomp_mod_ok and bnd_ok)
        if Q is not None and Q == rhs:
            on_curve_ok += 1
        if curve_ok:
            decomp_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and p_integer_ok and h_integer_ok and r_prime_ok and p_prime_ok
        and lam_poly_ok and basis_membership1_ok and basis_membership2_ok
        and basis_det_ok and norm_ok
        and point_found_ok and N_P_ok and G_order_ok
        and beta_ok and phi_matches_lam
        and decomp_ok == N_SCALARS
        and on_curve_ok == N_SCALARS
        and bound_ok_count == N_SCALARS
    )
    out = {
        "task_id": "T-9194",
        "seed": SEED,
        "w": w,
        "p": str(p),
        "r": str(r),
        "trace": t_trace,
        "cofactor_h": h,
        "lambda": lam,
        "bound_19w3_plus_1": bound,
        "p_formula_integer_ok": p_integer_ok,
        "p_probable_prime_40base_ok": p_prime_ok,
        "r_deterministic_prime_ok": r_prime_ok,
        "order_N_div_r_ok": h_integer_ok,
        "lambda_sq_plus_lambda_plus_1_eq_343r_ok": lam_poly_ok,
        "basis_membership1_ok": basis_membership1_ok,
        "basis_membership2_ok": basis_membership2_ok,
        "basis_det_eq_r_ok": basis_det_ok,
        "basis_norm_eq_r_ok": norm_ok,
        "curve_b": b_curve,
        "P_on_curve_x": P[0] if P is not None else -1,
        "P_N_annihilated_ok": N_P_ok,
        "G_r_order_ok": G_order_ok,
        "G_x": str(G[0]) if G is not None else "",
        "G_y": str(G[1]) if G is not None else "",
        "beta_hex": hex(beta) if beta is not None else "",
        "phi_G_eq_lambda_G_ok": phi_matches_lam,
        "scalars_checked": N_SCALARS,
        "decompositions_verified": decomp_ok,
        "curve_equalities_verified": on_curve_ok,
        "bound_verified": bound_ok_count,
        "max_abs_k1": max_abs_k1,
        "max_abs_k2": max_abs_k2,
        "max_abs_coeff": max_abs_all,
        "no_named_curve_or_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9194 in {elapsed:.3f}s; w={w}, p_bits={p.bit_length()}, "
        f"r_bits={r.bit_length()}, G_order={G_order_ok}, "
        f"phi(G)=[lam]G:{phi_matches_lam}, decomp={decomp_ok}/25, "
        f"max_abs={max_abs_all}<= {bound}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
