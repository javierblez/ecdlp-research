#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9255 (ECDLP.R419J0.H3):
BLS48 optimal j=0 GLV eigenvalue lambda(u) = -u^8 and short basis.

Uses the concrete BLS48 prime parameter u = -587 (u = 1 mod 3):
  r(u) = u^16 - u^8 + 1 (148-bit probable prime)
  p(u) = ((u-1)^2 r(u) + 3 u)/3 (164-bit probable prime)
  h1 = (u-1)^2/3, #E = h1*r = p + 1 - (u+1).
Curve E: y^2 = x^3 + 5 over F_{p(u)} has a point G of exact prime
order r; the automorphism phi(x,y) = (beta*x, y) satisfies
phi(G) = [-u^8]G.

For 25 deterministic scalars k in [1,r-1], uses the short basis
v1=(u^8,1), v2=(-1,u^8-1) (det = r) with Babai nearest rounding to
obtain k1,k2 with k1 + k2*(-u^8) = k mod r and
max(|k1|,|k2|) <= |u|^8, then verifies
[k]G = [k1]G + [k2]phi(G) on the curve.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9255
U = -587
CURVE_B = 5
N_SCALARS = 25
MR_BASES = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in MR_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
        if a % n == 0:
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        rr = pow(a, (p + 1) // 4, p)
        return rr if rr * rr % p == a else None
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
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
    return r if r * r % p == a else None


def ec_add(P, Q, p, b):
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


def ec_mul_signed(k, P, p, b):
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
    q, rem = divmod(n, d)
    if 2 * rem > d:
        q += 1
    return q


def main():
    t0 = time.perf_counter()
    u = U
    p = ((u - 1) ** 2 * (u ** 16 - u ** 8 + 1) + 3 * u) // 3
    r = u ** 16 - u ** 8 + 1
    A = u ** 8
    lam = (-A) % r
    h1 = (u - 1) ** 2 // 3
    N = h1 * r
    violations = 0

    p_prime = is_probable_prime(p)
    r_prime = is_probable_prime(r)
    p3 = (u - 1) ** 2 * r + 3 * u
    integrality_ok = (p3 % 3 == 0 and u % 3 == 1 and p3 // 3 == p)
    order_relation_ok = (N == p + 1 - (u + 1) == p - u)
    lam_poly_ok = ((lam * lam + lam + 1) % r == 0 and
                   lam == (-A) % r)
    if not (p_prime and r_prime and integrality_ok and
            order_relation_ok and lam_poly_ok):
        violations += 1

    def on_curve(Pt):
        if Pt is None:
            return True
        return (Pt[1] * Pt[1] - (Pt[0] ** 3 + CURVE_B)) % p == 0

    # Find a concrete point P with G=[h1]P of exact prime order r.
    G = None
    P_found = None
    P_x = -1
    for x in range(1, 100):
        rhs = (pow(x, 3, p) + CURVE_B) % p
        yy = sqrt_mod(rhs, p)
        if yy is None or yy == 0:
            continue
        P = (x, yy)
        if ec_mul_signed(N, P, p, CURVE_B) is None:
            Q = ec_mul_signed(h1, P, p, CURVE_B)
            if Q is not None and ec_mul_signed(r, Q, p, CURVE_B) is None:
                G = Q
                P_found = P
                P_x = x
                break
    generator_ok = (G is not None and on_curve(G) and
                    ec_mul_signed(r, G, p, CURVE_B) is None and
                    G is not None)
    if not generator_ok:
        violations += 1

    # Find a primitive cube root beta mod p with phi(G)=[-u^8]G.
    beta0 = None
    c = 2
    while c < 10000:
        cand = pow(c, (p - 1) // 3, p)
        if cand != 1:
            beta0 = cand
            break
        c += 1
    beta = None
    phi_ok = False
    if beta0 is not None and generator_ok:
        lamG = ec_mul_signed(lam, G, p, CURVE_B)
        for cand in (beta0, beta0 * beta0 % p):
            if ((cand * G[0]) % p, G[1]) == lamG:
                beta = cand
                phi_ok = True
                break
    if not phi_ok:
        violations += 1

    # 25 deterministic scalars and exact 2D GLV decompositions.
    rng = random.Random(SEED)
    scalars = []
    while len(scalars) < N_SCALARS:
        k = rng.randrange(1, r)
        if k not in scalars:
            scalars.append(k)

    decomp_ok = 0
    curve_ok = 0
    bound_ok = 0
    max_abs_k1 = 0
    max_abs_k2 = 0
    max_abs_coeff = 0
    phiG = ((beta * G[0]) % p, G[1]) if phi_ok else None
    for k in scalars:
        c1 = nearest_div(k * (A - 1), r)
        c2 = nearest_div(-k, r)
        lat_a = A * c1 - c2
        lat_b = c1 + (A - 1) * c2
        k1 = k - lat_a
        k2 = -lat_b
        cong_ok = ((k1 + k2 * lam - k) % r == 0)
        b1 = abs(k1)
        b2 = abs(k2)
        if b1 > max_abs_k1:
            max_abs_k1 = b1
        if b2 > max_abs_k2:
            max_abs_k2 = b2
        if max(b1, b2) > max_abs_coeff:
            max_abs_coeff = max(b1, b2)
        bnd_ok = (max(b1, b2) <= abs(A))
        if cong_ok:
            decomp_ok += 1
        else:
            violations += 1
        if bnd_ok:
            bound_ok += 1
        else:
            violations += 1
        if phiG is None:
            violations += 1
            continue
        Qk = ec_mul_signed(k, G, p, CURVE_B)
        Q1 = ec_mul_signed(k1, G, p, CURVE_B)
        Q2 = ec_mul_signed(k2, phiG, p, CURVE_B)
        Qsum = ec_add(Q1, Q2, p, CURVE_B)
        if Qk is not None and Qk == Qsum and cong_ok and bnd_ok:
            curve_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and p_prime and r_prime and integrality_ok
        and order_relation_ok and lam_poly_ok
        and generator_ok and phi_ok
        and decomp_ok == N_SCALARS
        and bound_ok == N_SCALARS
        and curve_ok == N_SCALARS
    )
    out = {
        "task_id": "T-9255",
        "seed": SEED,
        "u": u,
        "u_mod3": u % 3,
        "p_bits": p.bit_length(),
        "r_bits": r.bit_length(),
        "p_probable_prime_ok": p_prime,
        "r_probable_prime_ok": r_prime,
        "mr_base_count": len(MR_BASES),
        "integrality_ok": integrality_ok,
        "order_relation_ok": order_relation_ok,
        "lambda_poly_ok": lam_poly_ok,
        "curve_b": CURVE_B,
        "point_x": P_x,
        "point_y_str": str(P_found[1]) if P_found else "",
        "generator_x_str": str(G[0]) if G else "",
        "generator_y_str": str(G[1]) if G else "",
        "generator_order_r_ok": generator_ok,
        "beta_hex": hex(beta) if beta is not None else "",
        "phi_G_eq_lambda_G_ok": phi_ok,
        "lambda_mod_r_str": str(lam),
        "bound_u8_str": str(abs(A)),
        "scalars_checked": N_SCALARS,
        "decompositions_verified": decomp_ok,
        "bound_verified": bound_ok,
        "curve_equalities_verified": curve_ok,
        "max_abs_k1_str": str(max_abs_k1),
        "max_abs_k2_str": str(max_abs_k2),
        "max_abs_coeff_str": str(max_abs_coeff),
        "max_abs_over_bound": round(max_abs_coeff / float(abs(A)), 6),
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9255 in {elapsed:.3f}s; u={u}, p_bits={p.bit_length()}, "
        f"r_bits={r.bit_length()}, b={CURVE_B}, point_x={P_x}, "
        f"phi_ok={phi_ok}, decomp={decomp_ok}/{N_SCALARS}, "
        f"curve={curve_ok}/{N_SCALARS}, max/bound="
        f"{max_abs_coeff / float(abs(A)):.4f}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
