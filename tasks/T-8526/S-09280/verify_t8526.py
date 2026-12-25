#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8526 (ECDLP.R1028.H1):
forward 2-isogeny phi: E_{A,B} -> E'_{-2A, A^2-4B} on cofactor-2 curves.

For (p, A, B, r) in {(1009, 11, 13, 491), (2029, 1, 2, 1031),
(4099, 1, 12, 2053)}:
  - certifies p and r prime, discriminant 16*B^2*(A^2-4B) nonzero mod p,
    and discriminant relation 16*B'^2*(A'^2-4B') = 256*B*(A^2-4B)^2 mod p;
  - enumerates E_{A,B}(F_p) and E'_{A',B'}(F_p), confirming
    |E| = |E'| = 2*r;
  - for every non-T affine point P=(x,y) on E (T=(0,0), x != 0):
      X = y^2/x^2, Y = y*(x^2-B)/x^2 lies on E';
      P+T = (B/x, -B*y/x^2) lies on E;
      phi(P+T) == phi(P) in both coordinates.
Reports exact counts over all 7,144 non-T affine points and emits compact flat
timing-free scalar ECDLP_RESULT_JSON.  Experimental only; no security claim.
"""
import json

CURVES = ((1009, 11, 13, 491), (2029, 1, 2, 1031), (4099, 1, 12, 2053))
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def is_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def curve_rhs(x, A, B, p):
    return (pow(x, 3, p) + A * x * x + B * x) % p


def enumerate_affine(A, B, p):
    pts = []
    for x in range(p):
        y = sqrt_mod(curve_rhs(x, A, B, p), p)
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (-y) % p))
    return pts


def main():
    violations = 0
    all_prime_ok = True
    all_disc_ok = True
    all_disc_relation_ok = True
    all_order_ok = True
    all_curve_preservation_ok = True
    all_translation_on_curve_ok = True
    all_phi_invariance_ok = True
    total_non_t = 0
    total_curve_ok = 0
    total_translation_ok = 0
    total_invariance_ok = 0
    out = {
        "task": "T-8526",
        "theorem": "ECDLP.R1028.H1",
        "no_security_claim": True,
    }

    for p, A, B, r in CURVES:
        p_ok = is_prime(p)
        r_ok = is_prime(r)
        if not (p_ok and r_ok):
            all_prime_ok = False
            violations += 1
        A2 = (-2 * A) % p
        B2 = (A * A - 4 * B) % p
        disc = 16 * B * B * (A * A - 4 * B) % p
        disc2 = 16 * B2 * B2 * (A2 * A2 - 4 * B2) % p
        disc_ok = disc != 0 and disc2 != 0
        if not disc_ok:
            all_disc_ok = False
            violations += 1
        relation_ok = disc2 == (256 * B * pow(A * A - 4 * B, 2, p)) % p
        if not relation_ok:
            all_disc_relation_ok = False
            violations += 1

        pts = enumerate_affine(A, B, p)
        pts_cod = enumerate_affine(A2, B2, p)
        order_E = len(pts) + 1  # add point at infinity
        order_E_prime = len(pts_cod) + 1
        order_ok = order_E == 2 * r and order_E_prime == 2 * r
        if not order_ok:
            all_order_ok = False
            violations += 1

        curve_ok = 0
        trans_ok = 0
        invar_ok = 0
        non_t = 0
        for x, y in pts:
            if x == 0:
                # T = (0,0), the nontrivial kernel point.
                continue
            non_t += 1
            total_non_t += 1
            invx = pow(x, -1, p)
            invx2 = invx * invx % p
            x2 = x * x % p
            X = (y * y % p) * invx2 % p
            Y = y * (x2 - B) % p * invx2 % p
            on_cod = (Y * Y - (pow(X, 3, p) + A2 * X * X + B2 * X)) % p == 0
            if on_cod:
                curve_ok += 1
                total_curve_ok += 1
            else:
                all_curve_preservation_ok = False
                violations += 1

            xT = B * invx % p
            yT = (-B * y % p) * invx2 % p
            on_orig = (yT * yT - curve_rhs(xT, A, B, p)) % p == 0
            if on_orig:
                trans_ok += 1
                total_translation_ok += 1
            else:
                all_translation_on_curve_ok = False
                violations += 1

            # phi(P+T)
            xT2 = xT * xT % p
            inv_xT = pow(xT, -1, p)
            inv_xT2 = inv_xT * inv_xT % p
            X2 = (yT * yT % p) * inv_xT2 % p
            Y2 = yT * (xT2 - B) % p * inv_xT2 % p
            if X2 == X and Y2 == Y:
                invar_ok += 1
                total_invariance_ok += 1
            else:
                all_phi_invariance_ok = False
                violations += 1

        prefix = f"p{p}"
        out[f"{prefix}_prime_ok"] = p_ok and r_ok
        out[f"{prefix}_r_prime_ok"] = r_ok
        out[f"{prefix}_disc_nonzero"] = disc_ok
        out[f"{prefix}_disc_relation_ok"] = relation_ok
        out[f"{prefix}_order_E"] = order_E
        out[f"{prefix}_order_E_prime"] = order_E_prime
        out[f"{prefix}_order_eq_2r_ok"] = order_ok
        out[f"{prefix}_non_T_points"] = non_t
        out[f"{prefix}_curve_preservation_ok"] = curve_ok
        out[f"{prefix}_translation_on_curve_ok"] = trans_ok
        out[f"{prefix}_phi_invariance_ok"] = invar_ok

    out["all_primes_ok"] = all_prime_ok
    out["all_discriminants_nonzero_ok"] = all_disc_ok
    out["all_discriminant_relations_ok"] = all_disc_relation_ok
    out["all_order_2r_checks_ok"] = all_order_ok
    out["all_curve_preservation_ok"] = all_curve_preservation_ok
    out["all_translation_on_curve_ok"] = all_translation_on_curve_ok
    out["all_phi_invariance_ok"] = all_phi_invariance_ok
    out["total_non_T_points"] = total_non_t
    out["total_curve_preservation_ok"] = total_curve_ok
    out["total_translation_on_curve_ok"] = total_translation_ok
    out["total_phi_invariance_ok"] = total_invariance_ok
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and all_prime_ok
        and all_disc_ok
        and all_disc_relation_ok
        and all_order_ok
        and all_curve_preservation_ok
        and all_translation_on_curve_ok
        and all_phi_invariance_ok
        and total_non_t == 7144
        and total_curve_ok == total_non_t
        and total_translation_ok == total_non_t
        and total_invariance_ok == total_non_t
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8526 forward 2-isogeny verifier (E -> E'_{-2A,A^2-4B}).")
    print(
        f"non_T={total_non_t}, curve={total_curve_ok}, "
        f"translation={total_translation_ok}, invariance={total_invariance_ok}, "
        f"violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
