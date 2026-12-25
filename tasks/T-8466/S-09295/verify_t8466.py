#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8466 (ECDLP.R406J0.H1):
SVW conjugate abscissa pairing and Eisenstein norm G_1 * G_2 on y^2 = x^3 + 7
across all t in F_p for p in {1009, 2029, 4099}.
"""

import json

PRIMES = (1009, 2029, 4099)
B_CURVE = 7


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def legendre(a: int, p: int) -> int:
    r = pow(a % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def pick_svw_z(p: int, b: int) -> int:
    """Smallest positive z such that z^3 + b is a nonzero square mod p."""
    z = 1
    while True:
        val = (pow(z, 3, p) + b) % p
        if val != 0 and legendre(val, p) == 1:
            return z
        z += 1


def main() -> None:
    violations = 0
    out = {
        "task_id": "T-8466",
        "theorem": "ECDLP.R406J0.H1",
        "b": B_CURVE,
    }

    total_t = 0
    total_sum_ok = 0
    total_prod_ok = 0
    total_norm_ok = 0
    total_affine_checked = 0
    total_affine_ok = 0

    for p in PRIMES:
        if not is_prime(p) or p % 3 != 1:
            violations += 1
        s = tonelli_shanks((-3) % p, p)
        if s is None or (s * s + 3) % p != 0:
            violations += 1
        z_svw = pick_svw_z(p, B_CURVE)

        sum_ok = 0
        prod_ok = 0
        norm_ok = 0
        aff_checked = 0
        aff_ok = 0

        for t in range(p):
            total_t += 1
            one_plus_t2 = (1 + t * t) % p
            D1 = (2 * one_plus_t2) % p
            A = (-z_svw * one_plus_t2) % p
            B = (2 * z_svw * t) % p
            X1 = (A - s * B) % p
            X2 = (A + s * B) % p

            # Identity 1: X1 + X2 = -z * D1
            if (X1 + X2) % p == (-z_svw * D1) % p:
                sum_ok += 1
                total_sum_ok += 1
            else:
                violations += 1

            # Identity 2: X1 * X2 = z^2 * ((1 + t^2)^2 + 12 * t^2)
            rhs_prod = (z_svw * z_svw * (one_plus_t2 * one_plus_t2 + 12 * t * t)) % p
            if (X1 * X2) % p == rhs_prod:
                prod_ok += 1
                total_prod_ok += 1
            else:
                violations += 1

            # Identity 3: G1 * G2 = (A^3 - 9*A*B^2 + b*D1^3)^2 + 3*(3*A^2*B - 3*B^3)^2
            bD1_3 = (B_CURVE * pow(D1, 3, p)) % p
            G1 = (pow(X1, 3, p) + bD1_3) % p
            G2 = (pow(X2, 3, p) + bD1_3) % p
            U = (pow(A, 3, p) - 9 * A * B * B + bD1_3) % p
            V = (3 * A * A * B - 3 * pow(B, 3, p)) % p
            rhs_norm = (U * U + 3 * V * V) % p
            if (G1 * G2) % p == rhs_norm:
                norm_ok += 1
                total_norm_ok += 1
            else:
                violations += 1

            # Affine check when D1 != 0
            if D1 != 0:
                aff_checked += 1
                total_affine_checked += 1
                invD1 = pow(D1, -1, p)
                x1 = (X1 * invD1) % p
                x2 = (X2 * invD1) % p
                g1 = (pow(x1, 3, p) + B_CURVE) % p
                g2 = (pow(x2, 3, p) + B_CURVE) % p
                invD6 = pow(invD1, 6, p)
                if (x1 + x2) % p == (-z_svw) % p and (g1 * g2) % p == (rhs_norm * invD6) % p:
                    aff_ok += 1
                    total_affine_ok += 1
                else:
                    violations += 1

        # Also verify across 20 extra z values (z = 1..20) on t = 0..49
        extra_z_ok = 0
        for z_e in range(1, 21):
            for t in range(50):
                one_plus_t2 = (1 + t * t) % p
                D1 = (2 * one_plus_t2) % p
                A = (-z_e * one_plus_t2) % p
                B = (2 * z_e * t) % p
                X1 = (A - s * B) % p
                X2 = (A + s * B) % p
                bD1_3 = (B_CURVE * pow(D1, 3, p)) % p
                G1 = (pow(X1, 3, p) + bD1_3) % p
                G2 = (pow(X2, 3, p) + bD1_3) % p
                U = (pow(A, 3, p) - 9 * A * B * B + bD1_3) % p
                V = (3 * A * A * B - 3 * pow(B, 3, p)) % p
                if (G1 * G2) % p == (U * U + 3 * V * V) % p:
                    extra_z_ok += 1
                else:
                    violations += 1

        pref = f"p{p}"
        out[f"{pref}_s"] = s
        out[f"{pref}_z_svw"] = z_svw
        out[f"{pref}_t_count"] = p
        out[f"{pref}_sum_ok"] = sum_ok
        out[f"{pref}_prod_ok"] = prod_ok
        out[f"{pref}_norm_ok"] = norm_ok
        out[f"{pref}_affine_checked"] = aff_checked
        out[f"{pref}_affine_ok"] = aff_ok
        out[f"{pref}_extra_z_ok"] = extra_z_ok

    out["total_t_checked"] = total_t
    out["total_sum_ok"] = total_sum_ok
    out["total_prod_ok"] = total_prod_ok
    out["total_norm_ok"] = total_norm_ok
    out["total_affine_checked"] = total_affine_checked
    out["total_affine_ok"] = total_affine_ok
    out["violations"] = violations
    out["all_passed"] = violations == 0

    print(f"ECDLP_RESULT_JSON: {json.dumps(out, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
