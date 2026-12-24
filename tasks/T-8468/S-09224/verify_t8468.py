#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8468 (ECDLP.R406J0.H3):
SVW t -> -t involution and CM beta-equivariance on E_b(F_p), b=7.

For p in {1009, 2029, 4099}, b = 7, deterministic small basepoint (z,y0)
with y0^2 = z^3 + b, s^2 = -3 mod p, and beta^2 + beta + 1 = 0 mod p:
  D1 = 2(1+t^2), X1 = -z(1+t^2) - 2 s z t,
  X2 = -z(1+t^2) + 2 s z t,
  X3 = 3 z^3 (1-t^2)^2 - 4 y0^2 (1+t^2)^2,
  D3 = 3 z^2 (1-t^2)^2.
Exhaustively over all t in F_p checks:
  - t -> -t swaps X1<->X2, fixes X3, D1, D3;
  - (beta*z, y0) remains on E_b;
  - X1(beta z)=beta X1, X2(beta z)=beta X2, X3(beta z)=X3,
    D3(beta z)=beta^2 D3;
  - for every valid t (D1 != 0 and D3 != 0), the rational abscissae
    x_i = X_i/D_i satisfy x_i(beta z,t) = beta*x_i(z,t) for i=1,2,3,
    and each curve point (x_i,y_i) maps under phi(x,y)=(beta x,y) to the
    corresponding point from basepoint beta*z with identical y-coordinate.
Invalid t with vanishing denominators are reported separately; all cleared
numerators are still checked for every t.  Emits compact flat timing-free
scalar ECDLP_RESULT_JSON.  Experimental only; no ECDLP complexity or
cryptographic security claim.
"""
import json

PRIMES = (1009, 2029, 4099)
B_VALUE = 7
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
    for a in SMALL_BASES:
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


def legendre(v, p):
    v %= p
    if v == 0:
        return 0
    return 1 if pow(v, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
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


def D1(t, p):
    return (2 * (1 + t * t)) % p


def X1(z, s, t, p):
    return (-z * (1 + t * t) - 2 * s * z * t) % p


def X2(z, s, t, p):
    return (-z * (1 + t * t) + 2 * s * z * t) % p


def X3(z, y0, t, p):
    t2 = t * t % p
    return (
        3 * pow(z, 3, p) * pow(1 - t2, 2, p)
        - 4 * (y0 * y0 % p) * pow(1 + t2, 2, p)
    ) % p


def D3(z, t, p):
    t2 = t * t % p
    return (3 * z * z * pow(1 - t2, 2, p)) % p


def curve_rhs(x, b, p):
    return (pow(x, 3, p) + b) % p


def main():
    violations = 0
    out = {
        "task_id": "T-8468",
        "theorem": "ECDLP.R406J0.H3",
        "b": B_VALUE,
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_prime_ok = True
    all_setup_ok = True
    all_involution_ok = True
    all_basepoint_ok = True
    all_numerator_scaling_ok = True
    all_abscissa_scaling_ok = True
    all_valid_point_equivariance_ok = True
    total_valid_t = 0
    total_invalid_t = 0
    total_point_checks = 0
    total_point_checks_ok = 0
    total_t = 0

    for p in PRIMES:
        p_ok = is_prime(p) and p % 3 == 1
        if not p_ok:
            all_prime_ok = False
            violations += 1
        b = B_VALUE % p
        # Deterministic small basepoint z, y0 with y0^2 = z^3 + b.
        z = next(c for c in range(1, p) if legendre(curve_rhs(c, b, p), p) == 1)
        yroot = sqrt_mod(curve_rhs(z, b, p), p)
        y0 = min(yroot, p - yroot)
        # Deterministic s^2 = -3 and nontrivial cube root beta.
        s = next(c for c in range(p) if (c * c + 3) % p == 0)
        beta = next(c for c in range(2, p) if (c * c + c + 1) % p == 0)
        setup_ok = (
            p_ok
            and (y0 * y0 - curve_rhs(z, b, p)) % p == 0
            and (s * s + 3) % p == 0
            and (beta * beta + beta + 1) % p == 0
            and beta != 1
            and z % p != 0
        )
        if not setup_ok:
            all_setup_ok = False
            violations += 1
        zbeta = beta * z % p
        basepoint_preserved = (y0 * y0 - curve_rhs(zbeta, b, p)) % p == 0
        if not basepoint_preserved:
            all_basepoint_ok = False
            violations += 1

        inv_ok = 0
        num_scale_ok = 0
        valid_t = 0
        invalid_t = 0
        absc_scale_ok = 0
        point_checks = 0
        point_checks_ok = 0
        for t in range(p):
            # t -> -t involution identities (all t, cleared denominators).
            if (
                X1(z, s, (-t) % p, p) == X2(z, s, t, p)
                and X2(z, s, (-t) % p, p) == X1(z, s, t, p)
                and X3(z, y0, (-t) % p, p) == X3(z, y0, t, p)
                and D1((-t) % p, p) == D1(t, p)
                and D3(z, (-t) % p, p) == D3(z, t, p)
            ):
                inv_ok += 1
            else:
                all_involution_ok = False
                violations += 1
            # Numerator/denominator scaling under z -> beta*z (all t).
            if (
                X1(zbeta, s, t, p) == beta * X1(z, s, t, p) % p
                and X2(zbeta, s, t, p) == beta * X2(z, s, t, p) % p
                and X3(zbeta, y0, t, p) == X3(z, y0, t, p)
                and D3(zbeta, t, p) == beta * beta * D3(z, t, p) % p
            ):
                num_scale_ok += 1
            else:
                all_numerator_scaling_ok = False
                violations += 1
            d1 = D1(t, p)
            d3 = D3(z, t, p)
            d3b = D3(zbeta, t, p)
            if d1 == 0 or d3 == 0 or d3b == 0:
                invalid_t += 1
                continue
            valid_t += 1
            invd1 = pow(d1, -1, p)
            invd3 = pow(d3, -1, p)
            invd3b = pow(d3b, -1, p)
            x1 = X1(z, s, t, p) * invd1 % p
            x2 = X2(z, s, t, p) * invd1 % p
            x3 = X3(z, y0, t, p) * invd3 % p
            x1b = X1(zbeta, s, t, p) * invd1 % p
            x2b = X2(zbeta, s, t, p) * invd1 % p
            x3b = X3(zbeta, y0, t, p) * invd3b % p
            xs = [(x1, x1b), (x2, x2b), (x3, x3b)]
            ok_scale = (
                x1b == beta * x1 % p
                and x2b == beta * x2 % p
                and x3b == beta * x3 % p
            )
            if ok_scale:
                absc_scale_ok += 1
            else:
                all_abscissa_scaling_ok = False
                violations += 1
            # For every valid branch point on E_b, verify phi(x,y)=(beta x,y)
            # matches the point generated from basepoint beta*z with same y.
            for xval, xvalb in xs:
                rhs = curve_rhs(xval, b, p)
                if legendre(rhs, p) < 0:
                    continue
                y = sqrt_mod(rhs, p)
                if y is None:
                    continue
                y = min(y, p - y)
                point_checks += 1
                if (
                    xvalb == beta * xval % p
                    and curve_rhs(xvalb, b, p) == rhs
                    and min(sqrt_mod(curve_rhs(xvalb, b, p), p),
                            p - sqrt_mod(curve_rhs(xvalb, b, p), p)) == y
                ):
                    point_checks_ok += 1
                else:
                    all_valid_point_equivariance_ok = False
                    violations += 1

        total_t += p
        total_valid_t += valid_t
        total_invalid_t += invalid_t
        total_point_checks += point_checks
        total_point_checks_ok += point_checks_ok
        prefix = f"p{p}"
        out[f"{prefix}_prime_ok"] = p_ok
        out[f"{prefix}_setup_ok"] = setup_ok
        out[f"{prefix}_z"] = z
        out[f"{prefix}_y0"] = y0
        out[f"{prefix}_s"] = s
        out[f"{prefix}_beta"] = beta
        out[f"{prefix}_basepoint_beta_z_preserved_ok"] = basepoint_preserved
        out[f"{prefix}_t_total"] = p
        out[f"{prefix}_involution_t_ok"] = inv_ok
        out[f"{prefix}_numerator_scaling_t_ok"] = num_scale_ok
        out[f"{prefix}_valid_t"] = valid_t
        out[f"{prefix}_invalid_denominator_t_skipped"] = invalid_t
        out[f"{prefix}_abscissa_beta_scaling_valid_t_ok"] = absc_scale_ok
        out[f"{prefix}_valid_point_reciprocity_checks"] = point_checks
        out[f"{prefix}_valid_point_reciprocity_ok"] = point_checks_ok

    out["all_primes_ok"] = all_prime_ok
    out["all_setup_checks_ok"] = all_setup_ok
    out["all_basepoint_rotation_preserved_ok"] = all_basepoint_ok
    out["all_t_involution_identities_ok"] = all_involution_ok
    out["all_t_numerator_scaling_identities_ok"] = all_numerator_scaling_ok
    out["all_valid_t_abscissa_beta_scaling_ok"] = all_abscissa_scaling_ok
    out["all_valid_point_reciprocity_ok"] = all_valid_point_equivariance_ok
    out["total_t"] = total_t
    out["total_valid_t"] = total_valid_t
    out["total_invalid_denominator_t"] = total_invalid_t
    out["valid_point_reciprocity_checks"] = total_point_checks
    out["valid_point_reciprocity_ok"] = total_point_checks_ok
    out["ok"] = (
        violations == 0
        and all_prime_ok
        and all_setup_ok
        and all_basepoint_ok
        and all_involution_ok
        and all_numerator_scaling_ok
        and all_abscissa_scaling_ok
        and all_valid_point_equivariance_ok
        and total_point_checks_ok == total_point_checks
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8468 SVW t->-t involution + CM beta-equivariance verifier (b=7).")
    print(
        f"valid_t={total_valid_t}, invalid_t={total_invalid_t}, "
        f"point_reciprocity={total_point_checks_ok}/{total_point_checks}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
