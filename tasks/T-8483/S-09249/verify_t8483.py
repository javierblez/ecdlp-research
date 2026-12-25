#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8483 (ECDLP.R407J0.H3):
isomorphism E_{eta^6*b} ~ E_b and explicit Velu 13-isogeny equality
iota o psi_13 = [4]P + phi(P) on all non-kernel affine points.

Explicit inline curves (p, b, beta):
  (157, 15, 12), (547, 4, 40), (1171, 2, 420), (1951, 1, 76)
with beta^2 + beta + 1 = 0 mod p, eta = 4 + beta, eta_bar = 3 - beta,
E_b: y^2 = x^3 + b over F_p, phi(x,y) = (beta*x, y).

For each curve the verifier:
  - checks p prime and p=1 mod3, beta^2+beta+1=0, beta^3=1, b!=0;
  - enumerates E_b(F_p), identifies the 13-point kernel G of [4]+phi
    (O plus 12 nonzero points), and verifies [4]P+phi(P)=O for each;
  - evaluates the explicit Velu 13-isogeny as a sum over the 12 nonzero
    kernel points (equivalently the 6 kernel pairs +/-Q):
        X(P) = x(P) + sum_{Q != O} (x(P+Q) - x(Q))
        Y(P) = y(P) + sum_{Q != O} (y(P+Q) - y(Q))   (sum y(Q)=0)
    and checks (X,Y) lies on E_{eta^6*b};
  - applies iota(X,Y) = (X/eta^2, Y/eta^3) and confirms
        iota(psi_13(P)) == [4]P + phi(P)
    in both coordinates for 100% of non-kernel affine points P in E_b(F_p);
  - checks eta^2*eta_bar^2=13^2 and eta^3*eta_bar^3=13^3 mod p.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only;
no ECDLP complexity or cryptographic security claim.
"""
import json

CURVES = ((157, 15, 12), (547, 4, 40), (1171, 2, 420), (1951, 1, 76))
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


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    acc = None
    cur = P
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return acc


def enumerate_affine_points(b, p):
    pts = []
    for x in range(p):
        y = sqrt_mod(pow(x, 3, p) + b, p)
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (-y) % p))
    return pts


def main():
    violations = 0
    out = {
        "task_id": "T-8483",
        "theorem": "ECDLP.R407J0.H3",
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_basic_ok = True
    all_kernel_ok = True
    all_velu_on_codomain_ok = True
    all_iso_eta_equality_ok = True
    total_non_kernel = 0
    total_velu_on_codomain_ok = 0
    total_iso_eta_equality_ok = 0

    for p, b, beta in CURVES:
        b %= p
        beta %= p
        p_ok = is_prime(p) and p % 3 == 1
        beta_ok = (
            (beta * beta + beta + 1) % p == 0
            and beta != 1
            and pow(beta, 3, p) == 1
        )
        eta = (4 + beta) % p
        etabar = (3 - beta) % p
        eta_inv2 = pow(eta * eta % p, -1, p)
        eta_inv3 = pow(pow(eta, 3, p), -1, p)
        eta6_b = pow(eta, 6, p) * b % p
        norm_ok = (
            eta * etabar % p == 13
            and eta * eta % p * (etabar * etabar % p) % p == 169 % p
            and pow(eta, 3, p) * pow(etabar, 3, p) % p == pow(13, 3, p)
        )
        basic_ok = p_ok and beta_ok and norm_ok and (b != 0)
        if not basic_ok:
            all_basic_ok = False
            violations += 1

        affine = enumerate_affine_points(b, p)

        def phi_point(P):
            return (beta * P[0] % p, P[1])

        def is_kernel_point(P):
            if P is None:
                return True
            return ec_add(ec_mul(4, P, p), phi_point(P), p) is None

        ker = [P for P in affine if is_kernel_point(P)]
        kernel_ok = len(ker) == 12 and all(
            is_kernel_point(P) for P in ker
        )
        if not kernel_ok:
            all_kernel_ok = False
            violations += 1
        ker_set = set(ker)

        def eta_map(P):
            return ec_add(ec_mul(4, P, p), phi_point(P), p)

        # Precompute kernel coordinates for the explicit Velu sum over 6 pairs
        # (implemented by summing over all 12 nonzero points ±Q).
        ker_xy = [(P[0], P[1]) for P in ker]
        nonkernel = [P for P in affine if P not in ker_set]
        velu_on_codomain_ok = 0
        iso_eta_equality_ok = 0

        for P in nonkernel:
            total_non_kernel += 1
            xP, yP = P
            X, Y = xP, yP
            valid_sum = True
            for xq, yq in ker_xy:
                R = ec_add(P, (xq, yq), p)
                if R is None:
                    valid_sum = False
                    break
                X = (X + R[0] - xq) % p
                Y = (Y + R[1] - yq) % p
            if not valid_sum:
                violations += 1
                continue
            if (Y * Y - (pow(X, 3, p) + eta6_b)) % p == 0:
                velu_on_codomain_ok += 1
                total_velu_on_codomain_ok += 1
            else:
                all_velu_on_codomain_ok = False
                violations += 1

            # iota(X,Y) = (X/eta^2, Y/eta^3)
            x_iso = X * eta_inv2 % p
            y_iso = Y * eta_inv3 % p
            target = eta_map(P)
            if (x_iso, y_iso) == target:
                iso_eta_equality_ok += 1
                total_iso_eta_equality_ok += 1
            else:
                all_iso_eta_equality_ok = False
                violations += 1

        prefix = f"p{p}"
        out[f"{prefix}_prime_ok"] = p_ok
        out[f"{prefix}_b"] = b
        out[f"{prefix}_beta"] = beta
        out[f"{prefix}_beta_order3_ok"] = beta_ok
        out[f"{prefix}_eta"] = eta
        out[f"{prefix}_eta_bar"] = etabar
        out[f"{prefix}_eta6_b"] = eta6_b
        out[f"{prefix}_basic_identities_ok"] = basic_ok
        out[f"{prefix}_affine_points_total"] = len(affine)
        out[f"{prefix}_kernel_nontrivial_count"] = len(ker)
        out[f"{prefix}_kernel_12_ok"] = kernel_ok
        out[f"{prefix}_nonkernel_affine_total"] = len(nonkernel)
        out[f"{prefix}_velu_image_on_codomain_ok"] = velu_on_codomain_ok
        out[f"{prefix}_iso_psi_eq_eta_ok"] = iso_eta_equality_ok

    out["all_curve_basic_ok"] = all_basic_ok
    out["all_kernel_12_ok"] = all_kernel_ok
    out["all_velu_images_on_codomain_ok"] = all_velu_on_codomain_ok
    out["all_iso_psi_equals_eta_on_nonkernel_ok"] = all_iso_eta_equality_ok
    out["total_non_kernel_affine_points"] = total_non_kernel
    out["total_velu_on_codomain_ok"] = total_velu_on_codomain_ok
    out["total_iso_psi_equals_eta_ok"] = total_iso_eta_equality_ok
    out["ok"] = (
        violations == 0
        and all_basic_ok
        and all_kernel_ok
        and all_velu_on_codomain_ok
        and all_iso_eta_equality_ok
        and total_non_kernel == total_velu_on_codomain_ok
        and total_non_kernel == total_iso_eta_equality_ok
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8483 Velu 13-isogeny and E_{eta^6 b} ~ E_b isomorphism verifier.")
    print(
        f"nonkernel={total_non_kernel}, velu_on_codomain={total_velu_on_codomain_ok}, "
        f"iso_psi_eq_eta={total_iso_eta_equality_ok}, violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
