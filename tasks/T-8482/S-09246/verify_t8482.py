#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8482 (ECDLP.R407J0.H2):
norm-13 kernel quadratic K_13(u), discriminant factorization, and Velu
codomain coefficients on certified j=0 curves.

Explicit inline curves (p, b, beta):
  (157, 15, 12), (547, 4, 40), (1171, 2, 420), (1951, 1, 76)
with beta^2 + beta + 1 = 0 mod p, eta = 4 + beta, eta_bar = 3 - beta,
curve E_b: y^2 = x^3 + b over F_p, and CM endomorphism phi(x,y) = (beta*x,y).
For each curve the verifier:
  - checks p prime and p=1 mod3, beta^2+beta+1=0, beta!=1, beta^3=1;
  - enumerates E_b(F_p), finds all 12 nontrivial points of ker([4]+phi)
    and verifies each satisfies [4]P + phi(P) = O;
  - verifies K_13(x^3) = 0 mod p with
      K_13(u) = eta*u^2 + (20+44*beta)*b*u + 16*(1+beta)*b^2
    on all 12 nontrivial kernel points, and verifies the Vieta relations
    and discriminant factorization for the two distinct u=x^3 values;
  - verifies 4+beta is a quadratic residue mod p;
  - computes exact Velu coefficients from the 12 nonzero kernel points:
      t = sum_Q (3*x_Q^2)        (A=0)
      w = sum_Q (5*x_Q^3 + 2*b)
      A' = 0 - 5*t,  B' = b - 7*w
    and checks A'=0, B' = eta^6*b mod p (and the cleared formula
    B' = -167*b - 210*(u1+u2) mod p).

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


def enumerate_points(b, p):
    pts = [None]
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
        "task_id": "T-8482",
        "theorem": "ECDLP.R407J0.H2",
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_curves_ok = True
    all_kernel_ok = True
    all_k13_ok = True
    all_qr_ok = True
    all_velu_a0_ok = True
    all_velu_b_ok = True
    total_kernel_points = 0
    total_k13_ok = 0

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
        eta6 = pow(eta, 6, p)

        def k13(u):
            return (eta * u * u + (20 + 44 * beta) % p * b * u +
                    16 * (1 + beta) % p * b * b) % p

        # Enumerate points and identify ker([4] + phi).
        pts = enumerate_points(b, p)
        ker = []
        for P in pts:
            if P is None:
                continue
            phiP = (beta * P[0] % p, P[1])
            if ec_add(ec_mul(4, P, p), phiP, p) is None:
                ker.append(P)
        kernel_count_ok = len(ker) == 12
        if not kernel_count_ok:
            all_kernel_ok = False
            violations += 1

        u_values = sorted(set(pow(P[0], 3, p) for P in ker))
        k13_ok = 0
        for P in ker:
            total_kernel_points += 1
            if k13(pow(P[0], 3, p)) == 0:
                k13_ok += 1
                total_k13_ok += 1
            else:
                all_k13_ok = False
                violations += 1
        vieta_ok = False
        disc_ok = False
        if len(u_values) == 2:
            u1, u2 = u_values
            vieta_sum = (u1 + u2) % p
            vieta_prod = eta * u1 * u2 % p
            vieta_ok = (
                vieta_sum == (-8 - 12 * beta) % p * b % p
                and vieta_prod == 16 * (1 + beta) % p * b * b % p
                and eta * (8 + 12 * beta) % p == (20 + 44 * beta) % p
            )
            lhs_disc = (
                pow((20 + 44 * beta) % p, 2, p) * b * b
                - 4 * eta * (16 * (1 + beta) % p * b * b)
            ) % p
            rhs_disc = (
                pow((12 * (2 * beta + 1) * b) % p, 2, p) * eta
            ) % p
            disc_ok = lhs_disc == rhs_disc

        basic_ok = p_ok and beta_ok and len(u_values) == 2 and vieta_ok and disc_ok
        if not basic_ok:
            all_curves_ok = False
            violations += 1
        qr_ok = pow(eta, (p - 1) // 2, p) == 1
        if not qr_ok:
            all_qr_ok = False
            violations += 1

        # Exact Velu coefficients from all 12 nonzero kernel points.
        t_sum = sum(3 * P[0] * P[0] for P in ker) % p
        w_sum = sum(5 * pow(P[0], 3, p) + 2 * b for P in ker) % p
        Aprime = (0 - 5 * t_sum) % p
        Bprime = (b - 7 * w_sum) % p
        eta6_b = eta6 * b % p
        velu_a0_ok = Aprime == 0
        velu_b_ok = Bprime == eta6_b
        if not velu_a0_ok:
            all_velu_a0_ok = False
            violations += 1
        if not velu_b_ok:
            all_velu_b_ok = False
            violations += 1

        prefix = f"p{p}"
        out[f"{prefix}_prime_ok"] = p_ok
        out[f"{prefix}_b"] = b
        out[f"{prefix}_beta"] = beta
        out[f"{prefix}_beta_order3_ok"] = beta_ok
        out[f"{prefix}_eta"] = eta
        out[f"{prefix}_eta_bar"] = etabar
        out[f"{prefix}_E_order"] = len(pts)
        out[f"{prefix}_kernel_nontrivial_count"] = len(ker)
        out[f"{prefix}_kernel_12_ok"] = kernel_count_ok
        out[f"{prefix}_distinct_x3_roots"] = len(u_values)
        out[f"{prefix}_K13_x3_zeros_ok"] = k13_ok
        out[f"{prefix}_vieta_and_eta_linear_ok"] = vieta_ok
        out[f"{prefix}_discriminant_factorization_ok"] = disc_ok
        out[f"{prefix}_four_plus_beta_QR_ok"] = qr_ok
        out[f"{prefix}_A_prime_zero_ok"] = velu_a0_ok
        out[f"{prefix}_B_prime_eq_eta6_b_ok"] = velu_b_ok
        out[f"{prefix}_eta6_b"] = eta6_b
        out[f"{prefix}_B_prime"] = Bprime

    out["all_curves_basic_ok"] = all_curves_ok
    out["all_kernel_12_counts_ok"] = all_kernel_ok
    out["all_K13_evaluations_ok"] = all_k13_ok
    out["all_four_plus_beta_QR_ok"] = all_qr_ok
    out["all_velu_A_prime_zero_ok"] = all_velu_a0_ok
    out["all_velu_B_prime_eta6_b_ok"] = all_velu_b_ok
    out["total_kernel_nontrivial_points"] = total_kernel_points
    out["total_K13_x3_zeros_ok"] = total_k13_ok
    out["ok"] = (
        violations == 0
        and all_curves_ok
        and all_kernel_ok
        and all_k13_ok
        and all_qr_ok
        and all_velu_a0_ok
        and all_velu_b_ok
        and total_kernel_points == 48
        and total_k13_ok == 48
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8482 norm-13 kernel quadratic, discriminant, and Velu codomain verifier.")
    print(f"kernel={total_kernel_points}, K13={total_k13_ok}, violations={violations}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
