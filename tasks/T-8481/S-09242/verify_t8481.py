#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8481 (ECDLP.R407J0.H1):
Eisenstein norm-13 factorization and live curve endomorphism identities.

For p in {1009, 2029, 4099}, b=7, curve E_b: y^2 = x^3 + b over F_p,
deterministic minimal nontrivial beta with beta^2 + beta + 1 = 0 mod p,
eta = 4 + beta, eta_bar = 3 - beta, and CM endomorphism phi(x,y) =
(beta*x, y), the verifier checks:
  - algebraic identities eta*eta_bar=13, eta+eta_bar=7,
    eta^2-7*eta+13=0, eta^6=1513+2520*beta (mod p), and the corrected
    Eisenstein norm-13 multiplicativity N(4a-b,a+3b)=13 N(a,b) with
    N(x,y)=x^2-x*y+y^2 on deterministic (a,b) samples;
  - for 100 deterministic sampled affine points per prime, the live
    endomorphisms eta(P)=[4]P+phi(P) and eta_bar(P)=[3]P-phi(P) satisfy
      eta_bar(eta(P)) = [13]P
    and
      eta(eta(P)) - [7]eta(P) + [13]P = O,
    with all intermediate points verified on E_b.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only;
no ECDLP complexity or cryptographic security claim.
"""
import json
import random

CASES = ((1009, 7), (2029, 7), (4099, 7))
SAMPLES_PER_PRIME = 100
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
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p)
    acc = None
    cur = P
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return acc


def on_curve(P, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + b)) % p == 0


def phi_point(P, beta, p):
    if P is None:
        return None
    return (beta * P[0] % p, P[1])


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
        "task_id": "T-8481",
        "theorem": "ECDLP.R407J0.H1",
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_prime_ok = True
    all_beta_ok = True
    all_algebra_ok = True
    all_eta_eta_bar_identity_ok = True
    all_eta_charpoly_identity_ok = True
    total_points_checked = 0
    total_eta_eta_bar_ok = 0
    total_eta_charpoly_ok = 0

    for p, b in CASES:
        p_ok = is_prime(p) and p % 3 == 1
        if not p_ok:
            all_prime_ok = False
            violations += 1
        beta = next(x for x in range(2, p) if (x * x + x + 1) % p == 0)
        beta_ok = (
            (beta * beta + beta + 1) % p == 0
            and beta != 1
            and pow(beta, 3, p) == 1
        )
        if not beta_ok:
            all_beta_ok = False
            violations += 1
        eta = (4 + beta) % p
        etabar = (3 - beta) % p
        eta6 = pow(eta, 6, p)

        # Algebraic identities modulo p.
        norm = lambda x, y: (x * x - x * y + y * y) % p
        algebra_ok = (
            (beta * beta + beta + 1) % p == 0
            and eta * etabar % p == 13 % p
            and (eta + etabar) % p == 7 % p
            and (eta * eta - 7 * eta + 13) % p == 0
            and eta6 == (1513 + 2520 * beta) % p
        )
        # Check corrected norm multiplicativity on deterministic (a,b) pairs.
        norm_cases_ok = 0
        norm_cases_total = 0
        for a in range(0, 12):
            for bb in range(0, 12):
                norm_cases_total += 1
                lhs = norm((4 * a - bb) % p, (a + 3 * bb) % p)
                rhs = 13 * norm(a % p, bb % p) % p
                if lhs == rhs:
                    norm_cases_ok += 1
                else:
                    violations += 1
        if norm_cases_ok != norm_cases_total:
            algebra_ok = False
        if not algebra_ok:
            all_algebra_ok = False
            violations += 1

        affine = enumerate_affine_points(b, p)
        rng = random.Random(848100 + p)
        sample = rng.sample(affine, min(SAMPLES_PER_PRIME, len(affine)))
        points_total = 0
        eta_eta_bar_ok = 0
        eta_charpoly_ok = 0

        def eta_map(P):
            return ec_add(ec_mul(4, P, p), phi_point(P, beta, p), p)

        def etabar_map(P):
            return ec_add(ec_mul(3, P, p), ec_neg(phi_point(P, beta, p), p), p)

        for P in sample:
            points_total += 1
            total_points_checked += 1
            if not on_curve(P, b, p):
                violations += 1
                continue
            phiP = phi_point(P, beta, p)
            etaP = eta_map(P)
            etabarP = etabar_map(P)
            if not (on_curve(phiP, b, p) and on_curve(etaP, b, p) and on_curve(etabarP, b, p)):
                violations += 1
                continue

            # (1) eta_bar(eta(P)) = [13]P
            lhs1 = etabar_map(etaP)
            rhs1 = ec_mul(13, P, p)
            if lhs1 == rhs1:
                eta_eta_bar_ok += 1
                total_eta_eta_bar_ok += 1
            else:
                all_eta_eta_bar_identity_ok = False
                violations += 1

            # (2) eta(eta(P)) - [7]eta(P) + [13]P = O
            eta2P = eta_map(etaP)
            lhs2 = ec_add(ec_add(eta2P, ec_neg(ec_mul(7, etaP, p), p), p), ec_mul(13, P, p), p)
            if lhs2 is None and on_curve(eta2P, b, p):
                eta_charpoly_ok += 1
                total_eta_charpoly_ok += 1
            else:
                all_eta_charpoly_identity_ok = False
                violations += 1

        prefix = f"p{p}"
        out[f"{prefix}_prime_ok"] = p_ok
        out[f"{prefix}_b"] = b
        out[f"{prefix}_beta"] = beta
        out[f"{prefix}_beta_order3_ok"] = beta_ok
        out[f"{prefix}_eta"] = eta
        out[f"{prefix}_eta_bar"] = etabar
        out[f"{prefix}_algebraic_identities_ok"] = algebra_ok
        out[f"{prefix}_norm_multiplicativity_cases_ok"] = norm_cases_ok
        out[f"{prefix}_norm_multiplicativity_cases_total"] = norm_cases_total
        out[f"{prefix}_affine_points_total"] = len(affine)
        out[f"{prefix}_sampled_points"] = points_total
        out[f"{prefix}_eta_bar_eta_eq_13P_ok"] = eta_eta_bar_ok
        out[f"{prefix}_eta_eta_minus_7eta_plus_13P_eq_O_ok"] = eta_charpoly_ok

    out["all_primes_ok"] = all_prime_ok
    out["all_beta_checks_ok"] = all_beta_ok
    out["all_algebraic_identities_ok"] = all_algebra_ok
    out["all_eta_bar_eta_eq_13P_ok"] = all_eta_eta_bar_identity_ok
    out["all_eta_charpoly_identity_ok"] = all_eta_charpoly_identity_ok
    out["total_points_checked"] = total_points_checked
    out["total_eta_bar_eta_ok"] = total_eta_eta_bar_ok
    out["total_eta_charpoly_ok"] = total_eta_charpoly_ok
    expected_total = len(CASES) * SAMPLES_PER_PRIME
    out["ok"] = (
        violations == 0
        and all_prime_ok
        and all_beta_ok
        and all_algebra_ok
        and all_eta_eta_bar_identity_ok
        and all_eta_charpoly_identity_ok
        and total_points_checked == expected_total
        and total_eta_eta_bar_ok == expected_total
        and total_eta_charpoly_ok == expected_total
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8481 Eisenstein norm-13 and live curve endomorphism verifier.")
    print(f"points={total_points_checked}, eta_bar_eta={total_eta_eta_bar_ok}, eta_char={total_eta_charpoly_ok}, violations={violations}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
