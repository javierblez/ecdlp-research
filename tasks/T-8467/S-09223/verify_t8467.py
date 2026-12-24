#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8467 (ECDLP.R406J0.H2):
Shallue-van de Woestijne (SVW) master identity G3 = -y0^2 * G1 * G2 and
100% curve-hitting guarantee on E_7 : y^2 = x^3 + 7 over F_p for
p in {1009, 2029, 4099}.

For each prime p in {1009, 2029, 4099} (all p = 1 mod 3) with b = 7:
  - finds minimal s in [1, (p-1)/2] with s^2 = -3 (mod p);
  - finds minimal z >= 1 with y0^2 = z^3 + 7 (mod p) nonzero QR and
    minimal y0 in [1, (p-1)/2];
  - exhaustively iterates over all t in F_p, excluding exactly those t with
    1 + t^2 = 0 or 1 - t^2 = 0 (mod p);
  - for every valid t, verifies:
      1. G3 = -y0^2 * G1 * G2 (mod p);
      2. D3 * G1 * G2 * G3 = (s * z * y0 * (1 - t^2) * G1 * G2)^2 (mod p);
      3. rational product f(x1)*f(x2)*f(x3) = (s*z*y0*(1-t^2)*G1*G2 / (D1^3*D3^2))^2 (mod p);
      4. at least one of x1, x2, x3 has f(x_i) = x_i^3 + 7 a quadratic residue
         (or 0), extracts y = sqrt(f(x_i), p), and confirms y^2 = x_i^3 + 7 (mod p)
         on E_7(F_p) (100% curve-hitting guarantee).

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json

PRIMES = (1009, 2029, 4099)
CURVE_B = 7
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


def build_sqrt_table(p):
    """Exact lookup table mapping each quadratic residue v in F_p to minimal sqrt(v)."""
    tbl = {0: 0}
    for y in range(1, (p - 1) // 2 + 1):
        tbl[(y * y) % p] = y
    return tbl


def main():
    violations = 0
    out = {
        "task_id": "T-8467",
        "theorem": "ECDLP.R406J0.H2",
        "curve_b": CURVE_B,
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_primes_ok = True
    all_master_ok = True
    all_sq_prod_ok = True
    all_rat_prod_ok = True
    all_curve_hits_ok = True
    total_valid_t = 0
    total_excluded_t = 0
    total_hits_ok = 0

    for p in PRIMES:
        prime_ok = is_prime(p) and (p % 3 == 1)
        if not prime_ok:
            all_primes_ok = False
            violations += 1

        sqrt_tbl = build_sqrt_table(p)
        s = sqrt_tbl[(-3) % p]
        if (s * s + 3) % p != 0:
            violations += 1

        # Minimal z >= 1 with z^3 + b a nonzero quadratic residue mod p
        z = None
        y0 = None
        for cand_z in range(1, p):
            rhs = (pow(cand_z, 3, p) + CURVE_B) % p
            if rhs != 0 and rhs in sqrt_tbl:
                z = cand_z
                y0 = sqrt_tbl[rhs]
                break
        if z is None or (y0 * y0 - (pow(z, 3, p) + CURVE_B)) % p != 0:
            violations += 1

        b = CURVE_B % p
        y0_sq = (y0 * y0) % p
        z2 = (z * z) % p
        z3 = (z2 * z) % p

        excluded = 0
        valid_t = 0
        master_ok = 0
        sq_prod_ok = 0
        rat_prod_ok = 0
        hits_ok = 0
        first_hit_x1 = 0
        first_hit_x2 = 0
        first_hit_x3 = 0

        for t in range(p):
            t2 = (t * t) % p
            one_plus = (1 + t2) % p
            one_minus = (1 - t2) % p
            if one_plus == 0 or one_minus == 0:
                excluded += 1
                continue
            valid_t += 1

            D1 = (2 * one_plus) % p
            X1 = (-z * one_plus - 2 * s * z * t) % p
            X2 = (-z * one_plus + 2 * s * z * t) % p
            D1_3 = pow(D1, 3, p)
            G1 = (pow(X1, 3, p) + b * D1_3) % p
            G2 = (pow(X2, 3, p) + b * D1_3) % p

            om2 = (one_minus * one_minus) % p
            op2 = (one_plus * one_plus) % p
            X3 = (3 * z3 * om2 - 4 * y0_sq * op2) % p
            D3 = (3 * z2 * om2) % p
            D3_3 = pow(D3, 3, p)
            G3 = (pow(X3, 3, p) + b * D3_3) % p

            # 1. Master identity G3 = -y0^2 * G1 * G2
            if G3 == (-y0_sq * G1 * G2) % p:
                master_ok += 1
            else:
                all_master_ok = False
                violations += 1

            # 2. Cleared-denominator square product identity
            root_num = (s * z * y0 * one_minus * G1 * G2) % p
            if (D3 * G1 * G2 * G3) % p == (root_num * root_num) % p:
                sq_prod_ok += 1
            else:
                all_sq_prod_ok = False
                violations += 1

            # 3. Rational abscissae x1, x2, x3 and f(x1)*f(x2)*f(x3) = square
            inv_D1 = pow(D1, -1, p)
            inv_D3 = pow(D3, -1, p)
            x1 = (X1 * inv_D1) % p
            x2 = (X2 * inv_D1) % p
            x3 = (X3 * inv_D3) % p
            f1 = (pow(x1, 3, p) + b) % p
            f2 = (pow(x2, 3, p) + b) % p
            f3 = (pow(x3, 3, p) + b) % p
            denom = (D1_3 * D3 * D3) % p
            rat_root = (root_num * pow(denom, -1, p)) % p
            if (f1 * f2 * f3) % p == (rat_root * rat_root) % p:
                rat_prod_ok += 1
            else:
                all_rat_prod_ok = False
                violations += 1

            # 4. 100% curve-hitting check with explicit y-coordinate verification
            hit_pt = None
            if f1 in sqrt_tbl:
                hit_pt = (x1, sqrt_tbl[f1])
                first_hit_x1 += 1
            elif f2 in sqrt_tbl:
                hit_pt = (x2, sqrt_tbl[f2])
                first_hit_x2 += 1
            elif f3 in sqrt_tbl:
                hit_pt = (x3, sqrt_tbl[f3])
                first_hit_x3 += 1

            if hit_pt is not None:
                hx, hy = hit_pt
                if (hy * hy - (pow(hx, 3, p) + b)) % p == 0:
                    hits_ok += 1
                else:
                    all_curve_hits_ok = False
                    violations += 1
            else:
                all_curve_hits_ok = False
                violations += 1

        if master_ok != valid_t:
            all_master_ok = False
        if sq_prod_ok != valid_t:
            all_sq_prod_ok = False
        if rat_prod_ok != valid_t:
            all_rat_prod_ok = False
        if hits_ok != valid_t:
            all_curve_hits_ok = False

        total_valid_t += valid_t
        total_excluded_t += excluded
        total_hits_ok += hits_ok

        pref = f"p{p}"
        out[f"{pref}_prime_1mod3_ok"] = prime_ok
        out[f"{pref}_s_sqrt_neg3"] = s
        out[f"{pref}_base_z"] = z
        out[f"{pref}_base_y0"] = y0
        out[f"{pref}_t_excluded"] = excluded
        out[f"{pref}_t_valid"] = valid_t
        out[f"{pref}_master_identity_ok"] = master_ok
        out[f"{pref}_square_product_ok"] = sq_prod_ok
        out[f"{pref}_rational_product_sq_ok"] = rat_prod_ok
        out[f"{pref}_curve_hits_ok"] = hits_ok
        out[f"{pref}_curve_hit_rate"] = round(hits_ok / valid_t, 8) if valid_t else 0.0
        out[f"{pref}_first_hit_x1"] = first_hit_x1
        out[f"{pref}_first_hit_x2"] = first_hit_x2
        out[f"{pref}_first_hit_x3"] = first_hit_x3

    out["all_primes_ok"] = all_primes_ok
    out["all_master_identities_ok"] = all_master_ok
    out["all_square_products_ok"] = all_sq_prod_ok
    out["all_rational_products_sq_ok"] = all_rat_prod_ok
    out["all_curve_hits_ok"] = all_curve_hits_ok
    out["total_t_excluded"] = total_excluded_t
    out["total_t_valid"] = total_valid_t
    out["total_curve_hits_ok"] = total_hits_ok
    out["ok"] = (
        violations == 0
        and all_primes_ok
        and all_master_ok
        and all_sq_prod_ok
        and all_rat_prod_ok
        and all_curve_hits_ok
        and total_hits_ok == total_valid_t
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8467 SVW master identity + 100% curve-hitting verifier on E_7(F_p).")
    print(f"valid_t={total_valid_t}, excluded_t={total_excluded_t}, hits={total_hits_ok}, violations={violations}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
