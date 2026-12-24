#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8441 (ECDLP.R372.H1):
Elligator 2 twist-pairing identity and full-field coverage on E_{A,B}.

For p in {1009, 2029, 4099}, Curve25519-style A = 486662 mod p, B = 1,
minimal non-square z, and Montgomery curve E_{A,B}: f(u)=u^3+A*u^2+u:
for every r in F_p with D = 1 + z*r^2 != 0:
  u1 = -A / D,  u2 = -A*z*r^2 / D,
verifies:
  - u1 + u2 = -A and u2 = z*r^2*u1 (mod p);
  - f(u2) = z*r^2 * f(u1) (mod p);
  - at least one of u1,u2 has f(u) a quadratic residue (including 0), so
    yields a valid point on E_{A,B}(F_p) (curve-hit coverage 100%).
Exhaustively checks all r in F_p and reports excluded D=0 values.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only;
no ECDLP complexity or cryptographic security claim.
"""
import json

PRIMES = (1009, 2029, 4099)
CURVE_A = 486662
CURVE_B = 1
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


def main():
    violations = 0
    out = {
        "task_id": "T-8441",
        "theorem": "ECDLP.R372.H1",
        "curve_B": CURVE_B,
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_prime_ok = True
    all_z_nonsquare_ok = True
    all_identity_ok = True
    all_coverage_ok = True
    total_checked = 0
    total_covered = 0
    total_D0 = 0

    for cidx, p in enumerate(PRIMES):
        prime_ok = is_prime(p)
        if not prime_ok:
            all_prime_ok = False
            violations += 1
        A = CURVE_A % p
        z = 2
        while legendre(z, p) != -1:
            z += 1
        z_ok = legendre(z, p) == -1
        if not z_ok:
            all_z_nonsquare_ok = False
            violations += 1
        checks = 0
        d0 = 0
        identity_ok = 0
        covered = 0
        both_covered = 0
        neither = 0
        for r in range(p):
            r2 = (r * r) % p
            D = (1 + z * r2) % p
            if D == 0:
                d0 += 1
                continue
            checks += 1
            invD = pow(D, -1, p)
            u1 = (-A * invD) % p
            u2 = (-A * z * r2 * invD) % p
            f1 = (pow(u1, 3, p) + A * u1 * u1 + u1) % p
            f2 = (pow(u2, 3, p) + A * u2 * u2 + u2) % p
            if (u1 + u2 + A) % p == 0 and (u2 - z * r2 * u1) % p == 0:
                pass
            else:
                violations += 1
            if f2 == (z * r2 * f1) % p:
                identity_ok += 1
            else:
                violations += 1
            hit1 = f1 == 0 or legendre(f1, p) == 1
            hit2 = f2 == 0 or legendre(f2, p) == 1
            if hit1 and hit2:
                both_covered += 1
            if hit1 or hit2:
                covered += 1
            else:
                neither += 1
                violations += 1
        if identity_ok != checks:
            all_identity_ok = False
        if covered != checks or neither != 0:
            all_coverage_ok = False
        total_checked += checks
        total_covered += covered
        total_D0 += d0
        prefix = f"p{p}"
        out[f"{prefix}_prime_ok"] = prime_ok
        out[f"{prefix}_A"] = A
        out[f"{prefix}_min_nonresidue_z"] = z
        out[f"{prefix}_z_nonsquare_ok"] = z_ok
        out[f"{prefix}_r_total"] = p
        out[f"{prefix}_D_eq_0_excluded"] = d0
        out[f"{prefix}_checked"] = checks
        out[f"{prefix}_identity_f2_eq_zr2_f1_ok"] = identity_ok
        out[f"{prefix}_curve_hit_ok"] = covered
        out[f"{prefix}_curve_hit_rate"] = round(covered / checks, 8) if checks else 0.0
        out[f"{prefix}_both_branches_hit_count"] = both_covered

    out["all_primes_ok"] = all_prime_ok
    out["all_z_nonsquare_ok"] = all_z_nonsquare_ok
    out["all_twist_pairing_identities_ok"] = all_identity_ok
    out["all_curve_hits_ok"] = all_coverage_ok
    out["total_checked"] = total_checked
    out["total_curve_hits_ok"] = total_covered
    out["total_D_eq_0_excluded"] = total_D0
    out["ok"] = (
        violations == 0
        and all_prime_ok
        and all_z_nonsquare_ok
        and all_identity_ok
        and all_coverage_ok
        and total_covered == total_checked
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8441 Elligator 2 twist-pairing identity + full-field curve-hit verifier.")
    print(f"checked={total_checked}, hits={total_covered}, D=0 excluded={total_D0}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
