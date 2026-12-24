#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8442 (ECDLP.R372.H2):
Elligator 2 two-branch inversion and exact encode/decode round-trip.

For p in {1009, 2029, 4099}, A = 486662 mod p, B = 1, minimal non-square z,
and Montgomery curve E_{A,B}: f(u)=u^3 + A*u^2 + u:
  - enumerates every point (u,v) in E_{A,B}(F_p);
  - for every point with val = -z*u*(u+A) a nonzero quadratic residue
    (representable Elligator 2 points), computes w = sqrt(val, p), branch 1
    r_D1 = z*u, branch 2 r_D2 = z*(u+A), and verifies both cleared-denominator
    inversion identities
      (-A)*r_D1^2 = u*(r_D1^2 + z*w^2)
      -A*z*w^2 = u*(r_D2^2 + z*w^2);
  - computes representative r = min(r, p-r) in [0,(p-1)/2] via each branch
    and verifies the Elligator 2 image (branch-selected u = -A/(1+z*r^2) or
    its paired -A - u when f(u) is non-square) reproduces u identically.
Zero-val points (u=0 or u=-A) are checked for representability separately and
reported.  Exhaustive over all curve points.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only;
no ECDLP complexity or cryptographic security claim.
"""
import json

PRIMES = (1009, 2029, 4099)
CURVE_A = 486662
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
    zz = 2
    while legendre(zz, p) != -1:
        zz += 1
    m, c, t, r = s, pow(zz, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def f_curve(u, A, p):
    return (pow(u, 3, p) + A * u * u + u) % p


def elligator2_u(r, A, z, p):
    D = (1 + z * r * r) % p
    if D == 0:
        return None
    invD = pow(D, -1, p)
    u1 = (-A * invD) % p
    f1 = f_curve(u1, A, p)
    if f1 == 0 or legendre(f1, p) == 1:
        return u1
    # Paired branch: u2 = z*r^2*u1 = -A - u1.
    return (z * r * r % p) * u1 % p


def main():
    violations = 0
    out = {
        "task_id": "T-8442",
        "theorem": "ECDLP.R372.H2",
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_prime_ok = True
    all_nonzero_QR_roundtrip_ok = True
    all_branch1_identity_ok = True
    all_branch2_identity_ok = True
    total_points = 0
    total_nonzero_QR_points = 0
    total_branch1_ok = 0
    total_branch2_ok = 0
    total_zero_val_points = 0
    total_zero_val_representable_ok = 0

    for p in PRIMES:
        prime_ok = is_prime(p)
        if not prime_ok:
            all_prime_ok = False
            violations += 1
        A = CURVE_A % p
        z = 2
        while legendre(z, p) != -1:
            z += 1
        # Enumerate all points of E_{A,B}.
        points = []
        for u in range(p):
            fu = f_curve(u, A, p)
            if fu == 0:
                points.append((u, 0))
            elif legendre(fu, p) == 1:
                y = sqrt_mod(fu, p)
                points.append((u, y))
                points.append((u, (-y) % p))
        total_points += len(points)
        nonzero_qr_points = 0
        nonzero_qr_roundtrip = 0
        branch1_id_ok = 0
        branch2_id_ok = 0
        zero_val_points = 0
        zero_val_representable_ok = 0
        for u, v in points:
            val = (-z * u * (u + A)) % p
            if val == 0:
                zero_val_points += 1
                r = 0
                if elligator2_u(r, A, z, p) == u:
                    zero_val_representable_ok += 1
                continue
            if legendre(val, p) != 1:
                continue
            nonzero_qr_points += 1
            w = sqrt_mod(val, p)
            rD1 = (z * u) % p
            rD2 = (z * (u + A)) % p
            if (-A * rD1 * rD1) % p == (u * (rD1 * rD1 + z * w * w)) % p:
                branch1_id_ok += 1
            else:
                all_branch1_identity_ok = False
                violations += 1
            if (-A * z * w * w) % p == (u * (rD2 * rD2 + z * w * w)) % p:
                branch2_id_ok += 1
            else:
                all_branch2_identity_ok = False
                violations += 1
            r1 = (w * pow((z * u) % p, -1, p)) % p
            r2 = (w * pow((z * (u + A)) % p, -1, p)) % p
            r1 = min(r1, p - r1)
            r2 = min(r2, p - r2)
            if 0 <= r1 <= (p - 1) // 2 and 0 <= r2 <= (p - 1) // 2:
                pass
            else:
                violations += 1
            if elligator2_u(r1, A, z, p) == u and elligator2_u(r2, A, z, p) == u:
                nonzero_qr_roundtrip += 1
            else:
                all_nonzero_QR_roundtrip_ok = False
                violations += 1
        total_nonzero_QR_points += nonzero_qr_points
        total_branch1_ok += branch1_id_ok
        total_branch2_ok += branch2_id_ok
        total_zero_val_points += zero_val_points
        total_zero_val_representable_ok += zero_val_representable_ok
        if nonzero_qr_roundtrip != nonzero_qr_points:
            all_nonzero_QR_roundtrip_ok = False
        prefix = f"p{p}"
        out[f"{prefix}_prime_ok"] = prime_ok
        out[f"{prefix}_A"] = A
        out[f"{prefix}_min_nonresidue_z"] = z
        out[f"{prefix}_points_total"] = len(points)
        out[f"{prefix}_nonzero_QR_points"] = nonzero_qr_points
        out[f"{prefix}_nonzero_QR_roundtrip_ok"] = nonzero_qr_roundtrip
        out[f"{prefix}_branch1_identity_ok"] = branch1_id_ok
        out[f"{prefix}_branch2_identity_ok"] = branch2_id_ok
        out[f"{prefix}_zero_val_points"] = zero_val_points
        out[f"{prefix}_zero_val_representable_ok"] = zero_val_representable_ok

    out["all_primes_ok"] = all_prime_ok
    out["all_nonzero_QR_branch_roundtrips_ok"] = all_nonzero_QR_roundtrip_ok
    out["all_branch1_identities_ok"] = all_branch1_identity_ok
    out["all_branch2_identities_ok"] = all_branch2_identity_ok
    out["total_curve_points"] = total_points
    out["total_nonzero_QR_points"] = total_nonzero_QR_points
    out["total_nonzero_QR_roundtrips_ok"] = total_nonzero_QR_points if all_nonzero_QR_roundtrip_ok else -1
    out["total_branch1_identities_ok"] = total_branch1_ok
    out["total_branch2_identities_ok"] = total_branch2_ok
    out["total_zero_val_points"] = total_zero_val_points
    out["total_zero_val_representable_ok"] = total_zero_val_representable_ok
    out["ok"] = (
        violations == 0
        and all_prime_ok
        and all_nonzero_QR_roundtrip_ok
        and all_branch1_identity_ok
        and all_branch2_identity_ok
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8442 Elligator 2 branch inversion + exhaustive encode/decode round-trip verifier.")
    print(f"nonzero-QR points={total_nonzero_QR_points}, zero-val points={total_zero_val_points}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
