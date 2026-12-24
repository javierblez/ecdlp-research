#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8443 (ECDLP.R372.H3):
Montgomery discriminant identity and exact 2-to-1 Elligator 2 fibers.

For p in {1009, 2029, 4099}, A = 486662 mod p, B = 1, minimal non-square z:
  - verifies the Montgomery/short-Weierstrass discriminant identity
      4*(3*(3-A^2))^3 + 27*(2*A^3-9*A)^2 = 729*(4-A^2) (mod p);
  - defines the true two-branch Elligator 2 map r |-> point on
    E_{A,B}(F_p) itself: u1=-A/(1+z*r^2), canonical y when f(u1) is QR;
    otherwise u2=-A-u1 with opposite y-sign; D=0 maps to O; exhaustively
    evaluates all r in F_p:
      * verifies r and -r map to the same image point for all r;
      * verifies image size and fiber cardinalities: exactly one singleton
        fiber (r=0) and every other fiber has cardinality exactly 2;
      * compares image size to |E_{A,B}(F_p)|/2 (exact Legendre point count);
  - verifies the fiber-shift identity
      (-A) D2 - (-A) D1 = A z (r1-r2)(r1+r2)
    on deterministic pairs.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only;
no ECDLP complexity or cryptographic security claim.
"""
import hashlib
import json

PRIMES = (1009, 2029, 4099)
CURVE_A = 486662
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
SAMPLE_PAIRS = 100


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


def elligator2_image(r, A, z, p):
    """True two-branch Elligator 2 map from F_p into E_{A,B}(F_p) itself.

    Branch 1: u1 = -A/(1+z*r^2). If f(u1) is QR (or 0), return (u1, y)
    with canonical y=min(root,p-root).
    Branch 2: if f(u1) is QNR, use the paired branch u2=-A-u1 and the
    opposite y-sign, return (u2, -y mod p) with canonical root y of f(u2).
    D=0 maps to the point at infinity O.
    """
    D = (1 + z * r * r) % p
    if D == 0:
        return (0, 0, 0)  # point at infinity O
    u1 = (-A * pow(D, -1, p)) % p
    f1 = f_curve(u1, A, p)
    if f1 == 0 or legendre(f1, p) == 1:
        y = sqrt_mod(f1, p)
        y = min(y, p - y)
        return (1, u1, y)
    u2 = (-A - u1) % p
    f2 = f_curve(u2, A, p)
    y = sqrt_mod(f2, p)
    y = min(y, p - y)
    return (1, u2, (-y) % p)


def main():
    violations = 0
    out = {
        "task_id": "T-8443",
        "theorem": "ECDLP.R372.H3",
        "fiber_sample_pairs_per_prime": SAMPLE_PAIRS,
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_prime_ok = True
    all_image_valid = True
    all_pair_symmetry_ok = True
    all_fiber_ok = True
    all_disc_ok = True
    all_density_ok = True
    all_fiber_identity_ok = True

    for p in PRIMES:
        prime_ok = is_prime(p)
        if not prime_ok:
            all_prime_ok = False
            violations += 1
        A = CURVE_A % p
        z = 2
        while legendre(z, p) != -1:
            z += 1
        # Exact E_{A,B} and twist orders by Legendre summation.
        qr = bytearray(p)
        for yy in range(1, (p - 1) // 2 + 1):
            qr[(yy * yy) % p] = 1
        NE = p + 1 + sum(
            1 if qr[f_curve(u, A, p)] else -1
            for u in range(p) if f_curve(u, A, p) != 0
        )
        # D=0 -> O; map all r.
        images = []
        for r in range(p):
            key = elligator2_image(r, A, z, p)
            tag, u, y = key
            if tag == 0:
                valid = True
            else:
                valid = (y * y - f_curve(u, A, p)) % p == 0
            if not valid:
                all_image_valid = False
                violations += 1
            images.append(key)
        # Check r and -r map to same image point.
        pair_sym_ok = 0
        for r in range(1, (p - 1) // 2 + 1):
            if images[r] == images[p - r]:
                pair_sym_ok += 1
            else:
                all_pair_symmetry_ok = False
                violations += 1
        # Fiber multiplicities.
        fibers = {}
        for r, key in enumerate(images):
            fibers.setdefault(key, []).append(r)
        size_counts = {}
        for key, rs in fibers.items():
            size_counts[len(rs)] = size_counts.get(len(rs), 0) + 1
        singleton_keys = [key for key, rs in fibers.items() if len(rs) == 1]
        singleton_r0_ok = (
            len(singleton_keys) == 1
            and fibers[singleton_keys[0]] == [0]
        )
        nonzero_fibers_size2_ok = (
            size_counts.get(1, 0) == 1
            and size_counts.get(2, 0) == (p - 1) // 2
            and sum(v for k, v in size_counts.items() if k not in (1, 2)) == 0
        )
        if not (singleton_r0_ok and nonzero_fibers_size2_ok):
            all_fiber_ok = False
            violations += 1
        image_size = len(fibers)
        expected_image = (p + 1) // 2
        density = image_size / NE
        ratio_half = (2.0 * image_size) / NE
        density_ok = abs(ratio_half - 1.0) <= 0.10
        if not density_ok:
            all_density_ok = False
            violations += 1
        # Discriminant identity and fiber-shift identity samples.
        disc_lhs = (
            4 * pow(3 * (3 - A * A) % p, 3, p)
            + 27 * pow(2 * pow(A, 3, p) - 9 * A, 2, p)
        ) % p
        disc_rhs = (729 * (4 - A * A)) % p
        disc_identity_ok = disc_lhs == disc_rhs
        disc_nonzero_ok = disc_rhs != 0
        if not (disc_identity_ok and disc_nonzero_ok):
            all_disc_ok = False
            violations += 1
        fiber_id_ok = 0
        for i in range(SAMPLE_PAIRS):
            h1 = hashlib.sha256(f"T-8443:{p}:r1:{i}".encode("ascii")).digest()
            h2 = hashlib.sha256(f"T-8443:{p}:r2:{i}".encode("ascii")).digest()
            r1 = int.from_bytes(h1, "big") % p
            r2 = int.from_bytes(h2, "big") % p
            D1 = (1 + z * r1 * r1) % p
            D2 = (1 + z * r2 * r2) % p
            lhs = ((-A) * D2 - (-A) * D1) % p
            rhs = (A * z * (r1 - r2) * (r1 + r2)) % p
            if lhs == rhs:
                fiber_id_ok += 1
            else:
                all_fiber_identity_ok = False
                violations += 1
        prefix = f"p{p}"
        out[f"{prefix}_prime_ok"] = prime_ok
        out[f"{prefix}_A"] = A
        out[f"{prefix}_min_nonresidue_z"] = z
        out[f"{prefix}_E_order"] = NE
        out[f"{prefix}_domain_r_count"] = p
        out[f"{prefix}_image_size"] = image_size
        out[f"{prefix}_expected_rsquare_image_size"] = expected_image
        out[f"{prefix}_fiber_size_1_count"] = size_counts.get(1, 0)
        out[f"{prefix}_fiber_size_2_count"] = size_counts.get(2, 0)
        out[f"{prefix}_other_fiber_size_count"] = sum(
            v for k, v in size_counts.items() if k not in (1, 2)
        )
        out[f"{prefix}_singleton_is_r0_ok"] = singleton_r0_ok
        out[f"{prefix}_all_nonzero_fibers_size2_ok"] = nonzero_fibers_size2_ok
        out[f"{prefix}_pair_symmetry_r_vs_neg_r_ok"] = pair_sym_ok
        out[f"{prefix}_image_density_over_E"] = round(density, 6)
        out[f"{prefix}_image_ratio_to_E_half"] = round(ratio_half, 6)
        out[f"{prefix}_image_approx_E_half_ok"] = density_ok
        out[f"{prefix}_discriminant_identity_ok"] = disc_identity_ok
        out[f"{prefix}_discriminant_729_4_minus_A2_nonzero_ok"] = disc_nonzero_ok
        out[f"{prefix}_fiber_shift_samples_ok"] = fiber_id_ok

    out["all_primes_ok"] = all_prime_ok
    out["all_image_points_on_E_ok"] = all_image_valid
    out["all_pair_symmetries_ok"] = all_pair_symmetry_ok
    out["all_fiber_cardinalities_ok"] = all_fiber_ok
    out["all_discriminant_identities_ok"] = all_disc_ok
    out["all_image_density_approx_half_ok"] = all_density_ok
    out["all_fiber_shift_samples_ok"] = all_fiber_identity_ok
    out["ok"] = (
        violations == 0
        and all_prime_ok
        and all_image_valid
        and all_pair_symmetry_ok
        and all_fiber_ok
        and all_disc_ok
        and all_density_ok
        and all_fiber_identity_ok
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8443 Montgomery discriminant + Elligator 2 exact 2-to-1 fibers verifier.")
    print(f"image density approx half ok={all_density_ok}, fibers ok={all_fiber_ok}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
