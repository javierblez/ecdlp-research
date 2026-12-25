#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8605 (ECDLP.R377.H3):
degree-1 birational map J_k -> E_k, x=(d+1)/(1-c), y=(d+1)(d+c)/(s(1-c)),
between the projective Jacobi intersection
J_k: S^2+C^2=Z^2, k*S^2+D^2=Z^2 (affine s=S/Z,c=C/Z,d=D/Z)
and Legendre curve E_k: y^2 = x(x-1)(x-k), for p in {1009, 2029}, k=5.

The affine chart has 1052 (p=1009) / 2076 (p=2029) points, and the four
F_p-rational points at infinity Z=0 (S=1, C^2=-1, D^2=-k) complete the
projective group; total |J_k(F_p)| = |E_k(F_p)| = 1056 / 2080.

Verifies:
  - |J_k(F_p)| = |E_k(F_p)| including projective infinity points;
  - extended phi (projective formula plus affine s=0 boundary limits) is a
    bijection J_k(F_p) -> E_k(F_p);
  - Jacobi intersection unified addition law gives points on J_k and
    satisfies phi(P+Q) = phi(P) + phi(Q) on >=200 deterministic
    non-exceptional affine pairs per prime (600 total);
  - phi(-P) = -phi(P) on all generic affine points.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental finite check
only; no ECDLP complexity or security claim.
"""
import json
import random
import time

PRIMES = (1009, 2029)
K = 5


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def sqrt_table(p):
    tab = {}
    for y in range(p):
        tab.setdefault((y * y) % p, y)
    return tab


def roots_from_table(val, p, sq):
    val %= p
    if val not in sq:
        return []
    y0 = sq[val]
    return [y0] if y0 == 0 else [y0, p - y0]


def enumerate_jacobi_affine(p, k, sq):
    pts = []
    for s in range(p):
        for c in roots_from_table(1 - s * s, p, sq):
            for d in roots_from_table(1 - k * s * s, p, sq):
                pts.append((s, c, d))
    return pts


def enumerate_jacobi_projective(p, k, sq):
    # Affine chart Z=1 plus points at infinity Z=0 (normalize S=1).
    aff = [(s, c, d, 1) for (s, c, d) in enumerate_jacobi_affine(p, k, sq)]
    inf = []
    for c in roots_from_table(-1, p, sq):
        for d in roots_from_table(-k, p, sq):
            inf.append((1, c, d, 0))
    return aff + inf, len(aff), len(inf)


def enumerate_legendre(p, k, sq):
    pts = [None]
    for x in range(p):
        rhs = (x * (x - 1) * (x - k)) % p
        for y in roots_from_table(rhs, p, sq):
            pts.append((x, y))
    return pts


def phi_jacobi_affine(P, p, k):
    if P is None:
        return None
    s, c, d = P
    if s == 0:
        # Affine s=0 boundary points: (0,1,1)->O, (0,-1,1)->(1,0),
        # (0,1,-1)->(k,0), (0,-1,-1)->(0,0).
        if c == 1 and d == 1:
            return None
        if c == p - 1 and d == 1:
            return (1, 0)
        if c == 1 and d == p - 1:
            return (k % p, 0)
        if c == p - 1 and d == p - 1:
            return (0, 0)
        raise RuntimeError("unexpected s=0 Jacobi point")
    denom = (1 - c) % p
    x = (d + 1) % p * pow(denom, -1, p) % p
    sden = (s * denom) % p
    y = (d + 1) * (d + c) % p * pow(sden, -1, p) % p
    return (x, y)


def phi_jacobi_projective(P, p, k):
    S, C, D, Z = P
    if Z == 0:
        denom = (Z - C) % p
        # For normalized infinity S=1, denom=-C != 0.
        x = (D + Z) % p * pow(denom, -1, p) % p
        y = (D + Z) * (D + C) % p * pow((S * denom) % p, -1, p) % p
        return (x, y)
    invz = pow(Z, -1, p)
    return phi_jacobi_affine((S * invz % p, C * invz % p, D * invz % p), p, k)


def jacobi_add_affine(P, Q, p, k):
    s1, c1, d1 = P
    s2, c2, d2 = Q
    S = (s1 * c2 * d2 + c1 * d1 * s2) % p
    C = (c1 * c2 - s1 * d1 * s2 * d2) % p
    D = (d1 * d2 - k * s1 * c1 * s2 * c2) % p
    Z = (1 - k * s1 * s1 * s2 * s2) % p
    if Z == 0:
        return None
    invz = pow(Z, -1, p)
    return (S * invz % p, C * invz % p, D * invz % p)


def jacobi_on_curve_affine(P, p, k):
    s, c, d = P
    return ((s * s + c * c) % p == 1) and ((k * s * s + d * d) % p == 1)


def ec_add(P, Q, p, k):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        num = (3 * x1 * x1 - 2 * (1 + k) * x1 + k) % p
        den = (2 * y1) % p
        lam = num * pow(den, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam + (1 + k) - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8605",
        "theorem": "ECDLP.R377.H3",
        "k": K,
        "no_security_claim": True,
    }
    total_pairs_tested = 0
    total_hom_ok = 0
    total_counts_equal = 0
    total_bijection_ok = 0
    total_negation_ok = 0

    for p in PRIMES:
        p_ok = is_prime(p) and p > 3
        if not p_ok:
            violations += 1
        sq = sqrt_table(p)
        J_proj, n_aff, n_inf = enumerate_jacobi_projective(p, K, sq)
        J_aff = enumerate_jacobi_affine(p, K, sq)
        E_pts = enumerate_legendre(p, K, sq)
        E_set = set(E_pts)

        # All affine Jacobi points satisfy the two quadrics; all E points on curve.
        for P in J_aff:
            if not jacobi_on_curve_affine(P, p, K):
                violations += 1
        for P in E_pts:
            if P is not None:
                x, y = P
                if (y * y - x * (x - 1) * (x - K)) % p != 0:
                    violations += 1

        counts_equal = (len(J_proj) == len(E_pts))
        if counts_equal:
            total_counts_equal += 1
        else:
            violations += 1

        # Map bijection: extended phi image set equals all E points.
        images = []
        for P in J_proj:
            Q = phi_jacobi_projective(P, p, K)
            images.append(Q)
            if Q is None:
                if not counts_equal:
                    violations += 1
            else:
                x, y = Q
                if x < 0 or x >= p or y < 0 or y >= p:
                    violations += 1
                if (y * y - x * (x - 1) * (x - K)) % p != 0:
                    violations += 1
        bijection_ok = (len(images) == len(J_proj) and set(images) == E_set)
        if bijection_ok:
            total_bijection_ok += 1
        else:
            violations += 1

        # Deterministic non-exceptional affine pair tests for homomorphism.
        rng = random.Random(860500 + p)
        pairs_tested = 0
        hom_ok = 0
        target = 300
        attempts = 0
        while pairs_tested < target and attempts < 50000:
            attempts += 1
            P = J_aff[rng.randrange(len(J_aff))]
            Q = J_aff[rng.randrange(len(J_aff))]
            R = jacobi_add_affine(P, Q, p, K)
            if R is None:
                continue
            if not jacobi_on_curve_affine(R, p, K):
                violations += 1
                continue
            lhs = phi_jacobi_affine(R, p, K)
            rhs = ec_add(phi_jacobi_affine(P, p, K), phi_jacobi_affine(Q, p, K), p, K)
            pairs_tested += 1
            total_pairs_tested += 1
            if lhs == rhs:
                hom_ok += 1
                total_hom_ok += 1
            else:
                violations += 1

        # Negation compatibility on all generic affine points s != 0.
        neg_total = 0
        neg_ok = 0
        for P in J_aff:
            if P[0] == 0:
                continue
            neg_total += 1
            Pneg = ((-P[0]) % p, P[1], P[2])
            if phi_jacobi_affine(Pneg, p, K) == ec_neg(phi_jacobi_affine(P, p, K), p):
                neg_ok += 1
                total_negation_ok += 1
            else:
                violations += 1

        prefix = f"p{p}"
        out[f"{prefix}_prime_ok"] = p_ok
        out[f"{prefix}_J_affine_points"] = n_aff
        out[f"{prefix}_J_infinity_points"] = n_inf
        out[f"{prefix}_J_projective_points"] = len(J_proj)
        out[f"{prefix}_E_points"] = len(E_pts)
        out[f"{prefix}_counts_equal"] = counts_equal
        out[f"{prefix}_bijection_ok"] = bijection_ok
        out[f"{prefix}_pairs_tested"] = pairs_tested
        out[f"{prefix}_hom_ok"] = hom_ok
        out[f"{prefix}_negation_tested"] = neg_total
        out[f"{prefix}_negation_ok"] = neg_ok

        if not (
            p_ok
            and counts_equal
            and bijection_ok
            and pairs_tested == target
            and hom_ok == pairs_tested
            and neg_ok == neg_total
        ):
            violations += 1

    elapsed = time.perf_counter() - t0
    out["total_pairs_tested"] = total_pairs_tested
    out["total_hom_ok"] = total_hom_ok
    out["total_counts_equal"] = total_counts_equal
    out["total_bijection_ok"] = total_bijection_ok
    out["total_negation_ok"] = total_negation_ok
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_counts_equal == len(PRIMES)
        and total_bijection_ok == len(PRIMES)
        and total_pairs_tested >= 200
        and total_hom_ok == total_pairs_tested
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"Completed T-8605 verification in {elapsed:.3f}s")
    print(
        f"pairs={total_pairs_tested}, hom={total_hom_ok}, "
        f"counts_equal={total_counts_equal}/{len(PRIMES)}, "
        f"bijections={total_bijection_ok}/{len(PRIMES)}, violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
