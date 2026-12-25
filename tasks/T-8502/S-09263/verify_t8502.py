#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8502 (ECDLP.R408J0.H3):
cleared tripling identity and iterated eta_3 obstruction on E_b.

For every p in {1009, 2029, 4099}, b in {1, 4, 7}, deterministic minimal
nontrivial beta with beta^2+beta+1=0, s=2*beta+1 mod p:
  D3 = 3*x*(x^3+4b)
  X3 = (x^3+4b)^3 - 108*b*x^6
  Y3 = y*(x^3-8b)*((x^3+4b)^3 + 216*b*x^6)
  eta3(x,y) = ((x^3+4b)/(s^2*x^2), y*(x^3-8b)/(s^3*x^3))
For 100% of non-3-torsion affine points P=(x,y) on E_b: y^2=x^3+b (i.e.
[3]P != O), verifies:
  - D3 != 0, cleared identity Y3^2 = X3^3 + b*D3^6 mod p;
  - (X3/D3^2, Y3/D3^3) == [3]P on E_b;
  - eta3(eta3(P)) == [-3]P on E_b.
Also verifies s^2=-3 mod p and skips/reports 3-torsion points.

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only;
no ECDLP complexity or cryptographic security claim.
"""
import json

PRIMES = (1009, 2029, 4099)
B_VALUES = (1, 4, 7)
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


def on_curve(P, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + b)) % p == 0


def main():
    violations = 0
    out = {
        "task_id": "T-8502",
        "theorem": "ECDLP.R408J0.H3",
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_s_ok = True
    all_cleared_ok = True
    all_tripling_ok = True
    all_iterated_ok = True
    total_affine = 0
    total_non3 = 0
    total_3tors_skipped = 0
    total_cleared_ok = 0
    total_tripling_ok = 0
    total_iterated_ok = 0

    for p in PRIMES:
        p_ok = is_prime(p) and p % 3 == 1
        beta = next(x for x in range(2, p) if (x * x + x + 1) % p == 0)
        s = (2 * beta + 1) % p
        s_ok = (beta * beta + beta + 1) % p == 0 and (s * s) % p == (-3) % p and s != 0
        if not (p_ok and s_ok):
            all_s_ok = False
            violations += 1
        s2 = s * s % p
        s3 = s2 * s % p
        for b in B_VALUES:
            pts = enumerate_affine_points(b, p)
            total_affine += len(pts)
            non3 = 0
            skipped = 0
            cleared = 0
            tripling = 0
            iterated = 0
            for P in pts:
                P3 = ec_mul(3, P, p)
                if P3 is None:
                    skipped += 1
                    total_3tors_skipped += 1
                    continue
                non3 += 1
                total_non3 += 1
                x, y = P
                x2 = x * x % p
                x3 = x2 * x % p
                u = (x3 + 4 * b) % p
                D3 = 3 * x % p * u % p
                X3 = (pow(u, 3, p) - 108 * b * pow(x, 6, p)) % p
                Y3 = y * (x3 - 8 * b) % p * ((pow(u, 3, p) + 216 * b * pow(x, 6, p)) % p) % p
                if D3 != 0 and (Y3 * Y3 - (pow(X3, 3, p) + b * pow(D3, 6, p))) % p == 0:
                    cleared += 1
                    total_cleared_ok += 1
                else:
                    all_cleared_ok = False
                    violations += 1
                if D3 != 0:
                    invD2 = pow(D3 * D3 % p, -1, p)
                    invD3 = pow(D3 * D3 % p * D3 % p, -1, p)
                    Xt = X3 * invD2 % p
                    Yt = Y3 * invD3 % p
                    if (Xt, Yt) == P3 and on_curve((Xt, Yt), b, p):
                        tripling += 1
                        total_tripling_ok += 1
                    else:
                        all_tripling_ok = False
                        violations += 1
                    # eta3 twice
                    if x != 0 and u != 0:
                        X1 = u * pow(s2 * x2 % p, -1, p) % p
                        Y1 = y * (x3 - 8 * b) % p * pow(s3 * x3 % p, -1, p) % p
                        if X1 != 0 and (pow(X1, 3, p) + 4 * b) % p != 0:
                            u1 = (pow(X1, 3, p) + 4 * b) % p
                            X2 = u1 * pow(s2 * X1 * X1 % p, -1, p) % p
                            Y2 = Y1 * (pow(X1, 3, p) - 8 * b) % p * pow(s3 * pow(X1, 3, p) % p, -1, p) % p
                            neg3P = ec_neg(P3, p)
                            if (X2, Y2) == neg3P and on_curve((X2, Y2), b, p):
                                iterated += 1
                                total_iterated_ok += 1
                            else:
                                all_iterated_ok = False
                                violations += 1
                        else:
                            all_iterated_ok = False
                            violations += 1
                    else:
                        all_iterated_ok = False
                        violations += 1
            prefix = f"p{p}_b{b}"
            out[f"{prefix}_p_prime_ok"] = p_ok
            out[f"{prefix}_beta"] = beta
            out[f"{prefix}_s"] = s
            out[f"{prefix}_s2_neg3_ok"] = s_ok
            out[f"{prefix}_affine_total"] = len(pts)
            out[f"{prefix}_non3_affine"] = non3
            out[f"{prefix}_3torsion_skipped"] = skipped
            out[f"{prefix}_cleared_identity_ok"] = cleared
            out[f"{prefix}_tripling_coordinates_ok"] = tripling
            out[f"{prefix}_eta3_twice_eq_neg3P_ok"] = iterated

    out["all_primes_and_s_checks_ok"] = all_s_ok
    out["all_cleared_identities_ok"] = all_cleared_ok
    out["all_tripling_coordinate_checks_ok"] = all_tripling_ok
    out["all_iterated_eta3_checks_ok"] = all_iterated_ok
    out["total_affine_points"] = total_affine
    out["total_non3_affine_points"] = total_non3
    out["total_3torsion_points_skipped"] = total_3tors_skipped
    out["total_cleared_identities_ok"] = total_cleared_ok
    out["total_tripling_coordinates_ok"] = total_tripling_ok
    out["total_iterated_eta3_ok"] = total_iterated_ok
    out["ok"] = (
        violations == 0
        and all_s_ok
        and all_cleared_ok
        and all_tripling_ok
        and all_iterated_ok
        and total_cleared_ok == total_non3
        and total_tripling_ok == total_non3
        and total_iterated_ok == total_non3
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8502 tripling factorization + iterated eta_3 verifier.")
    print(
        f"non3={total_non3}, cleared={total_cleared_ok}, tripling={total_tripling_ok}, "
        f"iterated={total_iterated_ok}, skipped3={total_3tors_skipped}, violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
