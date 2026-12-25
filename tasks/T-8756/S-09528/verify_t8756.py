#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8756 (ECDLP.R411J0.H2):
Cleared-denominator Velu 2-isogeny preservation and homomorphism test.

Source E_{c^3}: y^2 = x^3 + c^3 over p in {1009, 2029}, c = 2,
codomain E': Y^2 = X^3 + A' X + B' with A' = -15 c^2, B' = 22 c^3,
and isogeny for t = x + c != 0:
  X = (x^2 + c x + 3 c^2) / t,
  Y = y (x^2 + 2 c x - 2 c^2) / t^2,
with O and (-c, 0) mapped to O.

Checks per prime:
  - source and codomain nonsingularity, exact source point enumeration;
  - phi(P) stays on codomain for all source points and is a homomorphism
    phi(P+Q)=phi(P)+phi(Q) on 250 deterministic random pairs (including
    identity/edge cases);
  - exhaustive kernel check: phi(P)=O iff P in {O, (-c,0)};
  - exact identity checks for (x^2-cx+c^2)Y_N^2 = X_N^3 -15c^2 X_N t^2
    +22 c^3 t^3 and y^2 Y_N^2 = t(...) on all source points.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

PRIMES = (1009, 2029)
C = 2
TRIALS = 250
SEED = 8756


def is_prime_small(n):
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


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c0 = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c0, 1 << (m - i - 1), p)
        m = i
        c0 = b * b % p
        t = t * c0 % p
        r = r * b % p
    return r


def on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def aff_add(A, Bp, p, a, b):
    if A is None:
        return Bp
    if Bp is None:
        return A
    x1, y1 = A
    x2, y2 = Bp
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def enumerate_points(p, a, b):
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            pts.append((x, y))
            if y != 0:
                pts.append((x, p - y))
    return pts


def isogeny(P, p, c):
    if P is None:
        return None
    x, y = P
    t = (x + c) % p
    if t == 0:
        return None
    XN = (x * x + c * x + 3 * c * c) % p
    YN = (x * x + 2 * c * x - 2 * c * c) % p
    invt = pow(t, -1, p)
    X = XN * invt % p
    Y = y * YN % p * invt % p * invt % p
    return (X, Y)


def check_prime(p, cid, out):
    violations = 0
    c = C
    bsrc = pow(c, 3, p)
    A = (-15 * c * c) % p
    Bt = (22 * pow(c, 3, p)) % p
    disc = (4 * pow(A, 3, p) + 27 * Bt * Bt) % p
    p_prime = is_prime_small(p)
    nonsing = disc != 0
    if not (p_prime and nonsing):
        violations += 1

    pts = enumerate_points(p, 0, bsrc)
    # Source affine points plus O; check clearance identity on all affine pts.
    id_clear_ok = 0
    for x, y in pts:
        t = (x + c) % p
        XN = (x * x + c * x + 3 * c * c) % p
        YN = (x * x + 2 * c * x - 2 * c * c) % p
        lhs1 = (x * x - c * x + c * c) * YN * YN % p
        rhs1 = (pow(XN, 3, p) - 15 * c * c * XN * t * t
                + 22 * pow(c, 3, p) * pow(t, 3, p)) % p
        lhs2 = y * y * YN * YN % p
        rhs2 = t * rhs1 % p
        if lhs1 == rhs1 and lhs2 == rhs2:
            id_clear_ok += 1
        else:
            violations += 1

    # Exhaustive phi/image and kernel check.
    image_on_codomain_ok = 0
    kernel = []
    all_pts = [None] + pts
    for P in all_pts:
        Q = isogeny(P, p, c)
        if Q is None:
            kernel.append(P)
        else:
            if on_curve(Q, p, A, Bt):
                image_on_codomain_ok += 1
            else:
                violations += 1
    expected_kernel = {None, ((-c) % p, 0)}
    kernel_exact_ok = (len(kernel) == 2 and set(kernel) == expected_kernel)

    # Homomorphism on 250 deterministic pairs.
    rng = random.Random(SEED * 100 + cid)
    pool = pts
    hom_ok = 0
    edge_hom_ok = 0
    edge_pairs = [
        (None, None),
        (None, pts[0]),
        (pts[0], None),
        (pts[0], pts[0]),
        (pts[0], (pts[0][0], (-pts[0][1]) % p)),
        (((-c) % p, 0), pts[0]),
        (pts[0], ((-c) % p, 0)),
    ]
    for P1, P2 in edge_pairs:
        S = aff_add(P1, P2, p, 0, bsrc)
        lhs = isogeny(S, p, c)
        rhs = aff_add(isogeny(P1, p, c), isogeny(P2, p, c), p, A, Bt)
        if lhs == rhs:
            edge_hom_ok += 1
        else:
            violations += 1
    for _ in range(TRIALS):
        P1 = pool[rng.randrange(len(pool))]
        P2 = pool[rng.randrange(len(pool))]
        S = aff_add(P1, P2, p, 0, bsrc)
        lhs = isogeny(S, p, c)
        rhs = aff_add(isogeny(P1, p, c), isogeny(P2, p, c), p, A, Bt)
        if lhs == rhs:
            hom_ok += 1
        else:
            violations += 1

    # Codomain point count
    cpts = enumerate_points(p, A, Bt)
    source_points_total = len(pts) + 1
    codomain_points_total = len(cpts) + 1

    out.update({
        f"c{cid}_p": p,
        f"c{cid}_p_prime_ok": p_prime,
        f"c{cid}_c": c,
        f"c{cid}_A": A,
        f"c{cid}_B": Bt,
        f"c{cid}_discriminant_nonzero_ok": nonsing,
        f"c{cid}_source_affine_points": len(pts),
        f"c{cid}_source_points_total": source_points_total,
        f"c{cid}_codomain_points_total": codomain_points_total,
        f"c{cid}_cleared_identities_ok": id_clear_ok,
        f"c{cid}_image_on_codomain_ok": image_on_codomain_ok,
        f"c{cid}_kernel_size": len(kernel),
        f"c{cid}_kernel_exact_ok": kernel_exact_ok,
        f"c{cid}_homomorphism_trials_ok": hom_ok,
        f"c{cid}_homomorphism_trials_total": TRIALS,
        f"c{cid}_edge_homomorphism_ok": edge_hom_ok,
        f"c{cid}_edge_homomorphism_total": len(edge_pairs),
    })
    if not (id_clear_ok == len(pts)
            and image_on_codomain_ok == len(all_pts) - 2
            and kernel_exact_ok
            and hom_ok == TRIALS and edge_hom_ok == len(edge_pairs)):
        violations += 1
    return violations, len(pts)


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8756",
        "theorem": "ECDLP.R411J0.H2",
        "trials_per_prime": TRIALS,
        "seed": SEED,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    total_affine = 0
    total_hom = 0
    for cid, p in enumerate(PRIMES):
        v, npts = check_prime(p, cid, out)
        violations += v
        total_affine += npts
        total_hom += out[f"c{cid}_homomorphism_trials_ok"]
    kernel_sizes_ok = all(out[f"c{cid}_kernel_exact_ok"]
                          for cid in range(len(PRIMES)))
    out.update({
        "total_affine_identity_checks_ok": total_affine,
        "total_homomorphism_trials_ok": total_hom,
        "total_homomorphism_trials": len(PRIMES) * TRIALS,
        "kernel_sizes_ok": kernel_sizes_ok,
        "violations": violations,
        "ok": violations == 0 and kernel_sizes_ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8756 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
