#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8757 (ECDLP.R411J0.H3):
beta-conjugate 2-torsion invariance and the three rational 2-isogenies
out of E_{c^3} over p in {1009, 2029, 4099}.

For each prime p == 1 (mod 3), find beta with beta^2+beta+1=0 and
beta != 1.  The source E_{c^3}: y^2=x^3+c^3 (c=2) has three rational
2-torsion points (-beta^k*c, 0), k=0,1,2.  For c_k=beta^k*c, the Velu
2-isogeny codomain coefficients are A'_k = -15 c_k^2, B'_k = 22 c_k^3.
Checks:
  - beta quadratic/order, c_k^3 = c^3, B'_k = B', A'_k = beta^(2k) A'_0,
    D'_k = -432 c^6 invariant and nonzero;
  - all three codomains have j = 1728*4 A'_k^3 / D'_k = 54000 mod p;
  - exact point counts of source and all three codomains are identical;
  - explicit isomorphism E'_0 -> E'_k, (X,Y) -> (beta^k X, Y), maps the
    enumerated point set bijectively onto E'_k(F_p).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP complexity or cryptographic security claim.
"""
import json
import sys
import time

PRIMES = (1009, 2029, 4099)
C = 2
SEED = 8757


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


def find_beta(p):
    exp = (p - 1) // 3
    for g in range(2, 200):
        beta = pow(g, exp, p)
        if beta != 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    return None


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


def check_prime(p, cid, out):
    violations = 0
    c = C
    p_prime = is_prime_small(p)
    beta = find_beta(p)
    beta_ok = (beta is not None and (beta * beta + beta + 1) % p == 0
               and beta % p != 1 and pow(beta, 3, p) == 1)
    if not (p_prime and beta_ok):
        violations += 1

    bsrc = pow(c, 3, p)
    source = enumerate_points(p, 0, bsrc)
    source_count = len(source) + 1

    # Three rational 2-torsion points
    torsions = []
    torsion_ok = 0
    for k in range(3):
        ck = pow(beta, k, p) * c % p
        Tk = ((-ck) % p, 0)
        torsions.append(Tk)
        on = ((Tk[1] * Tk[1] - (pow(Tk[0], 3, p) + bsrc)) % p == 0)
        if on:
            torsion_ok += 1
        else:
            violations += 1
    distinct_torsions_ok = len(set(torsions)) == 3 and torsion_ok == 3

    As = []
    Bs = []
    Ds = []
    js = []
    counts = []
    codomain_sets = []
    j_ok = 0
    scale_ok = 0
    D_inv_ok = 0
    iso_ok = 0
    A0 = None
    B0 = None
    D0 = None
    c6 = pow(c, 6, p)
    for k in range(3):
        ck = pow(beta, k, p) * c % p
        A = (-15 * ck * ck) % p
        B = (22 * pow(ck, 3, p)) % p
        D = (4 * pow(A, 3, p) + 27 * B * B) % p
        j = 1728 * 4 * pow(A, 3, p) % p * pow(D, -1, p) % p if D != 0 else -1
        As.append(A)
        Bs.append(B)
        Ds.append(D)
        js.append(j)
        if j == 54000 % p and D != 0:
            j_ok += 1
        if k == 0:
            A0, B0, D0 = A, B, D
        else:
            if A == pow(beta, 2 * k, p) * A0 % p and B == B0:
                scale_ok += 1
        if D == (-432 * c6) % p and D != 0:
            D_inv_ok += 1
        cpts = enumerate_points(p, A, B)
        counts.append(len(cpts) + 1)
        codomain_sets.append(set(cpts))
        # Explicit isomorphism from E'_0 to E'_k: (X,Y)->(beta^k X,Y)
        if k == 0:
            if len(codomain_sets[0]) + 1 == counts[0]:
                iso_ok += 1
        else:
            mapped = set()
            map_bad = 0
            for (X, Y) in codomain_sets[0]:
                Xk = pow(beta, k, p) * X % p
                Yk = Y % p
                if (Yk * Yk - (pow(Xk, 3, p) + A * Xk + B)) % p == 0:
                    mapped.add((Xk, Yk))
                else:
                    map_bad += 1
            if map_bad == 0 and len(mapped) == len(codomain_sets[0]):
                iso_ok += 1
            else:
                violations += 1
    if j_ok != 3:
        violations += 1
    if scale_ok != 2:
        violations += 1
    if D_inv_ok != 3:
        violations += 1
    if iso_ok != 3:
        violations += 1
    if not (len(set(counts)) == 1 and counts[0] == source_count):
        violations += 1

    # Check c_k^3 invariance explicitly.
    c_k3_ok = all(pow(pow(beta, k, p) * c % p, 3, p) == bsrc
                  for k in range(3))

    out.update({
        f"c{cid}_p": p,
        f"c{cid}_p_prime_ok": p_prime,
        f"c{cid}_beta_hex": hex(beta) if beta is not None else "-1",
        f"c{cid}_beta_quadratic_ok": beta_ok,
        f"c{cid}_ck3_invariant_ok": c_k3_ok,
        f"c{cid}_three_torsion_points_ok": distinct_torsions_ok,
        f"c{cid}_torsion_points_on_curve": torsion_ok,
        f"c{cid}_source_points_total": source_count,
        f"c{cid}_codomain_points_hex": hex(counts[0]),
        f"c{cid}_codomain_points_equal_source_ok": counts[0] == source_count,
        f"c{cid}_all_three_counts_equal_ok": len(set(counts)) == 1,
        f"c{cid}_all_three_j_54000_ok": j_ok == 3,
        f"c{cid}_j_hex": hex(js[0]),
        f"c{cid}_all_three_D_invariant_ok": D_inv_ok == 3,
        f"c{cid}_A0": hex(A0),
        f"c{cid}_B0": hex(B0),
        f"c{cid}_explicit_isomorphism_ok": iso_ok == 3,
        f"c{cid}_scale_relations_ok": scale_ok == 2,
    })
    return violations


def main():
    t0 = time.perf_counter()
    out = {
        "task": "T-8757",
        "theorem": "ECDLP.R411J0.H3",
        "c": C,
        "primes": len(PRIMES),
        "seed": SEED,
        "no_ecdlp_security_claim": True,
    }
    violations = 0
    for cid, p in enumerate(PRIMES):
        violations += check_prime(p, cid, out)
    out.update({
        "total_primes": len(PRIMES),
        "total_isogenies_checked": 3 * len(PRIMES),
        "violations": violations,
        "ok": (
            violations == 0
            and all(out[f"c{cid}_all_three_j_54000_ok"]
                    and out[f"c{cid}_all_three_counts_equal_ok"]
                    and out[f"c{cid}_codomain_points_equal_source_ok"]
                    and out[f"c{cid}_explicit_isomorphism_ok"]
                    for cid in range(len(PRIMES)))
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8757 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
