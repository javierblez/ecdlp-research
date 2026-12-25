#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9000 (ECDLP.R387.H3):
Descending j=0 3-isogeny to (a',b')=(-480 c^2, 4048 c^3) with
j(E') = -12288000 and Tate order invariance across 10 primes.

For the first 10 primes p = 1 (mod 3) with p >= 1009 and c=1..10:
  E_c : y^2 = x^3 + 16 c^3, kernel at r = -4 c (psi_3(r)=0, s^2=-48 c^3),
  E'_c : y^2 = x^3 - 480 c^2 x + 4048 c^3 (Velu codomain).
Verifies:
  - psi_3(-4c)=0, a'=-480c^2, b'=4048c^3 mod p;
  - j(E') = 1728*4a'^3/(4a'^3+27b'^2) == -12288000 mod p and
    4a'^3+27b'^2 == 62208 c^6 mod p (nonzero discriminant);
  - exact #E_c(F_p) == #E'_c(F_p) by direct Legendre counting;
  - Velu map sends all non-kernel points of E_c onto E'_c.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import sys
import time

SEED_NOTE = "deterministic"
P_MIN = 1009
N_PRIMES = 10


def is_prime_trial(n):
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


def legendre_table(p):
    exp = (p - 1) // 2
    leg = [0] * p
    for x in range(1, p):
        leg[x] = 1 if pow(x, exp, p) == 1 else -1
    return leg


def ec_add(P, Q, A, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def sqrt_table(p):
    sq = [None] * p
    for y in range(p):
        v = y * y % p
        if sq[v] is None:
            sq[v] = y
    return sq


def enumerate_points(A, B, p, sq):
    pts = [None]
    for x in range(p):
        rhs = (pow(x, 3, p) + A * x + B) % p
        y = sq[rhs]
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (p - y) % p))
    return pts


def velu3_map(Pt, A, B, r, p):
    if Pt is None:
        return None
    x, y = Pt
    d = (x - r) % p
    if d == 0:
        return None
    g = (3 * r * r + A) % p
    v = (2 * g) % p
    s2 = (pow(r, 3, p) + A * r + B) % p
    u = (4 * s2) % p
    d2 = d * d % p
    d3 = d2 * d % p
    Xn = (x * d2 + v * d + u) % p
    Yn = (y * (d3 - v * d - 2 * u)) % p
    Ap = (A - 10 * g) % p
    Bp = (B - 14 * (2 * s2 + r * g)) % p
    return ((Xn * pow(d2, -1, p) % p, Yn * pow(d3, -1, p) % p), Ap, Bp)


def main():
    t0 = time.perf_counter()
    violations = 0
    primes = []
    p = P_MIN
    while len(primes) < N_PRIMES:
        if p % 3 == 1 and is_prime_trial(p):
            primes.append(p)
        p += 2
    if len(primes) != N_PRIMES:
        violations += 1

    out = {
        "task": "T-9000",
        "p_min": P_MIN,
        "primes_total": len(primes),
        "curves_total": N_PRIMES,
        "all_psi3_root_ok": True,
        "all_ab_specialization_ok": True,
        "all_j_minus_12288000_ok": True,
        "all_discriminant_62208_ok": True,
        "all_order_equal_ok": True,
        "all_image_on_codomain_ok": True,
        "all_kernel_exact_ok": True,
        "no_ecdlp_security_claim": True,
    }
    print("| # | p | c | #E | #E' | j(E') mod p | j match | "
          "order equal | image ok |", file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---:|---|---|---|", file=sys.stderr)

    for idx, prime in enumerate(primes):
        c = idx + 1
        A = 0
        B = (16 * pow(c, 3, prime)) % prime
        r = (-4 * c) % prime
        # psi_3(r) at a=0,b=B
        psi_r = (3 * pow(r, 4, prime) + 12 * B * r) % prime
        s2 = (pow(r, 3, prime) + B) % prime  # -48 c^3
        g = (3 * r * r) % prime
        ap = (A - 10 * g) % prime
        bp = (B - 14 * (2 * s2 + r * g)) % prime
        ap_expected = (-480 * c * c) % prime
        bp_expected = (4048 * pow(c, 3, prime)) % prime
        psi_ok = (psi_r == 0)
        spec_ok = (ap == ap_expected and bp == bp_expected)
        disc = (4 * pow(ap, 3, prime) + 27 * bp * bp) % prime
        disc_expected = (62208 * pow(c, 6, prime)) % prime
        disc_ok = (disc == disc_expected and disc != 0)
        j_val = (1728 * 4 * pow(ap, 3, prime) * pow(disc, -1, prime)) % prime
        j_expected = (-12288000) % prime
        j_ok = (j_val == j_expected)

        leg = legendre_table(prime)
        n_src = prime + 1 + sum(
            leg[(pow(x, 3, prime) + B) % prime] for x in range(prime))
        n_dst = prime + 1 + sum(
            leg[(pow(x, 3, prime) + ap * x + bp) % prime]
            for x in range(prime))
        order_ok = (n_src == n_dst)

        sq = sqrt_table(prime)
        pts = enumerate_points(A, B, prime, sq)
        image_ok = True
        kernel_ok = True
        mapped_none = {None}
        for Pt in pts:
            res = velu3_map(Pt, A, B, r, prime)
            if res is None:
                mapped_none.add(Pt)
                continue
            Q, ap2, bp2 = res
            if ap2 != ap or bp2 != bp:
                image_ok = False
            xq, yq = Q
            if (yq * yq - (pow(xq, 3, prime) + ap * xq + bp)) % prime != 0:
                image_ok = False
        # kernel of x-r (generically two points if s2 square; check size)
        expected_ker = {None}
        if pow(s2, (prime - 1) // 2, prime) == 1:
            yk = sq[s2]
            expected_ker.add((r, yk))
            expected_ker.add((r, (prime - yk) % prime))
        if mapped_none != expected_ker:
            kernel_ok = False

        if not psi_ok:
            out["all_psi3_root_ok"] = False
            violations += 1
        if not spec_ok:
            out["all_ab_specialization_ok"] = False
            violations += 1
        if not j_ok:
            out["all_j_minus_12288000_ok"] = False
            violations += 1
        if not disc_ok:
            out["all_discriminant_62208_ok"] = False
            violations += 1
        if not order_ok:
            out["all_order_equal_ok"] = False
            violations += 1
        if not image_ok:
            out["all_image_on_codomain_ok"] = False
            violations += 1
        if not kernel_ok:
            out["all_kernel_exact_ok"] = False
            violations += 1

        local_ok = (psi_ok and spec_ok and j_ok and disc_ok and order_ok
                    and image_ok and kernel_ok)
        out.update({
            f"p{idx}": prime,
            f"c{idx}": c,
            f"orderE{idx}": n_src,
            f"orderEp{idx}": n_dst,
            f"jEp{idx}": j_val,
            f"psi_ok{idx}": psi_ok,
            f"spec_ok{idx}": spec_ok,
            f"j_ok{idx}": j_ok,
            f"disc_ok{idx}": disc_ok,
            f"order_ok{idx}": order_ok,
            f"image_ok{idx}": image_ok,
            f"kernel_ok{idx}": kernel_ok,
            f"ok{idx}": local_ok,
        })
        print(f"| {idx} | {prime} | {c} | {n_src} | {n_dst} | {j_val} | "
              f"{j_ok} | {order_ok} | {image_ok} |", file=sys.stderr)

    all_ok = (
        violations == 0 and len(primes) == N_PRIMES
        and out["all_psi3_root_ok"]
        and out["all_ab_specialization_ok"]
        and out["all_j_minus_12288000_ok"]
        and out["all_discriminant_62208_ok"]
        and out["all_order_equal_ok"]
        and out["all_image_on_codomain_ok"]
        and out["all_kernel_exact_ok"]
        and all(out[f"ok{i}"] for i in range(N_PRIMES))
    )
    out.update({
        "all_10_primes_ok": all_ok,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "computation_ok": violations == 0,
        "violations": violations,
        "ok": all_ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9000 in {elapsed:.3f}s; primes={len(primes)}, "
        f"all_ok={all_ok}, violations={violations}", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
