#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8917:
Full 3-torsion splitting and 3-isogeny volcano (j = 0 -> {0, -12288000})
on E_16 : y^2 = x^3 + 16 over the first 25 primes p = 1 (mod 3), p >= 1009.

For each prime p:
  - finds beta with beta^2 + beta + 1 = 0 and sqrt(-3) = 2*beta + 1 mod p;
  - verifies all 8 nontrivial 3-torsion points on E_16 are F_p-rational
    and have exact order 3: (0, +-4) and (-4*beta^i, +-4*sqrt(-3)),
    i = 0,1,2;
  - forms the 4 cyclic order-3 subgroups and applies Velu's 3-isogeny
    formula to each: kernel <(0,4)> gives E_{-432} with j = 0 (horizontal),
    while the other 3 kernels give codomains with j = -12288000 mod p;
  - computes exact group orders #E_16(F_p) and #E'(F_p) by Legendre point
    counting for all 4 codomains, verifying Tate order preservation;
  - verifies Velu homomorphism preservation on 10 seeded random point
    pairs per isogeny (1000/1000 pair checks over all 100 isogenies).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
experiment only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

B0 = 16
NUM_PRIMES = 25
START = 1009
SEED = 8917
HOM_PAIRS_PER_ISOG = 10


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


def sqrt_mod(n, p):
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
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul_small(k, P, p, a):
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, p, a)
        cur = ec_add(cur, cur, p, a)
        k >>= 1
    return res


def point_count(p, a, b):
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def find_beta(p):
    for x in range(2, p):
        if (x * x + x + 1) % p == 0:
            return x
    return None


def j_invariant(p, a, b):
    den = (4 * a * a * a + 27 * b * b) % p
    if den == 0:
        return None
    return (1728 * 4 * a * a * a % p) * pow(den, -1, p) % p


def velu3_codomain(p, b, Q):
    xk, yk = Q
    a = 0
    t_sum = 0
    w_sum = 0
    for yy in (yk, (-yk) % p):
        tq = (3 * xk * xk + a) % p
        uq = 2 * yy * yy % p
        wq = (uq + xk * tq) % p
        t_sum = (t_sum + tq) % p
        w_sum = (w_sum + wq) % p
    ap = (a - 5 * t_sum) % p
    bp = (b - 7 * w_sum) % p
    return ap, bp


def velu3_map(P, Q, p):
    if P is None or P[0] == Q[0]:
        return None
    x, y = P
    xk, yk = Q
    X, Y = x, y
    for yy in (yk, (-yk) % p):
        R = (xk, yy)
        PR = ec_add(P, R, p, 0)
        if PR is None:
            return None
        X = (X + PR[0] - xk) % p
        Y = (Y + PR[1] - yy) % p
    return (X, Y)


def sample_point(p, a, b, rng):
    while True:
        x = rng.randrange(p)
        rhs = (x * x % p * x + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            if y != 0 and rng.randrange(2) == 0:
                y = p - y
            return (x, y)


def main():
    t0 = time.perf_counter()
    violations = 0
    primes = []
    n = START
    while len(primes) < NUM_PRIMES:
        if n % 3 == 1 and is_prime(n):
            primes.append(n)
        n += 2
    if len(primes) != NUM_PRIMES or primes[0] != START:
        violations += 1

    out = {
        "task": "T-8917",
        "seed": SEED,
        "b": B0,
        "primes_total": len(primes),
        "first_prime": primes[0],
        "last_prime": primes[-1],
        "torsion_points_total": 0,
        "torsion_exact_order3_ok": 0,
        "isogenies_total": 0,
        "horizontal_j0_ok": 0,
        "descending_j_minus12288000_ok": 0,
        "group_order_preserved_ok": 0,
        "hom_checks_total": 0,
        "hom_checks_ok": 0,
        "hom_outputs_on_codomain_ok": 0,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| p | beta | sqrt(-3) | #E16 | horiz j=0 | desc j=-12288000 | "
        "order 4/4 | hom |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---|---|---|---|", file=sys.stderr)

    for idx, p in enumerate(primes):
        beta = find_beta(p)
        beta_ok = (beta is not None and (beta * beta + beta + 1) % p == 0
                   and beta != 1 and pow(beta, 3, p) == 1)
        sqrtm3 = (2 * beta + 1) % p if beta is not None else None
        sqrtm3_ok = (sqrtm3 is not None and
                     (sqrtm3 * sqrtm3 + 3) % p == 0)
        if not (beta_ok and sqrtm3_ok):
            violations += 1

        # 8 nontrivial 3-torsion points.
        Q0 = (0, 4)
        kernels = [Q0]
        torsion = [Q0, ec_neg(Q0, p)]
        for i in range(3):
            xk = (-4 * pow(beta, i, p)) % p
            yk = (4 * sqrtm3) % p
            Qi = (xk, yk)
            kernels.append(Qi)
            torsion.append(Qi)
            torsion.append(ec_neg(Qi, p))
        torsion_set = set(torsion)
        torsion_ok = (len(torsion) == 8 and len(torsion_set) == 8)
        for P in torsion:
            x, y = P
            on = ((y * y - (x * x % p * x + B0)) % p == 0)
            P3 = ec_mul_small(3, P, p, 0)
            if not (on and P3 is None):
                torsion_ok = False
            out["torsion_points_total"] += 1
            if on and P3 is None and P != (0, 0):
                out["torsion_exact_order3_ok"] += 1
            else:
                violations += 1
        # Four distinct cyclic subgroups: generators not negatives of each other.
        kernel_xs = {Q[0] for Q in kernels}
        if len(kernel_xs) != 4 or kernel_xs & set() != set():
            torsion_ok = False
        # Ensure each kernel generator is distinct modulo sign from others.
        seen_subgroups = set()
        for Q in kernels:
            Qneg = ec_neg(Q, p)
            key = frozenset((Q, Qneg))
            if len(key) != 2:
                torsion_ok = False
            seen_subgroups.add(key)
        if len(seen_subgroups) != 4:
            torsion_ok = False
        if not torsion_ok:
            violations += 1

        order0 = point_count(p, 0, B0)
        horiz_ok = 0
        desc_ok = 0
        order_ok = 0
        hom_ok = 0
        hom_on_ok = 0
        rng = random.Random(SEED * 1000 + p)
        for k, Q in enumerate(kernels):
            out["isogenies_total"] += 1
            A2, B2 = velu3_codomain(p, B0, Q)
            j2 = j_invariant(p, A2, B2)
            if k == 0:
                if j2 == 0 % p and A2 == 0 and B2 == (-432) % p:
                    horiz_ok += 1
                    out["horizontal_j0_ok"] += 1
                else:
                    violations += 1
            else:
                if j2 == (-12288000) % p:
                    desc_ok += 1
                    out["descending_j_minus12288000_ok"] += 1
                else:
                    violations += 1
            order2 = point_count(p, A2, B2)
            if order2 == order0:
                order_ok += 1
                out["group_order_preserved_ok"] += 1
            else:
                violations += 1
            # Homomorphism preservation on random pairs.
            pairs_done = 0
            while pairs_done < HOM_PAIRS_PER_ISOG:
                P1 = sample_point(p, 0, B0, rng)
                P2 = sample_point(p, 0, B0, rng)
                if P1[0] == Q[0] or P2[0] == Q[0]:
                    continue
                S = ec_add(P1, P2, p, 0)
                if S is None or S[0] == Q[0]:
                    continue
                phiS = velu3_map(S, Q, p)
                phiP = velu3_map(P1, Q, p)
                phiR = velu3_map(P2, Q, p)
                if phiS is None or phiP is None or phiR is None:
                    continue
                rhs = ec_add(phiP, phiR, p, A2)
                lhs_on = ((phiS[1] * phiS[1] -
                           (phiS[0] ** 3 + A2 * phiS[0] + B2)) % p == 0)
                rhs_on = (rhs is not None and
                          (rhs[1] * rhs[1] -
                           (rhs[0] ** 3 + A2 * rhs[0] + B2)) % p == 0)
                pairs_done += 1
                out["hom_checks_total"] += 1
                if lhs_on:
                    hom_on_ok += 1
                    out["hom_outputs_on_codomain_ok"] += 1
                else:
                    violations += 1
                if lhs_on and rhs_on and phiS == rhs:
                    hom_ok += 1
                    out["hom_checks_ok"] += 1
                else:
                    violations += 1
        out.update({
            f"p{idx}": p,
            f"p{idx}_beta": beta,
            f"p{idx}_sqrt_minus3": sqrtm3,
            f"p{idx}_beta_and_sqrt_ok": beta_ok and sqrtm3_ok,
            f"p{idx}_torsion_8_ok": torsion_ok,
            f"p{idx}_group_order": order0,
            f"p{idx}_horizontal_j0_ok": horiz_ok == 1,
            f"p{idx}_descending_j_ok": desc_ok == 3,
            f"p{idx}_order_4of4_ok": order_ok == 4,
            f"p{idx}_hom_ok": hom_ok == 4 * HOM_PAIRS_PER_ISOG,
        })
        print(
            f"| {p} | {beta} | {sqrtm3} | {order0} | {horiz_ok}/1 | "
            f"{desc_ok}/3 | {order_ok}/4 | {hom_ok}/"
            f"{4 * HOM_PAIRS_PER_ISOG} |",
            file=sys.stderr,
        )

    expected_hom = NUM_PRIMES * 4 * HOM_PAIRS_PER_ISOG
    supported = (
        violations == 0
        and out["torsion_points_total"] == NUM_PRIMES * 8
        and out["torsion_exact_order3_ok"] == NUM_PRIMES * 8
        and out["isogenies_total"] == NUM_PRIMES * 4
        and out["horizontal_j0_ok"] == NUM_PRIMES
        and out["descending_j_minus12288000_ok"] == NUM_PRIMES * 3
        and out["group_order_preserved_ok"] == NUM_PRIMES * 4
        and out["hom_checks_total"] == expected_hom
        and out["hom_checks_ok"] == expected_hom
        and out["hom_outputs_on_codomain_ok"] == expected_hom
    )
    out.update({
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8917 verification in {elapsed:.3f}s; "
        f"torsion={out['torsion_exact_order3_ok']}/"
        f"{out['torsion_points_total']}, isogenies="
        f"{out['isogenies_total']}, horizontal={out['horizontal_j0_ok']}, "
        f"descending={out['descending_j_minus12288000_ok']}, "
        f"order={out['group_order_preserved_ok']}/{out['isogenies_total']}, "
        f"hom={out['hom_checks_ok']}/{out['hom_checks_total']}, "
        f"violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
