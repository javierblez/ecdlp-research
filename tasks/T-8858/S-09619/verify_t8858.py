#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8858:
Tate's isogeny theorem and j = 54000 across 75 Velu 2-isogenies from
E : y^2 = x^3 + 8 (c = 2) over the first 25 primes p = 1 (mod 3),
p >= 1009.

For each prime p:
  - find beta in F_p^* with beta^2 + beta + 1 = 0 (beta^3 = 1, beta != 1);
  - the three rational 2-torsion points of E are T_i = (-2*beta^i, 0),
    i = 0,1,2;
  - for each kernel T_i construct the explicit Velu 2-isogeny
      phi_i(x,y) = (x + c/(x-alpha), y*(1 - c/(x-alpha)^2)),
      c = 3*alpha^2, alpha = -2*beta^i,
    with codomain E'_i : y^2 = x^3 + a'_i x + b'_i,
      a'_i = -5*c, b'_i = 8 - 7*alpha*c;
  - verify j(E'_i) = 54000 mod p and exact order equality
    #E'_i(F_p) = #E(F_p) by full Legendre point counting;
  - construct the dual isogeny: image alpha' = phi_i(U) of another
    2-torsion point U, Velu 2-isogeny from E'_i with kernel (alpha',0)
    to E''_i, and the scaling isomorphism E''_i -> E (x,y) ->
    (x/s^2, y/s^3) with s^6 = b''_i / 8 mod p, giving
    hat{phi}_i : E'_i -> E;
  - run 20 seeded random trials per isogeny (P,Q on E):
    verify phi_i(P+Q) = phi_i(P) + phi_i(Q) in E'_i and
    hat{phi}_i(phi_i(P)) = [2]P in E.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

P_START = 1009
NUM_PRIMES = 25
TRIALS = 20
SEED = 8858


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


def on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x % p * x + a * x + b)) % p == 0


def ec_add(P, Q, p, a, b):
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


def rand_point(p, a, b, rng):
    while True:
        x = rng.randrange(p)
        rhs = (x * x % p * x + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            return (x, y)


def velu2(P, p, a, alpha):
    """Velu 2-isogeny with kernel {O,(alpha,0)} on y^2=x^3+a x+b."""
    if P is None:
        return None
    x, y = P
    if x == alpha:
        return None
    c = (a + 3 * alpha * alpha) % p
    inv = pow((x - alpha) % p, -1, p)
    q = c * inv % p
    xp = (x + q) % p
    yp = y * (1 - c * inv % p * inv % p) % p
    return (xp, yp)


def codomain2(p, a, b, alpha):
    c = (a + 3 * alpha * alpha) % p
    ap = (a - 5 * c) % p
    bp = (b - 7 * alpha * c) % p
    return ap, bp, c


def find_beta(p):
    for x in range(1, p):
        if (x * x + x + 1) % p == 0:
            return x
    return None


def j_invariant(p, a, b):
    den = (4 * a * a * a + 27 * b * b) % p
    if den == 0:
        return None
    return (1728 * 4 * a * a * a % p) * pow(den, -1, p) % p


def main():
    t0 = time.perf_counter()
    violations = 0

    primes = []
    n = P_START
    while len(primes) < NUM_PRIMES:
        if n % 3 == 1 and is_prime(n):
            primes.append(n)
        n += 1
    if len(primes) != NUM_PRIMES or primes[0] != 1009:
        violations += 1

    out = {
        "task": "T-8858",
        "seed": SEED,
        "p_start": P_START,
        "primes_total": len(primes),
        "first_prime": primes[0],
        "last_prime": primes[-1],
        "isogenies_total": 0,
        "j_54000_ok": 0,
        "order_equality_ok": 0,
        "dual_isomorphic_codomain_ok": 0,
        "hom_trials_total": 0,
        "hom_ok": 0,
        "dual_trials_total": 0,
        "dual_ok": 0,
        "image_on_codomain_ok": 0,
        "dual_output_on_original_ok": 0,
        "no_ecdlp_security_claim": True,
    }

    print("| p | beta | #E | j(E'_0) | j(E'_1) | j(E'_2) | orders ok |",
          file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---:|---|", file=sys.stderr)

    for tid, p in enumerate(primes):
        beta = find_beta(p)
        beta_ok = beta is not None and pow(beta, 3, p) == 1 and beta != 1
        a = 0
        b = 8 % p
        N0 = point_count(p, a, b)
        roots = [(-2 * pow(beta, i, p)) % p for i in range(3)]
        roots_ok = all((r * r % p * r + a * r + b) % p == 0 for r in roots)
        if not (beta_ok and roots_ok):
            violations += 1

        jvals = []
        orders_ok_p = True
        hom_ok_p = 0
        dual_ok_p = 0
        for i, alpha in enumerate(roots):
            ap, bp, c = codomain2(p, a, b, alpha)
            jp = j_invariant(p, ap, bp)
            j_ok = (jp is not None and jp == 54000 % p)
            if j_ok:
                out["j_54000_ok"] += 1
            else:
                violations += 1
            jvals.append(jp)

            Np = point_count(p, ap, bp)
            if Np == N0:
                out["order_equality_ok"] += 1
            else:
                orders_ok_p = False
                violations += 1

            # Construct dual isogeny E'_i -> E.
            U = roots[(i + 1) % 3]
            alpha_p = ((U + c * pow((U - alpha) % p, -1, p)) % p)
            cp = (ap + 3 * alpha_p * alpha_p) % p
            if (alpha_p * alpha_p % p * alpha_p + ap * alpha_p + bp) % p != 0:
                violations += 1
            app, bpp = (ap - 5 * cp) % p, (bp - 7 * alpha_p * cp) % p
            ratio = bpp * pow(b, -1, p) % p
            s = None
            for cand in range(1, p):
                if pow(cand, 6, p) == ratio:
                    s = cand
                    break
            if app == 0 and s is not None and pow(s, 6, p) == ratio:
                out["dual_isomorphic_codomain_ok"] += 1
            else:
                s = None
                violations += 1
            if s is not None:
                invs2 = pow(s * s % p, -1, p)
                invs3 = pow(s * s * s % p, -1, p)

            rng = random.Random(SEED * 10000 + p * 10 + i)
            for _ in range(TRIALS):
                P = rand_point(p, a, b, rng)
                Q = rand_point(p, a, b, rng)

                # Homomorphism check phi_i(P+Q) = phi_i(P) + phi_i(Q).
                phiP = velu2(P, p, a, alpha)
                phiQ = velu2(Q, p, a, alpha)
                lhs = velu2(ec_add(P, Q, p, a, b), p, a, alpha)
                rhs = ec_add(phiP, phiQ, p, ap, bp)
                out["hom_trials_total"] += 1
                if lhs == rhs and on_curve(phiP, p, ap, bp) and on_curve(phiQ, p, ap, bp):
                    out["hom_ok"] += 1
                    hom_ok_p += 1
                else:
                    violations += 1
                out["image_on_codomain_ok"] += int(
                    on_curve(phiP, p, ap, bp) and on_curve(phiQ, p, ap, bp)
                )

                # Dual composition check hat{phi}_i(phi_i(P)) = [2]P.
                out["dual_trials_total"] += 1
                if phiP is None:
                    D = None
                else:
                    x, y = phiP
                    if x == alpha_p:
                        D = None
                    else:
                        inv = pow((x - alpha_p) % p, -1, p)
                        q = cp * inv % p
                        xd = (x + q) % p
                        yd = y * (1 - cp * inv % p * inv % p) % p
                        D = (xd * invs2 % p, yd * invs3 % p)
                twoP = ec_add(P, P, p, a, b)
                if D == twoP:
                    out["dual_ok"] += 1
                    dual_ok_p += 1
                else:
                    violations += 1
                if on_curve(D, p, a, b):
                    out["dual_output_on_original_ok"] += 1
                else:
                    violations += 1

        out["isogenies_total"] += 3
        if not orders_ok_p:
            violations += 1
        print(
            f"| {p} | {beta} | {N0} | {jvals[0]} | {jvals[1]} | {jvals[2]} | "
            f"{orders_ok_p} |",
            file=sys.stderr,
        )
        out.update({
            f"t{tid}_p": p,
            f"t{tid}_beta": beta,
            f"t{tid}_N": N0,
            f"t{tid}_j0": jvals[0],
            f"t{tid}_j1": jvals[1],
            f"t{tid}_j2": jvals[2],
            f"t{tid}_orders_ok": orders_ok_p,
            f"t{tid}_hom_ok": hom_ok_p,
            f"t{tid}_dual_ok": dual_ok_p,
        })

    total_isog = out["isogenies_total"]
    expected_checks = total_isog * TRIALS
    supported = (
        violations == 0
        and total_isog == 75
        and out["j_54000_ok"] == 75
        and out["order_equality_ok"] == 75
        and out["dual_isomorphic_codomain_ok"] == 75
        and out["hom_ok"] == expected_checks
        and out["dual_ok"] == expected_checks
        and out["image_on_codomain_ok"] == expected_checks
        and out["dual_output_on_original_ok"] == expected_checks
    )
    out.update({
        "expected_checks_per_property": expected_checks,
        "all_checks_ok": supported,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "violations": violations,
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8858 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
