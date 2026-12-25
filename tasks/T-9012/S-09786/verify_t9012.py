#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9012:
Eichler-Deuring supersingular j-invariant count floor(p/12) + eps_p
across 20 primes p in [53, 317] (5 from each p mod 12 class).

For each prime p:
  - builds the Deuring-Hasse polynomial
        H_p(lambda) = sum_{k=0}^{(p-1)/2} C((p-1)/2, k)^2 lambda^k
    over F_p;
  - extracts F_p roots via gcd(H_p, lambda^p - lambda);
  - factors the remaining factor over F_p into irreducible quadratics by
    Cantor-Zassenhaus (equal-degree d=2 splitting);
  - solves each quadratic over F_{p^2} = F_p[u]/(u^2 - D) using a
    non-square D mod p, verifies every root satisfies H_p(lambda)=0 in
    F_{p^2}, maps roots via j(lambda)=256(lambda^2-lambda+1)^3 /
    (lambda^2(lambda-1)^2), deduplicates the j-set S_p;
  - verifies |S_p| = floor(p/12) + eps_p, j=0 in S_p iff p=2 mod3, and
    j=1728 in S_p iff p=3 mod4.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9012
PRIMES = (
    61, 73, 97, 109, 157,        # 1 mod 12
    53, 89, 101, 113, 137,       # 5 mod 12
    67, 79, 103, 127, 139,       # 7 mod 12
    59, 71, 83, 107, 131,        # 11 mod 12
)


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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        y = pow(n, (p + 1) // 4, p)
        return min(y, p - y)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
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
    return min(r, p - r)


def nonsquare(p):
    for d in range(2, p):
        if legendre(d, p) == -1:
            return d
    raise RuntimeError("no nonsquare")


def poly_trim(a, p):
    while a and a[-1] % p == 0:
        a.pop()
    return [x % p for x in a]


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(n):
        va = a[i] if i < len(a) else 0
        vb = b[i] if i < len(b) else 0
        res[i] = (va - vb) % p
    return poly_trim(res, p)


def poly_mul(a, b, p):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res, p)


def poly_divmod(a, b, p):
    a = poly_trim(list(a), p)
    b = poly_trim(list(b), p)
    if not b:
        raise ZeroDivisionError("poly division by zero")
    db = len(b) - 1
    inv_lb = pow(b[-1], -1, p)
    if len(a) - 1 < db:
        return [], a
    q = [0] * (len(a) - db)
    while len(a) - 1 >= db:
        diff = len(a) - 1 - db
        coeff = a[-1] * inv_lb % p
        q[diff] = coeff
        for i in range(db + 1):
            a[diff + i] = (a[diff + i] - coeff * b[i]) % p
        poly_trim(a, p)
    return poly_trim(q, p), poly_trim(a, p)


def poly_gcd(a, b, p):
    a = poly_trim(list(a), p)
    b = poly_trim(list(b), p)
    while b:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    if a:
        inv = pow(a[-1], -1, p)
        a = [(c * inv) % p for c in a]
    return a


def poly_powmod(base, exp, mod_poly, p):
    res = [1]
    cur = poly_divmod(base, mod_poly, p)[1]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_divmod(poly_mul(res, cur, p), mod_poly, p)[1]
        cur = poly_divmod(poly_mul(cur, cur, p), mod_poly, p)[1]
        e >>= 1
    return res


def poly_deriv(a, p):
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))], p)


def poly_eval_scalar(f, x, p):
    acc = 0
    for c in reversed(f):
        acc = (acc * x + c) % p
    return acc


def make_deuring_poly(p):
    n = (p - 1) // 2
    coeffs = []
    for k in range(n + 1):
        c = math.comb(n, k) % p
        coeffs.append((c * c) % p)
    return poly_trim(coeffs, p)


def cz_split_quadratics(h, p, rng):
    """Factor square-free product of irreducible quadratics over F_p."""
    h = poly_trim(list(h), p)
    deg = len(h) - 1
    if deg == 0:
        return []
    if deg == 2:
        # Ensure irreducible quadratic: discriminant nonsquare.
        c, b, a = h[0], h[1], h[2]
        disc = (b * b - 4 * a * c) % p
        if legendre(disc, p) != -1:
            raise RuntimeError(f"unexpected reducible degree-2 factor mod {p}: {h}")
        return [h]
    if deg % 2 != 0:
        raise RuntimeError(f"odd-degree quadratic product mod {p}: {h}")
    exp = (p * p - 1) // 2
    for _ in range(1000):
        # random polynomial of degree < deg
        rp = [rng.randrange(p) for _ in range(deg)]
        rp = poly_trim(rp, p)
        if not rp:
            continue
        b = poly_powmod(rp, exp, h, p)
        d = poly_gcd(h, poly_sub(b, [1], p), p)
        dd = len(d) - 1
        if 0 < dd < deg:
            q, rem = poly_divmod(h, d, p)
            if rem:
                raise RuntimeError("non-exact factor division")
            return cz_split_quadratics(d, p, rng) + cz_split_quadratics(q, p, rng)
    raise RuntimeError(f"CZ failed for quadratics mod {p}")


def f2_add(x, y, p):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)


def f2_sub(x, y, p):
    return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)


def f2_mul(x, y, p, d_nonres):
    return ((x[0] * y[0] + d_nonres * x[1] * y[1]) % p,
            (x[0] * y[1] + x[1] * y[0]) % p)


def f2_inv(x, p, d_nonres):
    den = (x[0] * x[0] - d_nonres * x[1] * x[1]) % p
    if den == 0:
        raise ZeroDivisionError("zero fp2 element inverse")
    inv = pow(den, -1, p)
    return (x[0] * inv % p, (-x[1] * inv) % p)


def f2_pow(x, e, p, d_nonres):
    res = (1, 0)
    cur = x
    while e > 0:
        if e & 1:
            res = f2_mul(res, cur, p, d_nonres)
        cur = f2_mul(cur, cur, p, d_nonres)
        e >>= 1
    return res


def poly_eval_fp2(f, lam, p, d_nonres):
    acc = (0, 0)
    for c in reversed(f):
        acc = f2_add(f2_mul(acc, lam, p, d_nonres), (c, 0), p)
    return acc


def quadratic_roots_fp2(q, p, d_nonres):
    c, b, a = q[0], q[1], q[2]
    disc = (b * b - 4 * a * c) % p
    # disc is nonsquare in F_p; sqrt(disc/D) is in F_p since both nonsquare.
    s = sqrt_mod(disc * pow(d_nonres, -1, p) % p, p)
    if s is None:
        raise RuntimeError("sqrt(disc/D) failed")
    inv2a = pow((2 * a) % p, -1, p)
    base = (-b * inv2a) % p
    coef = s * inv2a % p
    return [(base, coef), (base, (-coef) % p)]


def j_invariant_fp2(lam, p, d_nonres):
    lam2 = f2_mul(lam, lam, p, d_nonres)
    inner = f2_add(f2_sub(lam2, lam, p), (1, 0), p)
    inner3 = f2_pow(inner, 3, p, d_nonres)
    num = ((256 * inner3[0]) % p, (256 * inner3[1]) % p)
    lm1 = f2_sub(lam, (1, 0), p)
    lm1_sq = f2_mul(lm1, lm1, p, d_nonres)
    den = f2_mul(lam2, lm1_sq, p, d_nonres)
    if den == (0, 0):
        return None
    return f2_mul(num, f2_inv(den, p, d_nonres), p, d_nonres)


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-9012",
        "seed": SEED,
        "primes_total": len(PRIMES),
        "all_prime_ok": True,
        "all_class_counts_ok": True,
        "all_count_formula_ok": True,
        "all_j0_presence_ok": True,
        "all_j1728_presence_ok": True,
        "all_roots_verified_ok": True,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| p | p mod12 | #S_p | floor(p/12)+eps | j=0 in S | j=1728 in S | ok |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---|---|---|", file=sys.stderr)
    counts_by_class = {1: 0, 5: 0, 7: 0, 11: 0}
    total_roots_checked = 0
    for idx, prime in enumerate(PRIMES):
        p = prime
        prime_ok = is_prime(p)
        cls = p % 12
        if cls not in (1, 5, 7, 11):
            prime_ok = False
            violations += 1
        counts_by_class[cls] = counts_by_class.get(cls, 0) + 1
        if not prime_ok:
            out["all_prime_ok"] = False
            violations += 1
        eps = {1: 0, 5: 1, 7: 1, 11: 2}[cls]
        expected_count = p // 12 + eps
        expected_j0 = (p % 3 == 2)
        expected_j1728 = (p % 4 == 3)

        H = make_deuring_poly(p)
        # Check squarefree (all roots expected distinct).
        deriv = poly_deriv(H, p)
        sf_gcd = poly_gcd(H, deriv, p)
        squarefree_ok = len(sf_gcd) == 1
        if not squarefree_ok:
            violations += 1

        # F_p roots via gcd(H, x^p - x).
        xp = poly_powmod([0, 1], p, H, p)
        xp_minus_x = poly_sub(xp, [0, 1], p)
        g_fp = poly_gcd(H, xp_minus_x, p)
        roots = []
        if len(g_fp) > 1:
            # Since p <= 317 and g_fp splits over F_p, scan F_p values.
            for a in range(p):
                if poly_eval_scalar(g_fp, a, p) == 0:
                    roots.append((a, 0))
        # Reconstruct exact roots from g_fp scan; check count == deg g_fp.
        if len(roots) != len(g_fp) - 1:
            violations += 1
            out["all_roots_verified_ok"] = False

        # Remaining factor and quadratic factorization via Cantor-Zassenhaus.
        h_rest, rem = poly_divmod(H, g_fp, p)
        if rem:
            violations += 1
            out["all_roots_verified_ok"] = False
        rng = random.Random(SEED * 10000 + p)
        quads = []
        try:
            quads = cz_split_quadratics(h_rest, p, rng)
        except Exception:
            violations += 1
            out["all_roots_verified_ok"] = False
        d_nonres = nonsquare(p)
        for q in quads:
            if len(q) - 1 != 2:
                violations += 1
                out["all_roots_verified_ok"] = False
                continue
            rlist = quadratic_roots_fp2(q, p, d_nonres)
            for lam in rlist:
                if poly_eval_fp2(q, lam, p, d_nonres) != (0, 0):
                    violations += 1
                    out["all_roots_verified_ok"] = False
                roots.append(lam)

        # Verify every root satisfies H_p(lambda)=0 in F_{p^2}.
        for lam in roots:
            if poly_eval_fp2(H, lam, p, d_nonres) != (0, 0):
                violations += 1
                out["all_roots_verified_ok"] = False
        if len(roots) != len(H) - 1:
            violations += 1
            out["all_roots_verified_ok"] = False
        total_roots_checked += len(roots)

        # Map roots to j-invariants in F_{p^2} and deduplicate.
        jset = set()
        non_fp_j_count = 0
        for lam in roots:
            jv = j_invariant_fp2(lam, p, d_nonres)
            if jv is None:
                violations += 1
                out["all_roots_verified_ok"] = False
                continue
            if jv[1] % p != 0:
                non_fp_j_count += 1
            jset.add((jv[0] % p, jv[1] % p))
        count_ok = (len(jset) == expected_count)
        j0_present = ((0, 0) in jset)
        j1728_present = ((1728 % p, 0) in jset)
        j0_ok = (j0_present == expected_j0)
        j1728_ok = (j1728_present == expected_j1728)
        if not count_ok:
            out["all_count_formula_ok"] = False
            violations += 1
        if not j0_ok:
            out["all_j0_presence_ok"] = False
            violations += 1
        if not j1728_ok:
            out["all_j1728_presence_ok"] = False
            violations += 1
        ok_p = (
            prime_ok and squarefree_ok and count_ok and j0_ok
            and j1728_ok
        )
        out.update({
            f"p{idx}": p,
            f"mod12_{idx}": cls,
            f"count{idx}": len(jset),
            f"expected{idx}": expected_count,
            f"j0_present{idx}": j0_present,
            f"j1728_present{idx}": j1728_present,
            f"roots{idx}": len(roots),
            f"non_fp_j_roots{idx}": non_fp_j_count,
            f"squarefree{idx}": squarefree_ok,
            f"ok{idx}": ok_p,
        })
        print(
            f"| {p} | {cls} | {len(jset)} | {expected_count} | "
            f"{j0_present} | {j1728_present} | {ok_p} |",
            file=sys.stderr,
        )

    class_counts_ok = all(counts_by_class.get(r) == 5 for r in (1, 5, 7, 11))
    if not class_counts_ok:
        out["all_class_counts_ok"] = False
        violations += 1
    all_ok = (
        violations == 0
        and out["all_prime_ok"]
        and class_counts_ok
        and out["all_count_formula_ok"]
        and out["all_j0_presence_ok"]
        and out["all_j1728_presence_ok"]
        and out["all_roots_verified_ok"]
    )
    out.update({
        "counts_class_1": counts_by_class[1],
        "counts_class_5": counts_by_class[5],
        "counts_class_7": counts_by_class[7],
        "counts_class_11": counts_by_class[11],
        "total_distinct_j_checked": sum(
            out[f"count{i}"] for i in range(len(PRIMES))
        ),
        "total_roots_checked": total_roots_checked,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9012 verification in {elapsed:.3f}s; "
        f"primes={len(PRIMES)}, total_roots={total_roots_checked}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
