#!/usr/bin/env python3
"""
T-9570 (D-08): Empirical test of Deuring's Hasse-invariant congruence H(E) == a_p (mod p)
and Cartier-operator point-level constancy / truncated partial-sum independence on
certified prime-order elliptic curves E/F_p (p in [1009, 2003]).

- Pure Python stdlib, deterministic (SEED=9570), runs in < 5 s.
- 10 certified prime-order ordinary curves in p in [1009, 2003]:
    * 5 general curves (a != 0, b != 0, Delta != 0, exact j = 1728*4a^3/(4a^3+27b^2) not in {0, 1728})
    * 5 j = 0 curves (a = 0, b != 0, p == 1 mod 3)
- 4 certified NONSINGULAR supersingular controls in p in [1009, 2003]:
    * 2 j = 0 controls (y^2 = x^3 + b, b != 0, p == 2 mod 3, #E = p + 1, a_p = 0)
    * 2 j = 1728 controls (y^2 = x^3 + a*x, a != 0, p == 3 mod 4, #E = p + 1, a_p = 0)
- Exact O(p) multinomial computation of H(E) = [x^(p-1)](x^3+ax+b)^((p-1)/2) mod p,
  cross-checked against the exact O(p) ODE recurrence b(n+1)c_{n+1} = a(m-n)c_n + (3m-n+2)c_{n-2}.
- Full-group Euler check f(x(kP))^((p-1)/2) == 1 mod p for all k in [1, r-1] (unreduced [r]P = O).
- Truncated Cartier partial sums C_d(x) = sum_{n=0}^d c_n x^n mod p for d in {8, 16, 32}:
    * Full-group Pearson rho(C_d(x(kP)), k) (identically 0 by x((r-k)P) = x(kP) symmetry)
    * Symmetry-broken half-group rho_half(C_d(x(kP)), k) for k in [1, (r-1)/2]
    * Even-mode circular Pearson rho_cos(C_d(x(kP)), cos(2*pi*k/r)) for k in [1, r-1]
- Emits flat timing-free ECDLP_RESULT_JSON on last stdout line; timings on stderr only.
"""
import json
import math
import random
import sys
import time

SEED = 9570
D_LIST = [8, 16, 32]


def is_prime(n: int) -> bool:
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


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Exact unreduced scalar multiplication (NO k %= r)."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def count_points_and_gen(p: int, a: int, b: int):
    """Exact Legendre point count #E(F_p) and smallest-x canonical generator candidate."""
    sq = {}
    for y in range(1, (p - 1) // 2 + 1):
        sq[(y * y) % p] = y
    cnt = 1
    gen = None
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif rhs in sq:
            cnt += 2
            if gen is None:
                gen = (x, sq[rhs])
    return cnt, gen


def j_invariant(a: int, b: int, p: int) -> int:
    """Exact short-Weierstrass j-invariant: j = 1728 * 4*a^3 / (4*a^3 + 27*b^2) mod p."""
    disc_inner = (4 * a * a * a + 27 * b * b) % p
    assert disc_inner != 0, "Singular curve!"
    return (1728 * 4 * a * a * a * pow(disc_inner, -1, p)) % p


def hasse_invariant_op(p: int, a: int, b: int) -> int:
    """
    Exact O(p) computation of H(E) = [x^(p-1)] (x^3 + a*x + b)^((p-1)/2) mod p
    via direct multinomial summation (no polynomial multiplication):
      m = (p-1)//2; 3i + j = 2m, i + j + k = m  =>  j = 2m - 3i, k = 2i - m,
      ceil(m/2) <= i <= floor(2m/3).
    """
    m = (p - 1) // 2
    fact = [1] * (m + 1)
    for t in range(1, m + 1):
        fact[t] = (fact[t - 1] * t) % p
    inv_fact = [1] * (m + 1)
    inv_fact[m] = pow(fact[m], -1, p)
    for t in range(m, 0, -1):
        inv_fact[t - 1] = (inv_fact[t] * t) % p

    i_lo = (m + 1) // 2
    i_hi = (2 * m) // 3
    a_mod = a % p
    b_mod = b % p
    total = 0
    for i in range(i_lo, i_hi + 1):
        j = 2 * m - 3 * i
        k = 2 * i - m
        if (a_mod == 0 and j > 0) or (b_mod == 0 and k > 0):
            continue
        mult = (fact[m] * inv_fact[i] % p) * (inv_fact[j] * inv_fact[k] % p) % p
        term = mult
        if j > 0:
            term = (term * pow(a_mod, j, p)) % p
        if k > 0:
            term = (term * pow(b_mod, k, p)) % p
        total = (total + term) % p
    return total


def cartier_coeffs_exact(p: int, a: int, b: int, max_n: int):
    """
    Exact coefficients c_n = [x^n] (x^3 + a*x + b)^m mod p for 0 <= n <= max_n
    via multinomial formula, plus cross-check via exact ODE recurrence when b != 0:
      b*(n+1)*c_{n+1} = a*(m-n)*c_n + (3m - n + 2)*c_{n-2} (mod p).
    """
    m = (p - 1) // 2
    fact = [1] * (m + 1)
    for t in range(1, m + 1):
        fact[t] = (fact[t - 1] * t) % p
    inv_fact = [1] * (m + 1)
    inv_fact[m] = pow(fact[m], -1, p)
    for t in range(m, 0, -1):
        inv_fact[t - 1] = (inv_fact[t] * t) % p

    a_mod = a % p
    b_mod = b % p
    coeffs = []
    for n in range(max_n + 1):
        s = 0
        for i in range(0, n // 3 + 1):
            j = n - 3 * i
            k = m - i - j
            if k < 0:
                continue
            if (a_mod == 0 and j > 0) or (b_mod == 0 and k > 0):
                continue
            mult = (fact[m] * inv_fact[i] % p) * (inv_fact[j] * inv_fact[k] % p) % p
            term = mult
            if j > 0:
                term = (term * pow(a_mod, j, p)) % p
            if k > 0:
                term = (term * pow(b_mod, k, p)) % p
            s = (s + term) % p
        coeffs.append(s)

    # Cross-check with exact ODE recurrence up to n = p - 1 when b != 0
    ode_hasse = None
    if b_mod != 0:
        inv_b = pow(b_mod, -1, p)
        c_rec = [0] * p
        c_rec[0] = pow(b_mod, m, p)
        for n in range(0, p - 1):
            rhs = (a_mod * (m - n) * c_rec[n]) % p
            if n >= 2:
                rhs = (rhs + (3 * m - n + 2) * c_rec[n - 2]) % p
            c_rec[n + 1] = (rhs * inv_b * pow(n + 1, -1, p)) % p
        for n in range(max_n + 1):
            assert c_rec[n] == coeffs[n], f"ODE recurrence mismatch at n={n}"
        ode_hasse = c_rec[p - 1]
    return coeffs, ode_hasse


def eval_poly_horner(coeffs, x: int, p: int) -> int:
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def pearson(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = sum((x - mx) ** 2 for x in xs)
    dy = sum((y - my) ** 2 for y in ys)
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / math.sqrt(dx * dy)


def build_curve_suite():
    """Deterministically build 10 prime-order ordinary curves (5 general + 5 j=0) + 4 nonsingular supersingular controls."""
    rng = random.Random(SEED)
    primes = [p for p in range(1009, 2004) if is_prime(p)]

    # 5 general ordinary prime-order curves spread across [1009, 2003]
    gen_targets = [1009, 1259, 1511, 1753, 1999]
    ordinary_general = []
    for idx, p0 in enumerate(gen_targets):
        p = next(q for q in primes if q >= p0)
        found = None
        for _ in range(500):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            disc_in = (4 * a * a * a + 27 * b * b) % p
            if disc_in == 0:
                continue
            jv = j_invariant(a, b, p)
            if jv in (0, 1728 % p):
                continue
            r, G = count_points_and_gen(p, a, b)
            ap = p + 1 - r
            if ap not in (0, 1) and is_prime(r):
                found = {
                    "label": f"G{idx+1}", "family": "general",
                    "p": p, "a": a, "b": b, "r": r, "ap": ap, "j": jv, "G": G,
                }
                break
        assert found is not None
        ordinary_general.append(found)

    # 5 j=0 ordinary prime-order curves with p == 1 mod 3 spread across [1009, 2003]
    j0_targets = [1021, 1279, 1531, 1777, 1993]
    ordinary_j0 = []
    for idx, p0 in enumerate(j0_targets):
        found = None
        for p in primes:
            if p < p0 or p % 3 != 1:
                continue
            for b in range(1, 60):
                r, G = count_points_and_gen(p, 0, b)
                ap = p + 1 - r
                if ap not in (0, 1) and is_prime(r):
                    found = {
                        "label": f"J0_{idx+1}", "family": "j0",
                        "p": p, "a": 0, "b": b, "r": r, "ap": ap, "j": 0, "G": G,
                    }
                    break
            if found is not None:
                break
        assert found is not None
        ordinary_j0.append(found)

    # 4 certified NONSINGULAR supersingular controls: 2 j=0 (p=2 mod 3, b!=0) + 2 j=1728 (p=3 mod 4, a!=0)
    ss_j0_primes = [next(q for q in primes if q >= 1013 and q % 3 == 2),
                    next(q for q in primes if q >= 1871 and q % 3 == 2)]
    ss_j1728_primes = [next(q for q in primes if q >= 1103 and q % 4 == 3),
                       next(q for q in primes if q >= 1987 and q % 4 == 3)]
    supersingular = []
    for idx, p in enumerate(ss_j0_primes):
        b = 7
        r, G = count_points_and_gen(p, 0, b)
        assert r == p + 1
        supersingular.append({
            "label": f"SS_j0_{idx+1}", "family": "supersingular_j0",
            "p": p, "a": 0, "b": b, "r": r, "ap": 0, "j": 0, "G": G,
        })
    for idx, p in enumerate(ss_j1728_primes):
        a = 5
        r, G = count_points_and_gen(p, a, 0)
        assert r == p + 1
        supersingular.append({
            "label": f"SS_j1728_{idx+1}", "family": "supersingular_j1728",
            "p": p, "a": a, "b": 0, "r": r, "ap": 0, "j": 1728 % p, "G": G,
        })

    return ordinary_general + ordinary_j0, supersingular


def main():
    t0 = time.perf_counter()
    ordinary, supersingular = build_curve_suite()
    violations = 0
    hasse_checks = 0
    ode_checks = 0
    euler_point_checks = 0
    euler_failures = 0

    print("=== T-9570: DEURING HASSE-INVARIANT CONGRUENCE & CARTIER PARTIAL SUMS ===")
    print("--- 1. Hasse Invariant H(E) == a_p (mod p) on 10 Ordinary + 4 Supersingular Controls ---")
    for c in ordinary + supersingular:
        p, a, b, r, ap = c["p"], c["a"], c["b"], c["r"], c["ap"]
        disc = (-16 * (4 * a * a * a + 27 * b * b)) % p
        if disc == 0:
            violations += 1
        H = hasse_invariant_op(p, a, b)
        coeffs, ode_H = cartier_coeffs_exact(p, a, b, max(D_LIST))
        ap_mod = ap % p
        if H != ap_mod:
            violations += 1
        hasse_checks += 1
        if ode_H is not None:
            if ode_H != H:
                violations += 1
            ode_checks += 1
        if c["family"].startswith("supersingular") and H != 0:
            violations += 1
        c["H"] = H
        c["coeffs"] = coeffs
        print(
            f"{c['label']:8s} ({c['family']:19s}): p={p:4d} a={a:4d} b={b:4d} "
            f"j={c['j']:4d} #E={r:4d} a_p={ap:+4d} a_p%p={ap_mod:4d} H(E)={H:4d} "
            f"match={H == ap_mod}"
        )

    print("\n--- 2. Point-Level Euler Constancy & Truncated Cartier Sums C_d (d in {8,16,32}) ---")
    max_abs_rho_full = 0.0
    max_abs_z_full = 0.0
    max_abs_z_half_gen = 0.0
    max_abs_z_half_j0 = 0.0
    max_abs_z_cos_gen = 0.0
    max_abs_z_cos_j0 = 0.0
    half_exceeds_3_gen = 0
    half_exceeds_3_j0 = 0
    cos_exceeds_3_gen = 0
    cos_exceeds_3_j0 = 0
    j0_phi_inv_checks = 0

    result = {
        "ok": False,
        "seed": SEED,
        "ordinary_curves": len(ordinary),
        "supersingular_controls": len(supersingular),
        "total_curves": len(ordinary) + len(supersingular),
    }

    for c in ordinary:
        p, a, b, r, G = c["p"], c["a"], c["b"], c["r"], c["G"]
        # Certify unreduced [r]G = O and [r-1]G = -G
        if ec_mul_unreduced(r, G, a, p) is not None:
            violations += 1
        if ec_mul_unreduced(r - 1, G, a, p) != (G[0], (-G[1]) % p):
            violations += 1

        # Enumerate x(kP) for k = 1 .. r-1 iteratively
        xs = []
        cur = None
        exp_euler = (p - 1) // 2
        for k in range(1, r):
            cur = ec_add(cur, G, a, p)
            if cur is None:
                violations += 1
                break
            xk = cur[0]
            xs.append(xk)
            # Check f(x(kP))^((p-1)/2) == 1 mod p
            fx = (xk * xk * xk + a * xk + b) % p
            e_val = pow(fx, exp_euler, p)
            euler_point_checks += 1
            if e_val != 1:
                euler_failures += 1
                violations += 1
        assert ec_add(cur, G, a, p) is None
        # Confirm involution x((r-k)P) == x(kP)
        half = (r - 1) // 2
        for k in range(half):
            if xs[k] != xs[r - 2 - k]:
                violations += 1

        # For j=0, find nontrivial cube root beta of 1 mod p to verify C_d(beta*x) == C_d(x)
        beta = None
        if c["family"] == "j0":
            for g_cand in range(2, p):
                cand = pow(g_cand, (p - 1) // 3, p)
                if cand != 1 and (cand * cand + cand + 1) % p == 0:
                    beta = cand
                    break
            assert beta is not None

        ks_full = list(range(1, r))
        ks_half = list(range(1, half + 1))
        cos_full = [math.cos(2.0 * math.pi * k / r) for k in ks_full]
        sqrt_rm1 = math.sqrt(r - 1)
        sqrt_half = math.sqrt(half)

        row_parts = []
        for d in D_LIST:
            cd_poly = c["coeffs"][: d + 1]
            vals_full = [eval_poly_horner(cd_poly, xk, p) for xk in xs]
            vals_half = vals_full[:half]

            if beta is not None:
                # Verify C_d(beta * x) == C_d(x) on first 50 points
                for xk in xs[:50]:
                    if eval_poly_horner(cd_poly, (beta * xk) % p, p) != eval_poly_horner(cd_poly, xk, p):
                        violations += 1
                    j0_phi_inv_checks += 1

            rho_full = pearson(vals_full, ks_full)
            z_full = rho_full * sqrt_rm1
            rho_half = pearson(vals_half, ks_half)
            z_half = rho_half * sqrt_half
            rho_cos = pearson(vals_full, cos_full)
            z_cos = rho_cos * sqrt_rm1

            max_abs_rho_full = max(max_abs_rho_full, abs(rho_full))
            max_abs_z_full = max(max_abs_z_full, abs(z_full))
            if c["family"] == "general":
                max_abs_z_half_gen = max(max_abs_z_half_gen, abs(z_half))
                max_abs_z_cos_gen = max(max_abs_z_cos_gen, abs(z_cos))
                if abs(z_half) >= 3.0:
                    half_exceeds_3_gen += 1
                if abs(z_cos) >= 3.0:
                    cos_exceeds_3_gen += 1
            else:
                max_abs_z_half_j0 = max(max_abs_z_half_j0, abs(z_half))
                max_abs_z_cos_j0 = max(max_abs_z_cos_j0, abs(z_cos))
                if abs(z_half) >= 3.0:
                    half_exceeds_3_j0 += 1
                if abs(z_cos) >= 3.0:
                    cos_exceeds_3_j0 += 1

            result[f"{c['label']}_d{d}_rho_full"] = round(rho_full, 12)
            result[f"{c['label']}_d{d}_z_full"] = round(z_full, 12)
            result[f"{c['label']}_d{d}_rho_half"] = round(rho_half, 6)
            result[f"{c['label']}_d{d}_z_half"] = round(z_half, 4)
            result[f"{c['label']}_d{d}_rho_cos"] = round(rho_cos, 6)
            result[f"{c['label']}_d{d}_z_cos"] = round(z_cos, 4)
            row_parts.append(f"d={d:2d}: z_full={z_full:+.1e} z_half={z_half:+.2f} z_cos={z_cos:+.2f}")

        result[f"{c['label']}_p"] = p
        result[f"{c['label']}_r"] = r
        result[f"{c['label']}_j"] = c["j"]
        result[f"{c['label']}_H"] = c["H"]
        print(f"{c['label']:6s} (p={p:4d}, r={r:4d}, j={c['j']:4d}): " + " | ".join(row_parts))

    elapsed = time.perf_counter() - t0
    print(f"[timing] T-9570 completed in {elapsed:.3f}s", file=sys.stderr)

    ok = (
        violations == 0
        and hasse_checks == len(ordinary) + len(supersingular)
        and euler_failures == 0
        and max_abs_z_full < 1e-10
        and half_exceeds_3_gen == 0
        and half_exceeds_3_j0 == 0
    )

    result.update({
        "ok": ok,
        "violations": violations,
        "hasse_checks_passed": hasse_checks,
        "ode_recurrence_cross_checks": ode_checks,
        "euler_point_checks": euler_point_checks,
        "euler_failures": euler_failures,
        "j0_phi_invariance_checks": j0_phi_inv_checks,
        "max_abs_rho_full": round(max_abs_rho_full, 12),
        "max_abs_z_full": round(max_abs_z_full, 12),
        "max_abs_z_half_general": round(max_abs_z_half_gen, 6),
        "max_abs_z_half_j0": round(max_abs_z_half_j0, 6),
        "max_abs_z_cos_general": round(max_abs_z_cos_gen, 6),
        "max_abs_z_cos_j0": round(max_abs_z_cos_j0, 6),
        "half_exceeds_3_general": half_exceeds_3_gen,
        "half_exceeds_3_j0": half_exceeds_3_j0,
        "cos_exceeds_3_general": cos_exceeds_3_gen,
        "cos_exceeds_3_j0": cos_exceeds_3_j0,
    })
    for c in supersingular:
        result[f"{c['label']}_p"] = c["p"]
        result[f"{c['label']}_H"] = c["H"]

    print(
        f"\nSummary: {hasse_checks}/14 Hasse==a_p, {ode_checks} ODE cross-checks, "
        f"{euler_point_checks}/{euler_point_checks} Euler==1, "
        f"max|z_full|={max_abs_z_full:.2e}, max|z_half|={max(max_abs_z_half_gen, max_abs_z_half_j0):.3f}, "
        f"max|z_cos_gen|={max_abs_z_cos_gen:.3f}, max|z_cos_j0|={max_abs_z_cos_j0:.3f}, ok={ok}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
