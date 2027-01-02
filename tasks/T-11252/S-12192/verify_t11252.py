#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11252.

Checks the truncated short-Weierstrass formal group identities over finite
fields F_p (p > 7, so 2,3,5,7 are units):

  * Hensel expansion w(z)=z^3+a z^7+b z^9+2a^2 z^11 satisfies
    w = z^3 + a z w^2 + b w^3 mod z^13;
  * invariant differential identity
    z w'(z) - w(z) = 2 w(z) f_omega(z) mod z^13;
  * L'(z)=f_omega(z), L(E(t))=t mod t^10, E(L(z))=z mod z^10;
  * F6 formula/commutativity/zero/exact inversion, associativity mod
    total degree 6 in scaled form (divisible by s^6);
  * L(F6(s z1, s z2)) = L(s z1)+L(s z2) mod total degree 6;
  * L([n]_E(z)) = n L(z) mod z^10 for sampled n in F_p;
  * ring-level p^2=0 collapse: over Z/p^2 Z, for z=p u, generic coefficient
    scalar multiplication collapses to n z, and the cleared-denominator
    formula collapses to 105 n z.

Polynomial arithmetic is exact coefficientwise mod p (and mod p^2 for the
collapse), deterministic, pure stdlib, with no timing keys.  The final stdout
line is a flat scalar ECDLP_RESULT_JSON.
"""
import json
import random

FIELD_PRIMES = (11, 13, 17, 19, 101, 1009)
COLLAPSE_PRIMES = (3, 5, 7, 11, 101, 1009)
SEED = 112520


def inv(a, p):
    return pow(a % p, p - 2, p)


def trim(poly):
    poly = [x for x in poly]
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def p_add(f, g, p):
    n = max(len(f), len(g))
    return trim([((f[i] if i < len(f) else 0) +
                  (g[i] if i < len(g) else 0)) % p for i in range(n)])


def p_sub(f, g, p):
    n = max(len(f), len(g))
    return trim([((f[i] if i < len(f) else 0) -
                  (g[i] if i < len(g) else 0)) % p for i in range(n)])


def p_scale(f, c, p):
    c %= p
    return trim([(x * c) % p for x in f])


def p_mul(f, g, p):
    if len(f) == 1 and f[0] == 0:
        return [0]
    if len(g) == 1 and g[0] == 0:
        return [0]
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                if b:
                    out[i + j] = (out[i + j] + a * b) % p
    return trim(out)


def p_pow(f, n, p):
    r = [1]
    b = trim(f)
    while n > 0:
        if n & 1:
            r = p_mul(r, b, p)
        b = p_mul(b, b, p)
        n >>= 1
    return r


def p_compose(outer, inner, p):
    # outer(inner(t))
    result = [0]
    power = [1]
    for coeff in outer:
        if coeff:
            result = p_add(result, p_scale(power, coeff, p), p)
        power = p_mul(power, inner, p)
    return trim(result)


def p_deriv(f, p):
    if len(f) <= 1:
        return [0]
    return trim([(i * f[i]) % p for i in range(1, len(f))])


def vanishing_below(poly, upto, p):
    for i in range(min(upto, len(poly))):
        if poly[i] % p != 0:
            return False
    return True


def poly_const(c, p):
    return [c % p]


def poly_x():
    return [0, 1]


def field_hensel_inv(primes, rng):
    checks_h = viol_h = checks_d = viol_d = 0
    checks_L = viol_L = checks_E = viol_E = checks_Lder = viol_Lder = 0
    checks_scalar = viol_scalar = 0
    for p in primes:
        inv3 = inv(3, p)
        inv5 = inv(5, p)
        inv7 = inv(7, p)
        inv15 = inv(15, p)
        x = poly_x()
        x3 = p_pow(x, 3, p)
        x7 = p_pow(x, 7, p)
        x9 = p_pow(x, 9, p)
        x11 = p_pow(x, 11, p)
        ab_samples = [(0, 0), (1, 2), (3, 5), (p - 1, p - 1),
                      (rng.randrange(p), rng.randrange(p)),
                      (rng.randrange(p), rng.randrange(p))]
        for a, b in ab_samples:
            a %= p
            b %= p
            # wSer polynomial
            w = trim(p_add(x3,
                  p_add(p_scale(x7, a, p),
                  p_add(p_scale(x9, b, p),
                        p_scale(x11, (2 * a * a) % p, p), p), p), p))
            rhs = p_add(x3,
                  p_add(p_scale(p_mul(x, p_pow(w, 2, p), p), a, p),
                        p_scale(p_pow(w, 3, p), b, p), p), p)
            checks_h += 1
            if not vanishing_below(p_sub(w, rhs, p), 13, p):
                viol_h += 1
            # invariant differential
            wd = p_deriv(w, p)
            fomega = [1, 0, 0, 0, (2 * a) % p, 0, (3 * b) % p, 0,
                      (6 * a * a) % p]
            lhs_d = p_sub(p_sub(p_mul(x, wd, p), w, p),
                          p_scale(p_mul(w, fomega, p), 2, p), p)
            checks_d += 1
            if not vanishing_below(lhs_d, 13, p):
                viol_d += 1
            # L, E
            c5 = (2 * a * inv5) % p
            c7 = (3 * b * inv7) % p
            c9 = (2 * a * a * inv3) % p
            d5 = (-c5) % p
            d7 = (-c7) % p
            d9 = (2 * a * a * inv15) % p
            L = [0, 1, 0, 0, 0, c5, 0, c7, 0, c9]
            E = [0, 1, 0, 0, 0, d5, 0, d7, 0, d9]
            # derivative check
            checks_Lder += 1
            if p_sub(p_deriv(L, p), fomega, p) != [0]:
                viol_Lder += 1
            # compositions
            LE = p_compose(L, E, p)
            checks_L += 1
            if not vanishing_below(p_sub(LE, x, p), 10, p):
                viol_L += 1
            EL = p_compose(E, L, p)
            checks_E += 1
            if not vanishing_below(p_sub(EL, x, p), 10, p):
                viol_E += 1
            # scalar multiplication linearization
            for n in (0, 1, 2, p - 1, rng.randrange(p)):
                n %= p
                n2 = n * n % p
                n5 = pow(n, 5, p)
                n7 = pow(n, 7, p)
                n9 = pow(n, 9, p)
                A5 = c5 * ((n - n5) % p) % p
                A7 = c7 * ((n - n7) % p) % p
                A9 = ((c9 * n) - ((4 * a * a % p) * inv5 % p) * n5
                      + ((2 * a * a % p) * inv15 % p) * n9) % p
                Y = [0, n, 0, 0, 0, A5, 0, A7, 0, A9]
                LY = p_compose(L, Y, p)
                nL = p_scale(L, n, p)
                checks_scalar += 1
                if not vanishing_below(p_sub(LY, nL, p), 10, p):
                    viol_scalar += 1
    return (checks_h, viol_h, checks_d, viol_d, checks_Lder, viol_Lder,
            checks_L, viol_L, checks_E, viol_E, checks_scalar, viol_scalar)


def poly_s(scale, p):
    return [0, scale % p]


def F6_poly(a, X, Y, p):
    # X + Y - 2 a X Y (X^3 + 2 X^2 Y + 2 X Y^2 + Y^3)
    X2 = p_mul(X, X, p)
    X3 = p_mul(X2, X, p)
    Y2 = p_mul(Y, Y, p)
    Y3 = p_mul(Y2, Y, p)
    inner = p_add(X3,
              p_add(p_scale(p_mul(X2, Y, p), 2, p),
              p_add(p_scale(p_mul(X, Y2, p), 2, p), Y3, p), p), p)
    corr = p_scale(p_mul(p_mul(X, Y, p), inner, p), (2 * a) % p, p)
    return p_sub(p_add(X, Y, p), corr, p)


def L_poly_from_ab(a, b, Z, p):
    c5 = (2 * a * inv(5, p)) % p
    c7 = (3 * b * inv(7, p)) % p
    c9 = (2 * a * a * inv(3, p)) % p
    return p_add(Z,
           p_add(p_scale(p_pow(Z, 5, p), c5, p),
           p_add(p_scale(p_pow(Z, 7, p), c7, p),
                 p_scale(p_pow(Z, 9, p), c9, p), p), p), p)


def field_f6_checks(primes, rng):
    comm = viol_comm = zero = viol_zero = neg = viol_neg = 0
    assoc = viol_assoc = logadd = viol_logadd = 0
    for p in primes:
        # exact pointwise F6 axioms on exhaustive small primes and samples
        if p <= 19:
            vals = range(p)
        else:
            vals = [0, 1, 2, 3, p - 1, p - 2,
                    rng.randrange(p), rng.randrange(p),
                    rng.randrange(p), rng.randrange(p)]
        for a in (1, 3, p - 1):
            for x in vals:
                for y in vals[:min(len(vals), 8)]:
                    fx = F6_poly(a, poly_const(x, p), poly_const(y, p), p)
                    fy = F6_poly(a, poly_const(y, p), poly_const(x, p), p)
                    comm += 1
                    if fx != fy:
                        viol_comm += 1
                z0 = F6_poly(a, poly_const(x, p), [0], p)
                zero += 1
                if z0 != poly_const(x, p):
                    viol_zero += 1
                zn = F6_poly(a, poly_const(x, p),
                             poly_const((-x) % p, p), p)
                neg += 1
                if zn != [0]:
                    viol_neg += 1
        # scaled associativity and log additivity mod total degree 6
        if p <= 19:
            triples = [(rng.randrange(p), rng.randrange(p),
                        rng.randrange(p)) for _ in range(30)]
            pairs = [(rng.randrange(p), rng.randrange(p))
                     for _ in range(30)]
        else:
            triples = [(rng.randrange(p), rng.randrange(p),
                        rng.randrange(p)) for _ in range(20)]
            pairs = [(rng.randrange(p), rng.randrange(p))
                     for _ in range(20)]
        for a, b in ((1, 2), (3, 5), (rng.randrange(p), rng.randrange(p))):
            for (z1, z2, z3) in triples:
                S1 = poly_s(1, p)
                X = p_scale(S1, z1, p)
                Y = p_scale(S1, z2, p)
                Z = p_scale(S1, z3, p)
                left = F6_poly(a, F6_poly(a, X, Y, p), Z, p)
                right = F6_poly(a, X, F6_poly(a, Y, Z, p), p)
                assoc += 1
                if not vanishing_below(p_sub(left, right, p), 6, p):
                    viol_assoc += 1
            for (z1, z2) in pairs:
                # polynomial variable s times scalar z1, z2
                S1 = poly_s(1, p)
                # p_scale multiplies coefficients, giving z1*s
                X = p_scale(S1, z1, p)
                Y = p_scale(S1, z2, p)
                F = F6_poly(a, X, Y, p)
                LF = L_poly_from_ab(a, b, F, p)
                Lsum = p_add(L_poly_from_ab(a, b, X, p),
                             L_poly_from_ab(a, b, Y, p), p)
                logadd += 1
                if not vanishing_below(p_sub(LF, Lsum, p), 6, p):
                    viol_logadd += 1
    return (comm, viol_comm, zero, viol_zero, neg, viol_neg,
            assoc, viol_assoc, logadd, viol_logadd)


def zmod_scalar_core(c5, c7, d9, n, z, mod):
    return (n * z + c5 * (n - pow(n, 5, mod)) * pow(z, 5, mod) +
            c7 * (n - pow(n, 7, mod)) * pow(z, 7, mod) +
            d9 * pow(z, 9, mod)) % mod


def zmod_scalar_cleared(a, b, n, z, mod):
    return (105 * n * z +
            (42 * a) * (n - pow(n, 5, mod)) * pow(z, 5, mod) +
            (45 * b) * (n - pow(n, 7, mod)) * pow(z, 7, mod) +
            (70 * a * a * n - 84 * a * a * pow(n, 5, mod) +
             14 * a * a * pow(n, 9, mod)) * pow(z, 9, mod)) % mod


def p2_collapse_checks(primes, rng):
    core_checks = core_viol = cleared_checks = cleared_viol = 0
    for p in primes:
        mod = p * p
        samples = []
        if p <= 11:
            for u in range(p):
                samples.append((u, rng.randrange(mod)))
                samples.append((rng.randrange(mod), u))
        else:
            for _ in range(15):
                samples.append((rng.randrange(mod), rng.randrange(mod)))
        for u, n in samples:
            z = (p * u) % mod
            c5 = rng.randrange(mod)
            c7 = rng.randrange(mod)
            d9 = rng.randrange(mod)
            core_checks += 1
            if zmod_scalar_core(c5, c7, d9, n, z, mod) != (n * z) % mod:
                core_viol += 1
            a = rng.randrange(mod)
            b = rng.randrange(mod)
            cleared_checks += 1
            if zmod_scalar_cleared(a, b, n, z, mod) != (
                    105 * n * z) % mod:
                cleared_viol += 1
    return core_checks, core_viol, cleared_checks, cleared_viol


def main():
    rng = random.Random(SEED)
    (h_c, h_v, d_c, d_v, ld_c, ld_v, L_c, L_v, E_c, E_v,
     sc_c, sc_v) = field_hensel_inv(FIELD_PRIMES, rng)
    (comm_c, comm_v, zero_c, zero_v, neg_c, neg_v,
     assoc_c, assoc_v, log_c, log_v) = field_f6_checks(FIELD_PRIMES, rng)
    core_c, core_v, clr_c, clr_v = p2_collapse_checks(
        COLLAPSE_PRIMES, rng)
    out = {
        "task": "T-11252",
        "seed": SEED,
        "fields_tested": len(FIELD_PRIMES),
        "collapse_moduli_tested": len(COLLAPSE_PRIMES),
        "hensel_checks": h_c,
        "hensel_violations": h_v,
        "invariant_differential_checks": d_c,
        "invariant_differential_violations": d_v,
        "formal_derivative_checks": ld_c,
        "formal_derivative_violations": ld_v,
        "log_comp_exp_checks": L_c,
        "log_comp_exp_violations": L_v,
        "exp_comp_log_checks": E_c,
        "exp_comp_log_violations": E_v,
        "f6_commutativity_checks": comm_c,
        "f6_commutativity_violations": comm_v,
        "f6_zero_checks": zero_c,
        "f6_zero_violations": zero_v,
        "f6_inversion_checks": neg_c,
        "f6_inversion_violations": neg_v,
        "f6_assoc_mod_deg6_checks": assoc_c,
        "f6_assoc_mod_deg6_violations": assoc_v,
        "f6_log_add_mod_deg6_checks": log_c,
        "f6_log_add_mod_deg6_violations": log_v,
        "scalar_linearization_checks": sc_c,
        "scalar_linearization_violations": sc_v,
        "p2_core_collapse_checks": core_c,
        "p2_core_collapse_violations": core_v,
        "p2_cleared_collapse_checks": clr_c,
        "p2_cleared_collapse_violations": clr_v,
        "total_violations": (h_v + d_v + ld_v + L_v + E_v + comm_v +
                             zero_v + neg_v + assoc_v + log_v + sc_v +
                             core_v + clr_v),
    }
    out["ok"] = bool(
        out["total_violations"] == 0
        and out["hensel_checks"] > 0
        and out["invariant_differential_checks"] > 0
        and out["formal_derivative_checks"] > 0
        and out["log_comp_exp_checks"] > 0
        and out["exp_comp_log_checks"] > 0
        and out["f6_commutativity_checks"] > 0
        and out["f6_zero_checks"] > 0
        and out["f6_inversion_checks"] > 0
        and out["f6_assoc_mod_deg6_checks"] > 0
        and out["f6_log_add_mod_deg6_checks"] > 0
        and out["scalar_linearization_checks"] > 0
        and out["p2_core_collapse_checks"] > 0
        and out["p2_cleared_collapse_checks"] > 0)
    print("T-11252 truncated formal group / logarithm / p^2 collapse verifier")
    print(f"fields={out['fields_tested']} hensel={h_c} invdiff={d_c} "
          f"Lcomp={L_c} Ecomp={E_c} scalar={sc_c} "
          f"assoc={assoc_c} logadd={log_c} "
          f"p2_core={core_c} p2_cleared={clr_c} "
          f"violations={out['total_violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
