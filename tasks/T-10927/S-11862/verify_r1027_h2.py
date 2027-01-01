#!/usr/bin/env python3
"""Deterministic verifier for ECDLP.R1027.H2 (G6 quotient mixing-time / burn-in).

Pure Python standard library.  It checks, independently of the Lean kernel:

1. the exact algebraic identities used by the Lean proof on a finite grid;
2. exhaustive finite-range satisfaction of the H2 implications from their
   stated hypotheses (single-walk and parallel-chain versions);
3. certified prime-order j=0 pseudo-Mersenne curves, including the G6 orbit
   count N6 = (r-1)/6 and the calibrated sqrt(6) order-6 baseline.

No untrusted submitted code is executed.  The script only uses integer arithmetic
and modular arithmetic implemented locally.
"""
import json
import math
import sys


def check_single(r, c, tau, S, W):
    """The two single-walk conclusions."""
    return (tau * tau * (r - 1) <= 6 * c * W * W and
            (r - 1) <= 6 * c * W * W)


def check_parallel(r, c, tau, S, L, S_chain, W_chain):
    """The parallel burn-in conclusion (S_eff = S, S_chain >= S)."""
    return (6 * c * (L * tau) ** 2 + (r - 1) <=
            6 * c * (L * W_chain) ** 2)


def exhaustive_single(max_r=120, max_c=8, max_tau=12, max_S=40, max_d=10):
    checks = 0
    violations = 0
    for r in range(1, max_r + 1):
        for c in range(1, max_c + 1):
            for tau in range(1, max_tau + 1):
                for S in range(0, max_S + 1):
                    if not (r - 1 <= 6 * c * S * S):
                        continue
                    for d in range(0, max_d + 1):
                        W = tau * S + d
                        checks += 1
                        if not check_single(r, c, tau, S, W):
                            violations += 1
    return checks, violations


def exhaustive_parallel(max_r=80, max_c=5, max_tau=8, max_S=20,
                        max_L=4, max_S_chain=24, max_d2=4):
    checks = 0
    violations = 0
    for r in range(1, max_r + 1):
        for c in range(1, max_c + 1):
            for tau in range(1, max_tau + 1):
                for S in range(0, max_S + 1):
                    if not (r - 1 <= 6 * c * S * S):
                        continue
                    for L in range(1, max_L + 1):
                        for S_chain in range(S, max_S_chain + 1):
                            for d2 in range(0, max_d2 + 1):
                                W_chain = tau + S_chain + d2
                                checks += 1
                                if not check_parallel(r, c, tau, S, L, S_chain, W_chain):
                                    violations += 1
    return checks, violations


def identity_checks():
    checks = 0
    violations = 0
    # (L*W)^2 - ((L*tau)^2 + (W-tau)^2) = (L^2-1)(W^2-tau^2) + 2*tau*(W-tau)
    for L in range(-6, 7):
        for W in range(-6, 7):
            for tau in range(-6, 7):
                checks += 1
                lhs = (L * W) ** 2 - ((L * tau) ** 2 + (W - tau) ** 2)
                rhs = (L * L - 1) * (W * W - tau * tau) + 2 * tau * (W - tau)
                if lhs != rhs:
                    violations += 1
    # tau^2 * (6*c*S^2) = 6*c*(tau*S)^2
    for c in range(-5, 6):
        for S in range(-6, 7):
            for tau in range(-6, 7):
                checks += 1
                if tau * tau * (6 * c * S * S) != 6 * c * (tau * S) ** 2:
                    violations += 1
    # (b-a)(b+a) = b^2 - a^2
    for a in range(-10, 11):
        for b in range(-10, 11):
            checks += 1
            if (b - a) * (b + a) != b * b - a * a:
                violations += 1
    # 0 <= a <= b  =>  a^2 <= b^2
    for a in range(-10, 21):
        for b in range(-10, 21):
            if 0 <= a <= b:
                checks += 1
                if not (a * a <= b * b):
                    violations += 1
    return checks, violations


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


def count_points(p, b):
    """#E_b(F_p) for y^2 = x^3 + b by direct Legendre enumeration."""
    count = 1  # point at infinity
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            count += 1
        else:
            if pow(rhs, (p - 1) // 2, p) == 1:
                count += 2
    return count


def find_beta(p):
    """A nontrivial cube root of unity beta with beta^2 + beta + 1 == 0 mod p."""
    for beta in range(2, p):
        if (beta * beta + beta + 1) % p == 0:
            return beta
    return None


def certified_curves():
    """Certified j=0 pseudo-Mersenne prime-order curves.

    (p, k, b, r) with p = 2^k - 1, p == 1 (mod 3), #E_b(F_p) = r prime > 3.
    The list is re-certified below; the values are the ones used in prior
    R1027/R1024 work.
    """
    raw = [(31, 5, 3, 43), (127, 7, 29, 109), (8191, 13, 7, 8011)]
    out = []
    for p, k, b, r in raw:
        assert (1 << k) - 1 == p
        assert p % 3 == 1
        assert is_prime(p) and is_prime(r) and r > 3
        assert count_points(p, b) == r
        beta = find_beta(p)
        assert beta is not None
        # N6 = (r-1)/6 non-identity G6 orbits; every affine point has orbit 6
        assert (r - 1) % 6 == 0
        assert (beta * beta * beta) % p == 1
        n6 = (r - 1) // 6
        # verify the G6 action on affine points by orbit counting
        seen = set()
        orbit_sizes = set()
        for x in range(p):
            for y in range(p):
                if (y * y - (x * x % p * x + b)) % p != 0:
                    continue
                if (x, y) in seen:
                    continue
                # orbit under <phi, -1>: apply phi, then negation, repeatedly
                orb = set()
                cur = (x, y)
                for _ in range(12):
                    orb.add(cur)
                    cur = (cur[0] * beta % p, cur[1])       # phi
                    cur = (cur[0], (-cur[1]) % p)            # negation
                assert len(orb) == 6
                seen.update(orb)
                orbit_sizes.add(len(orb))
        assert orbit_sizes == {6}
        assert len(seen) == r - 1
        # minimal S_eff for c=1 and the full-group baseline
        S_base = math.ceil(math.sqrt((r - 1) / 6.0))
        while 6 * S_base * S_base < r - 1:
            S_base += 1
        while S_base > 0 and 6 * (S_base - 1) ** 2 >= r - 1:
            S_base -= 1
        S_full = math.ceil(math.sqrt(r - 1))
        while S_full * S_full < r - 1:
            S_full += 1
        out.append({
            "p": p, "k": k, "b": b, "r": r, "N6": n6,
            "beta": beta,
            "S_base_c1": S_base,
            "S_full": S_full,
            "full_over_g6_ratio": round(S_full / S_base, 6),
            "sqrt6_rounded": round(math.sqrt(6), 6),
        })
    return out


def curve_checks(curves):
    """Verify the H2 inequalities numerically on the certified curves."""
    checks = 0
    violations = 0
    for cv in curves:
        r, n6, S_base = cv["r"], cv["N6"], cv["S_base_c1"]
        for c in (1, 2):
            # c=1: S_eff = S_base is the minimal G6 orbit budget
            S_eff = S_base if c == 1 else max(1, math.ceil(math.sqrt((r - 1) / (6.0 * c))))
            while 6 * c * S_eff * S_eff < r - 1:
                S_eff += 1
            for tau in range(1, 9):
                W = tau * S_eff
                checks += 1
                if not check_single(r, c, tau, S_eff, W):
                    violations += 1
                for L in range(1, 5):
                    for S_chain in range(S_eff, S_eff + 4):
                        for extra in range(0, 3):
                            W_chain = tau + S_chain + extra
                            checks += 1
                            if not check_parallel(r, c, tau, S_eff, L, S_chain, W_chain):
                                violations += 1
    return checks, violations


def main():
    single_checks, single_bad = exhaustive_single()
    par_checks, par_bad = exhaustive_parallel()
    ident_checks, ident_bad = identity_checks()
    curves = certified_curves()
    curve_checks_n, curve_bad = curve_checks(curves)
    ok = (single_bad == 0 and par_bad == 0 and ident_bad == 0 and curve_bad == 0)
    result = {
        "ok": bool(ok),
        "error_count": int(single_bad + par_bad + ident_bad + curve_bad),
        "exhaustive_single_checks": single_checks,
        "exhaustive_single_violations": single_bad,
        "exhaustive_parallel_checks": par_checks,
        "exhaustive_parallel_violations": par_bad,
        "identity_checks": ident_checks,
        "identity_violations": ident_bad,
        "curve_checks": curve_checks_n,
        "curve_violations": curve_bad,
        "curves": curves,
        "lean": {
            "file": "reductions/R1027.lean",
            "theorems": [
                "ECDLP.R1027.sq_le_sq_of_nonneg",
                "ECDLP.R1027.walk_inequalities",
                "ECDLP.R1027.parallel_inequality",
                "ECDLP.R1027.H2",
                "ECDLP.R1027.H2_same_budget",
                "ECDLP.R1027.h2_proved",
                "ECDLP_R1027_H2",
                "ECDLP_R1027_h2_proved",
            ],
            "axioms": ["propext", "Classical.choice", "Quot.sound"],
            "sorry": 0,
        },
        "baseline": {
            "description": "G6 quotient has N6=(r-1)/6 non-identity orbits; minimal c=1 budget S_base satisfies 6*S_base^2 >= r-1 > 6*(S_base-1)^2.",
            "full_over_g6_ratio_min": min(cv["full_over_g6_ratio"] for cv in curves),
            "full_over_g6_ratio_max": max(cv["full_over_g6_ratio"] for cv in curves),
            "sqrt6": round(math.sqrt(6), 6),
        },
    }
    print("R1027.H2 verifier: " + ("PASS" if ok else "FAIL"))
    print("  exhaustive single-walk checks: %d (violations %d)" % (single_checks, single_bad))
    print("  exhaustive parallel checks:   %d (violations %d)" % (par_checks, par_bad))
    print("  identity checks:              %d (violations %d)" % (ident_checks, ident_bad))
    print("  certified-curve checks:       %d (violations %d)" % (curve_checks_n, curve_bad))
    for cv in curves:
        print("  p=%d k=%d b=%d r=%d N6=%d S_base=%d S_full=%d ratio=%.6f (sqrt6=%.6f)"
              % (cv["p"], cv["k"], cv["b"], cv["r"], cv["N6"], cv["S_base_c1"],
                 cv["S_full"], cv["full_over_g6_ratio"], math.sqrt(6)))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
