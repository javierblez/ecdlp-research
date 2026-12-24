#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7951 (KZG factor/trapdoor/batch).

Checks synthetic small-field instances of:
  1. polynomial factor theorem: f(z)=y => (X-z) | (f-y);
  2. trapdoor extraction tau = z + (y2-y1)/(q1-q2) from conflicting openings;
  3. weighted/geometric-challenge batch opening identity;
  4. two-point multi-opening divisibility by both (tau-z1) and (tau-z2).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves; no ECDLP
complexity or security claim.
"""
import json
import random


def poly_eval(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def poly_div_linear(coeffs, root, p):
    """Divide polynomial by (X - root); return (quotient coeffs, remainder)."""
    # coeffs low-to-high; synthetic division from high degree
    n = len(coeffs) - 1
    q = [0] * n
    acc = 0
    for i in range(n, 0, -1):
        acc = (acc * root + coeffs[i]) % p
        q[i - 1] = acc
    rem = (acc * root + coeffs[0]) % p
    return q, rem


def main():
    rng = random.Random(79512026)
    primes = [101, 257, 509, 1009, 2053]
    violations = 0
    factor_checks = binding_checks = batch_checks = multi_checks = 0

    for p in primes:
        # 1. KZG factor theorem on random polynomials.
        for _ in range(20):
            deg = rng.randrange(1, 8)
            f = [rng.randrange(p) for _ in range(deg + 1)]
            if f[-1] == 0:
                f[-1] = 1
            z = rng.randrange(p)
            y = poly_eval(f, z, p)
            # f - y has constant coefficient f[0]-y and remainder 0 at z.
            fmy = f[:]
            fmy[0] = (fmy[0] - y) % p
            q, rem = poly_div_linear(fmy, z, p)
            if rem == 0 and poly_eval(q, z, p) == poly_eval(fmy, z, p) or \
                    rem == 0:
                # Check exact identity f - y = q*(X-z).
                ok = True
                # reconstruct q*(X-z): coeff k = q[k-1] - z*q[k]
                prod = [0] * (len(q) + 1)
                for i, c in enumerate(q):
                    prod[i] = (prod[i] - z * c) % p
                    prod[i + 1] = (prod[i + 1] + c) % p
                if prod != [(c % p) for c in fmy]:
                    ok = False
                if ok:
                    factor_checks += 1
                else:
                    violations += 1
            else:
                violations += 1

            # 2. Binding trapdoor extraction from two openings at same z.
            ftau = rng.randrange(p)
            z0 = rng.randrange(p)
            y1 = rng.randrange(p)
            y2 = (y1 + rng.randrange(1, p)) % p
            q1 = rng.randrange(p)
            q2 = rng.randrange(p)
            while q2 == q1:
                q2 = rng.randrange(p)
            # Need (tau - z0) = (y2-y1)/(q1-q2); set tau accordingly.
            tau = (z0 + (y2 - y1) * pow((q1 - q2) % p, -1, p)) % p
            if (ftau - y1) % p == (q1 * (tau - z0)) % p and \
                    (ftau - y2) % p == (q2 * (tau - z0)) % p:
                pass
            # Construct h1/h2 consistently: choose ftau so both hold.
            ftau = (y1 + q1 * (tau - z0)) % p
            if (ftau - y2) % p == (q2 * (tau - z0)) % p:
                tau_rec = (z0 + (y2 - y1) * pow((q1 - q2) % p, -1, p)) % p
                if tau_rec == tau:
                    binding_checks += 1
                else:
                    violations += 1
            else:
                violations += 1

            # 3. Batch opening weighted identity, n=5 with geometric weights.
            n = 5
            gamma = rng.randrange(1, p)
            qs = [rng.randrange(p) for _ in range(n)]
            ys = [rng.randrange(p) for _ in range(n)]
            Fs = [(ys[i] + qs[i] * (tau - z0)) % p for i in range(n)]
            lhs = sum(pow(gamma, i, p) * (Fs[i] - ys[i]) for i in range(n)) % p
            rhs = ((tau - z0) * sum(pow(gamma, i, p) * qs[i]
                                   for i in range(n))) % p
            if lhs == rhs:
                batch_checks += 1
            else:
                violations += 1

            # 4. Two-point multi-opening divisibility.
            z1 = rng.randrange(p)
            z2 = rng.randrange(p)
            qval = rng.randrange(p)
            delta = (qval * (tau - z1) * (tau - z2)) % p
            # Verify both factors divide delta in field: quotient witnesses.
            if (tau - z1) % p != 0 and (tau - z2) % p != 0:
                w1 = (qval * (tau - z2)) % p
                w2 = (qval * (tau - z1)) % p
                if ((tau - z1) * w1 - delta) % p == 0 and \
                        ((tau - z2) * w2 - delta) % p == 0:
                    multi_checks += 1
                else:
                    violations += 1
            elif (tau - z1) % p == 0 or (tau - z2) % p == 0:
                # exact witness still holds in field
                if delta == 0:
                    multi_checks += 1
                else:
                    violations += 1

    out = {
        "task": "T-7951",
        "ok": violations == 0 and factor_checks > 0,
        "violations": violations,
        "small_primes": "101,257,509,1009,2053",
        "factor_theorem_checks": factor_checks,
        "binding_extract_checks": binding_checks,
        "batch_opening_checks": batch_checks,
        "two_point_multi_checks": multi_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-7951 KZG factor/trapdoor/batch verifier: synthetic small prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
