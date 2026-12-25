#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8589 (ECDLP.R376.H2):
S_3 anharmonic cross-ratio j-invariance and quadratic-twist order pairs.

For p in {1009, 2029}, over deterministic lambda values (small primes
2,3,5,7,11,13,17,19,23,29 plus -1, 1/2, and a root of lambda^2-lambda+1):
  - computes all 6 cross-ratios
    {lambda, 1-lambda, 1/lambda, 1/(1-lambda), (lambda-1)/lambda, lambda/(lambda-1)};
  - verifies all 6 yield identical Legendre j-invariant
    256*(mu^2-mu+1)^3/(mu^2*(mu-1)^2) mod p;
  - computes exact group orders |E_mu(F_p)| via Legendre sums; confirms for
    every mu that |E_mu| is either N=|E_lambda| or the quadratic-twist order
    2*p+2-N;
  - verifies the cleared identities P(1-lambda)=P(lambda), Q(1-lambda)=Q(lambda)
    at every lambda.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental finite check
only; no ECDLP complexity or security claim.
"""
import json
import time

PRIMES = (1009, 2029)
SMALL_LAMBDAS = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)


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


def legendre_table(p):
    leg = [-1] * p
    leg[0] = 0
    for i in range(1, (p + 1) // 2):
        leg[(i * i) % p] = 1
    return leg


def eval_poly(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def j_legendre(mu, p):
    P = (mu * mu - mu + 1) % p
    Q = (mu * mu * (mu - 1) * (mu - 1)) % p
    return (256 * pow(P, 3, p) % p) * pow(Q, -1, p) % p


def curve_order_legendre(mu, p, leg):
    # y^2 = x(x-1)(x-mu) = x^3 - (1+mu)x^2 + mu*x
    coeffs = [0, mu % p, (-(1 + mu)) % p, 1]
    s = 0
    for x in range(p):
        s += leg[eval_poly(coeffs, x, p)]
    return p + 1 + s


def six_cross_ratios(lam, p):
    inv_lam = pow(lam, -1, p)
    inv_1mlam = pow((1 - lam) % p, -1, p)
    inv_lm1 = pow((lam - 1) % p, -1, p)
    return [
        lam % p,
        (1 - lam) % p,
        inv_lam,
        inv_1mlam,
        (lam - 1) % p * inv_lam % p,
        lam % p * inv_lm1 % p,
    ]


def find_root_phi6(p):
    # smallest lambda with lambda^2 - lambda + 1 = 0 mod p
    for lam in range(2, p):
        if (lam * lam - lam + 1) % p == 0:
            return lam
    raise RuntimeError("no root of lambda^2-lambda+1")


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8589",
        "theorem": "ECDLP.R376.H2",
        "no_security_claim": True,
    }
    total_lambda_values = 0
    total_cross_cases = 0
    total_j_invariance_ok = 0
    total_twist_order_ok = 0
    total_pq_identity_ok = 0
    total_distinct_orbits = 0

    for p in PRIMES:
        p_ok = is_prime(p) and p % 12 == 1
        if not p_ok:
            violations += 1
        leg = legendre_table(p)
        phi6_root = find_root_phi6(p)
        inv2 = (p + 1) // 2
        lambdas = list(SMALL_LAMBDAS) + [p - 1, inv2, phi6_root]
        # deduprise preserving order
        seen_lam = set()
        uniq_lambdas = []
        for lam in lambdas:
            lam %= p
            if lam not in seen_lam:
                seen_lam.add(lam)
                uniq_lambdas.append(lam)
        lambdas = uniq_lambdas

        prime_lambda_values = 0
        prime_cross_cases = 0
        prime_j_ok = 0
        prime_twist_ok = 0
        prime_pq_ok = 0
        prime_distinct_orbits = 0
        prime_order_counts_equal = 0
        prime_order_counts_twist = 0

        for lam in lambdas:
            if lam in (0, 1):
                violations += 1
                continue
            prime_lambda_values += 1
            total_lambda_values += 1

            # P/Q symmetry identities: P(1-lam)=P(lam), Q(1-lam)=Q(lam)
            def Pof(z):
                return pow((z * z - z + 1) % p, 3, p)

            def Qof(z):
                return (z * z * (z - 1) * (z - 1)) % p

            if Pof((1 - lam) % p) == Pof(lam) and Qof((1 - lam) % p) == Qof(lam):
                prime_pq_ok += 1
                total_pq_identity_ok += 1
            else:
                violations += 1

            mus = six_cross_ratios(lam, p)
            if len(set(mus)) > 1:
                prime_distinct_orbits += 1
                total_distinct_orbits += 1
            j0 = j_legendre(lam, p)
            N = curve_order_legendre(lam, p, leg)
            twist_N = 2 * p + 2 - N
            for mu in mus:
                prime_cross_cases += 1
                total_cross_cases += 1
                if mu in (0, 1):
                    violations += 1
                    continue
                if j_legendre(mu, p) == j0:
                    prime_j_ok += 1
                    total_j_invariance_ok += 1
                else:
                    violations += 1
                Nmu = curve_order_legendre(mu, p, leg)
                if Nmu == N or Nmu == twist_N:
                    prime_twist_ok += 1
                    total_twist_order_ok += 1
                    if Nmu == N:
                        prime_order_counts_equal += 1
                    else:
                        prime_order_counts_twist += 1
                else:
                    violations += 1

        prefix = f"p{p}"
        out[f"{prefix}_prime_p1mod12_ok"] = p_ok
        out[f"{prefix}_phi6_root"] = phi6_root
        out[f"{prefix}_lambda_values"] = prime_lambda_values
        out[f"{prefix}_cross_cases"] = prime_cross_cases
        out[f"{prefix}_pq_identity_ok"] = prime_pq_ok
        out[f"{prefix}_j_invariance_ok"] = prime_j_ok
        out[f"{prefix}_twist_order_ok"] = prime_twist_ok
        out[f"{prefix}_order_equal_count"] = prime_order_counts_equal
        out[f"{prefix}_order_twist_count"] = prime_order_counts_twist
        out[f"{prefix}_nontrivial_orbits"] = prime_distinct_orbits

        if not (
            p_ok
            and prime_lambda_values == len(lambdas)
            and prime_pq_ok == prime_lambda_values
            and prime_j_ok == prime_cross_cases
            and prime_twist_ok == prime_cross_cases
        ):
            violations += 1

    elapsed = time.perf_counter() - t0
    out["total_lambda_values"] = total_lambda_values
    out["total_cross_cases"] = total_cross_cases
    out["total_pq_identity_ok"] = total_pq_identity_ok
    out["total_j_invariance_ok"] = total_j_invariance_ok
    out["total_twist_order_ok"] = total_twist_order_ok
    out["total_nontrivial_orbits"] = total_distinct_orbits
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_lambda_values >= 20
        and total_pq_identity_ok == total_lambda_values
        and total_j_invariance_ok == total_cross_cases
        and total_twist_order_ok == total_cross_cases
    )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"Completed T-8589 verification in {elapsed:.3f}s")
    print(
        f"lambda_values={total_lambda_values}, cross_cases={total_cross_cases}, "
        f"j_ok={total_j_invariance_ok}, twist_order_ok={total_twist_order_ok}, "
        f"violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
