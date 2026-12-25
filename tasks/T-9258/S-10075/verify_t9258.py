#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9258 (ECDLP.R401.H3):
X_0(3) Fricke involution and Hessian H_d specialization over F_1000003.

For 50 deterministic Hessian parameters d with d^3 != 1 mod p
(p = 1000003), checks:
  - tau = 27/(d^3 - 1), j(H_d) = 27*d^3*(d^3+8)^3/(d^3-1)^3;
  - j1(tau) = j(H_d) where j1(tau)=(tau+27)(tau+3)^3/tau;
  - Phi_3(j(H_d), j2(tau)) = 0 mod p where
    j2(tau)=(tau+27)(tau+243)^3/tau^3;
  - Fricke swaps j1(729/tau)=j2(tau) and j2(729/tau)=j1(tau).

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import sys
import time

SEED = 9258
P_MOD = 1000003
N_VALUES = 50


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


def phi3_mod(x, y, p):
    return (
        pow(x, 4, p) + pow(y, 4, p) - pow(x, 3, p) * pow(y, 3, p) +
        2232 * (pow(x, 3, p) * (y * y % p) +
                (x * x % p) * pow(y, 3, p)) -
        1069956 * (pow(x, 3, p) * y + x * pow(y, 3, p)) +
        36864000 * (pow(x, 3, p) + pow(y, 3, p)) +
        2587918086 * (x * x % p) * (y * y % p) +
        8900222976000 * ((x * x % p) * y + x * (y * y % p)) +
        452984832000000 * (x * x + y * y) -
        770845966336000000 * x * y +
        1855425871872000000000 * (x + y)
    ) % p


def j1_mod(tau, p):
    if tau % p == 0:
        return None
    num = (tau + 27) % p * pow((tau + 3) % p, 3, p) % p
    return num * pow(tau % p, -1, p) % p


def j2_mod(tau, p):
    if tau % p == 0:
        return None
    num = (tau + 27) % p * pow((tau + 243) % p, 3, p) % p
    return num * pow(pow(tau, 3, p), -1, p) % p


def main():
    t0 = time.perf_counter()
    p = P_MOD
    violations = 0
    prime_ok = is_prime_trial(p)
    if not prime_ok:
        violations += 1

    d_values = []
    d = 2
    while len(d_values) < N_VALUES and d < 1000:
        d3 = pow(d, 3, p)
        if d3 != 1:
            d_values.append(d)
        d += 1
    domain_ok = (len(d_values) == N_VALUES and
                 all(pow(dv, 3, p) != 1 for dv in d_values))
    if not domain_ok:
        violations += 1

    phi3_ok = 0
    j1_specialization_ok = 0
    swap_j1_j2_ok = 0
    swap_j2_j1_ok = 0
    for dv in d_values:
        d3 = pow(dv, 3, p)
        s = (d3 - 1) % p
        tau = 27 * pow(s, -1, p) % p
        jh = (27 * d3 % p) * pow((d3 + 8) % p, 3, p) % p
        jh = jh * pow(pow(s, 3, p), -1, p) % p

        if j1_mod(tau, p) == jh:
            j1_specialization_ok += 1
        else:
            violations += 1

        j2v = j2_mod(tau, p)
        if j2v is not None and phi3_mod(jh, j2v, p) == 0:
            phi3_ok += 1
        else:
            violations += 1

        tau_img = 729 * pow(tau, -1, p) % p
        if tau_img == 0:
            violations += 1
            continue
        if j1_mod(tau_img, p) == j2v:
            swap_j1_j2_ok += 1
        else:
            violations += 1
        if j2_mod(tau_img, p) == j1_mod(tau, p):
            swap_j2_j1_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and prime_ok
        and domain_ok
        and phi3_ok == N_VALUES
        and j1_specialization_ok == N_VALUES
        and swap_j1_j2_ok == N_VALUES
        and swap_j2_j1_ok == N_VALUES
    )
    out = {
        "task_id": "T-9258",
        "seed": SEED,
        "p": p,
        "prime_ok": prime_ok,
        "values_checked": N_VALUES,
        "d_values": ",".join(str(v) for v in d_values),
        "domain_d3_neq_1_ok": domain_ok,
        "hessian_j1_specialization_ok": j1_specialization_ok,
        "phi3_vanishing_ok": phi3_ok,
        "fricke_swap_j1_to_j2_ok": swap_j1_j2_ok,
        "fricke_swap_j2_to_j1_ok": swap_j2_j1_ok,
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9258 in {elapsed:.3f}s; p={p}, values={N_VALUES}, "
        f"phi3={phi3_ok}/{N_VALUES}, j1spec={j1_specialization_ok}/{N_VALUES}, "
        f"swaps={swap_j1_j2_ok}/{swap_j2_j1_ok} of {N_VALUES}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
