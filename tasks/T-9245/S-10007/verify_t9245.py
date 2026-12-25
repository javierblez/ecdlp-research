#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9245 (ECDLP.R400.H3):
X_0(2) Fricke involution and Legendre j-invariant specialization.

Over F_p with p = 1000003, for 50 deterministic values t in {2,...,51}
(excluded {0, +-1}) checks:
  - Landen 2-isogeny pair (E_{t^2}, E_{4t/(1+t)^2}) satisfies the
    classical modular polynomial Phi_2(j(t^2), j(4t/(1+t)^2)) = 0 mod p;
  - Fricke swap for j1(tau)=(tau+256)^3/tau^2,
    j2(tau)=(tau+16)^3/tau under tau -> 4096/tau:
    j1(4096/tau)=j2(tau) and j2(4096/tau)=j1(tau);
  - homogeneous Fricke identities and Legendre specialization
    tau = -256*lam*(1-lam) giving j1(tau)=j(lam), plus the two
    specialization polynomial identities.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import sys
import time

SEED = 9245
P_MOD = 1000003
T_VALUES = tuple(range(2, 52))  # 50 values, none of 0, 1, -1 mod p
N_VALUES = len(T_VALUES)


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


def j_legendre(lam, p):
    num = 256 * pow((lam * lam - lam + 1) % p, 3, p) % p
    den = (lam * lam % p) * pow((1 - lam) % p, 2, p) % p
    return num * pow(den, -1, p) % p


def phi2_mod(x, y, p):
    return (
        pow(x, 3, p) + pow(y, 3, p) -
        (x * x % p) * (y * y % p) +
        1488 * x * y % p * ((x + y) % p) -
        162000 * ((x * x + y * y) % p) +
        40773375 * x * y +
        8748000000 * (x + y) -
        157464000000000
    ) % p


def j1_fricke(tau, p):
    if tau % p == 0:
        return None
    return pow((tau + 256) % p, 3, p) * pow(tau * tau % p, -1, p) % p


def j2_fricke(tau, p):
    if tau % p == 0:
        return None
    return pow((tau + 16) % p, 3, p) * pow(tau, -1, p) % p


def main():
    t0 = time.perf_counter()
    p = P_MOD
    violations = 0
    prime_ok = is_prime_trial(p)
    if not prime_ok:
        violations += 1

    domain_ok = all((t % p) not in (0, 1, p - 1) for t in T_VALUES)
    if not domain_ok:
        violations += 1

    phi2_ok = 0
    distinct_j_pairs = 0
    swap1_ok = 0
    swap2_ok = 0
    homog1_ok = 0
    homog2_ok = 0
    spec_cube_ok = 0
    spec_sq_ok = 0
    spec_j1_ok = 0

    for t in T_VALUES:
        tm = t % p
        lam1 = tm * tm % p
        denom = pow((1 + tm) % p, 2, p)
        lam2 = 4 * tm % p * pow(denom, -1, p) % p
        x = j_legendre(lam1, p)
        y = j_legendre(lam2, p)
        if phi2_mod(x, y, p) == 0:
            phi2_ok += 1
        else:
            violations += 1
        if x != y:
            distinct_j_pairs += 1

        # Fricke swap tau -> 4096/tau.
        tau = tm
        tau_img = 4096 * pow(tau, -1, p) % p
        a = j1_fricke(tau_img, p)
        b = j2_fricke(tau, p)
        c = j2_fricke(tau_img, p)
        d = j1_fricke(tau, p)
        if a == b:
            swap1_ok += 1
        else:
            violations += 1
        if c == d:
            swap2_ok += 1
        else:
            violations += 1

        # Homogeneous Fricke identities at (u,v)=(t,1).
        u = tm
        v = 1
        if pow((4096 * v + 16 * u) % p, 3, p) == \
                4096 * pow((u + 256 * v) % p, 3, p) % p:
            homog1_ok += 1
        else:
            violations += 1
        if pow((4096 * v + 256 * u) % p, 3, p) == \
                (4096 * 4096 % p) * pow((u + 16 * v) % p, 3, p) % p:
            homog2_ok += 1
        else:
            violations += 1

        # Legendre specialization tau = -256*lam*(1-lam).
        lam = tm
        tau_spec = (-256 * lam * (1 - lam)) % p
        lhs_cube = pow((tau_spec + 256) % p, 3, p)
        rhs_cube = pow(256, 3, p) * pow((lam * lam - lam + 1) % p, 3, p) % p
        if lhs_cube == rhs_cube:
            spec_cube_ok += 1
        else:
            violations += 1
        lhs_sq = tau_spec * tau_spec % p
        rhs_sq = pow(256, 2, p) * (lam * lam % p) * pow((1 - lam) % p, 2, p) % p
        if lhs_sq == rhs_sq:
            spec_sq_ok += 1
        else:
            violations += 1
        if j1_fricke(tau_spec, p) == j_legendre(lam, p):
            spec_j1_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and prime_ok and domain_ok
        and phi2_ok == N_VALUES
        and swap1_ok == N_VALUES
        and swap2_ok == N_VALUES
        and homog1_ok == N_VALUES
        and homog2_ok == N_VALUES
        and spec_cube_ok == N_VALUES
        and spec_sq_ok == N_VALUES
        and spec_j1_ok == N_VALUES
    )
    out = {
        "task_id": "T-9245",
        "seed": SEED,
        "p": p,
        "prime_ok": prime_ok,
        "values_checked": N_VALUES,
        "t_min": T_VALUES[0],
        "t_max": T_VALUES[-1],
        "domain_excludes_0_pm1_ok": domain_ok,
        "landen_phi2_zero_ok": phi2_ok,
        "landen_distinct_j_count": distinct_j_pairs,
        "fricke_swap_j1_to_j2_ok": swap1_ok,
        "fricke_swap_j2_to_j1_ok": swap2_ok,
        "homogeneous_identity1_ok": homog1_ok,
        "homogeneous_identity2_ok": homog2_ok,
        "legendre_spec_cube_identity_ok": spec_cube_ok,
        "legendre_spec_sq_identity_ok": spec_sq_ok,
        "legendre_spec_j1_eq_j_ok": spec_j1_ok,
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9245 in {elapsed:.3f}s; p={p}, values={N_VALUES}, "
        f"phi2={phi2_ok}/{N_VALUES}, swaps={swap1_ok}/{swap2_ok} of "
        f"{N_VALUES}, homog={homog1_ok}/{homog2_ok}, "
        f"spec={spec_cube_ok}/{spec_sq_ok}/{spec_j1_ok}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
