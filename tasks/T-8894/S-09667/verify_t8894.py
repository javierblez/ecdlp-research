#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8894 (ECDLP.R415J0.H3):
CM beta-equivariance/invariance of phi_2, psi_3, f_4, psi_5, phi_3 and
quartic t = x^3 factor reduction of psi_5 on j = 0 curves y^2 = x^3 + b.

For 10 explicit primes p = 1 (mod 3) with b = 1
(p = 1201, 2011, 2131, 2161, 2791, 3541, 3931, 4021, 4801, 5641):
  - finds beta in F_p with beta^2 + beta + 1 = 0 (beta != 1, order 3);
  - finds all F_p roots of psi_3 = 3x(x^3 + 4b) and psi_5 = 32 f^2 f_4 -
    psi_3^3, and verifies exact beta-orbit closure: beta*x is a root
    whenever x is a root (and beta*0 = 0);
  - factors psi_5(x) through the quartic Q(t) = 5t^4 + 380b t^3 -
    240b^2 t^2 - 1600b^3 t - 256b^4 at t = x^3: finds all F_p roots t of
    Q by exact scanning, generates its cube-root preimages via a direct
    x -> x^3 preimage table, and verifies the generated set equals the
    direct F_p root set of psi_5(x);
  - on 20 seeded random x per prime, verifies mod-p the equivariance
    phi_2(beta x)=beta phi_2(x), psi_3(beta x)=beta psi_3(x), and
    invariance of f, f_4, psi_5, phi_3.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

PRIMES = (1201, 2011, 2131, 2161, 2791, 3541, 3931, 4021, 4801, 5641)
B_COEF = 1
SEED = 8894
RANDOM_TRIALS = 20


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


def eval_poly(coeffs, x, p):
    v = 0
    for c in reversed(coeffs):
        v = (v * x + c) % p
    return v


def find_beta(p):
    for x in range(2, p):
        if (x * x + x + 1) % p == 0:
            return x
    return None


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8894",
        "theorem": "ECDLP.R415J0.H3",
        "seed": SEED,
        "b": B_COEF,
        "primes_total": len(PRIMES),
        "random_trials_per_prime": RANDOM_TRIALS,
        "psi3_roots_total": 0,
        "psi3_beta_orbit_closed_ok": 0,
        "psi5_roots_total": 0,
        "psi5_beta_orbit_closed_ok": 0,
        "psi5_quartic_t_roots_total": 0,
        "psi5_quartic_generated_roots_total": 0,
        "psi5_quartic_matches_direct_ok": 0,
        "random_trials_total": 0,
        "phi2_equivariance_ok": 0,
        "psi3_equivariance_ok": 0,
        "f_invariance_ok": 0,
        "f4_invariance_ok": 0,
        "psi5_invariance_ok": 0,
        "phi3_invariance_ok": 0,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| p | beta | #psi3 (closed) | #psi5 (closed) | #Q(t) roots | "
        "quartic match | random equiv/inv |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---:|---:|---|---:|", file=sys.stderr)

    for idx, p in enumerate(PRIMES):
        b = B_COEF
        p_ok = is_prime(p) and p % 3 == 1
        beta = find_beta(p)
        beta_ok = (beta is not None and (beta * beta + beta + 1) % p == 0
                   and beta != 1 and pow(beta, 3, p) == 1)
        if not (p_ok and beta_ok):
            violations += 1

        def fval(x):
            return (x * x % p * x + b) % p

        def f4val(x):
            return (pow(x, 6, p) + 20 * b * pow(x, 3, p) - 8 * b * b) % p

        def psi3val(x):
            return 3 * x * (x * x % p * x + 4 * b) % p

        def phi2val(x):
            return x * (x * x % p * x - 8 * b) % p

        def phi3val(x):
            xv = x
            p3 = psi3val(xv)
            return (xv * p3 % p * p3 - 8 * fval(xv) % p * f4val(xv)) % p

        def psi5val(x):
            fx = fval(x)
            return (32 * fx % p * fx % p * f4val(x) - pow(psi3val(x), 3, p)) % p

        def quartic_t(t):
            return (5 * pow(t, 4, p) + 380 * b * pow(t, 3, p)
                    - 240 * b * b * pow(t, 2, p)
                    - 1600 * b ** 3 * t - 256 * b ** 4) % p

        psi3_roots = [x for x in range(p) if psi3val(x) == 0]
        psi5_roots = [x for x in range(p) if psi5val(x) == 0]
        psi3_set = set(psi3_roots)
        psi5_set = set(psi5_roots)
        out["psi3_roots_total"] += len(psi3_roots)
        out["psi5_roots_total"] += len(psi5_roots)

        psi3_closed = sum(
            1 for x in psi3_roots if (beta * x) % p in psi3_set
        )
        psi5_closed = sum(
            1 for x in psi5_roots if (beta * x) % p in psi5_set
        )
        out["psi3_beta_orbit_closed_ok"] += psi3_closed
        out["psi5_beta_orbit_closed_ok"] += psi5_closed
        if psi3_closed != len(psi3_roots):
            violations += 1
        if psi5_closed != len(psi5_roots):
            violations += 1

        # Solve psi_5 via quartic Q(t) in t = x^3.
        t_roots = [t for t in range(p) if quartic_t(t) == 0]
        cube_map = {}
        for x in range(p):
            cube = x * x % p * x % p
            cube_map.setdefault(cube, []).append(x)
        generated = []
        for t in t_roots:
            generated.extend(cube_map.get(t, []))
        generated_set = set(generated)
        generated_closed = all(
            (beta * x) % p in generated_set for x in generated
        )
        quartic_match = (
            generated_set == psi5_set and generated_closed
            and len(generated) == len(generated_set)
        )
        if quartic_match:
            out["psi5_quartic_matches_direct_ok"] += 1
        else:
            violations += 1
        out["psi5_quartic_t_roots_total"] += len(t_roots)
        out["psi5_quartic_generated_roots_total"] += len(generated)

        # Random equivariance / invariance checks.
        rng = random.Random(SEED * 1000 + p)
        eq_phi2 = eq_psi3 = inv_f = inv_f4 = inv_psi5 = inv_phi3 = 0
        trials = 0
        for _ in range(RANDOM_TRIALS):
            x = rng.randrange(p)
            trials += 1
            bx = beta * x % p
            if phi2val(bx) == beta * phi2val(x) % p:
                eq_phi2 += 1
                out["phi2_equivariance_ok"] += 1
            else:
                violations += 1
            if psi3val(bx) == beta * psi3val(x) % p:
                eq_psi3 += 1
                out["psi3_equivariance_ok"] += 1
            else:
                violations += 1
            if fval(bx) == fval(x):
                inv_f += 1
                out["f_invariance_ok"] += 1
            else:
                violations += 1
            if f4val(bx) == f4val(x):
                inv_f4 += 1
                out["f4_invariance_ok"] += 1
            else:
                violations += 1
            if psi5val(bx) == psi5val(x):
                inv_psi5 += 1
                out["psi5_invariance_ok"] += 1
            else:
                violations += 1
            if phi3val(bx) == phi3val(x):
                inv_phi3 += 1
                out["phi3_invariance_ok"] += 1
            else:
                violations += 1
        out["random_trials_total"] += trials
        out.update({
            f"p{idx}": p,
            f"p{idx}_beta": beta,
            f"p{idx}_prime_mod3_ok": p_ok,
            f"p{idx}_beta_order3_ok": beta_ok,
            f"p{idx}_psi3_roots": len(psi3_roots),
            f"p{idx}_psi3_beta_closed": psi3_closed,
            f"p{idx}_psi3_beta_closed_ok": psi3_closed == len(psi3_roots),
            f"p{idx}_psi5_roots": len(psi5_roots),
            f"p{idx}_psi5_beta_closed": psi5_closed,
            f"p{idx}_psi5_beta_closed_ok": psi5_closed == len(psi5_roots),
            f"p{idx}_quartic_t_roots": len(t_roots),
            f"p{idx}_quartic_generated_roots": len(generated),
            f"p{idx}_quartic_matches_direct_ok": quartic_match,
            f"p{idx}_random_trials": trials,
            f"p{idx}_equiv_inv_ok": all(
                z == trials for z in (eq_phi2, eq_psi3, inv_f, inv_f4,
                                      inv_psi5, inv_phi3)
            ),
        })
        print(
            f"| {p} | {beta} | {psi3_closed}/{len(psi3_roots)} | "
            f"{psi5_closed}/{len(psi5_roots)} | {len(t_roots)} | "
            f"{quartic_match} | "
            f"{eq_phi2}/{eq_psi3}/{inv_f}/{inv_f4}/{inv_psi5}/{inv_phi3} "
            f"of {trials} |",
            file=sys.stderr,
        )

    expected_random = len(PRIMES) * RANDOM_TRIALS
    supported = (
        violations == 0
        and out["random_trials_total"] == expected_random
        and all(out[k] == expected_random for k in (
            "phi2_equivariance_ok", "psi3_equivariance_ok",
            "f_invariance_ok", "f4_invariance_ok",
            "psi5_invariance_ok", "phi3_invariance_ok",
        ))
        and out["psi3_beta_orbit_closed_ok"] == out["psi3_roots_total"]
        and out["psi5_beta_orbit_closed_ok"] == out["psi5_roots_total"]
        and out["psi5_quartic_matches_direct_ok"] == len(PRIMES)
        and out["psi5_roots_total"] == 120
        and out["psi5_quartic_t_roots_total"] == 40
        and out["psi5_quartic_generated_roots_total"] == 120
    )
    out.update({
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8894 verification in {elapsed:.3f}s; "
        f"psi3 closed {out['psi3_beta_orbit_closed_ok']}/"
        f"{out['psi3_roots_total']}, psi5 closed "
        f"{out['psi5_beta_orbit_closed_ok']}/{out['psi5_roots_total']}, "
        f"quartic matches {out['psi5_quartic_matches_direct_ok']}/"
        f"{len(PRIMES)}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
