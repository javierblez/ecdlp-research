#!/usr/bin/env python3
"""
T-9458 (`ECDLP.R1073.H3`): Companion deterministic verifier for Jacobi quartic
neutral-element identity (0, 1), inverse law, commutativity, negation homomorphism,
order-2 point (0, -1), and unified addition closure across 5 prime-field curves.

Pure-stdlib, deterministic (SEED=9458), flat timing-free ECDLP_RESULT_JSON.
"""

import json
import random
import sys
import time

SEED = 9458


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def jq_on_curve(P, a: int, p: int) -> bool:
    u, v = P
    u2 = (u * u) % p
    return (v * v - (u2 * u2 + 2 * a * u2 + 1)) % p == 0


def jq_add(P1, P2, a: int, p: int):
    u1, v1 = P1
    u2, v2 = P2
    u1_2 = (u1 * u1) % p
    u2_2 = (u2 * u2) % p
    prod = (u1_2 * u2_2) % p
    den = (1 - prod) % p
    if den == 0:
        return None
    inv_d = pow(den, -1, p)
    u3 = ((u1 * v2 + u2 * v1) * inv_d) % p
    num_v = ((1 + prod) * (v1 * v2 + 2 * a * u1 * u2) + 2 * u1 * u2 * (u1_2 + u2_2)) % p
    v3 = (num_v * inv_d * inv_d) % p
    return (u3, v3)


def enumerate_jq_points(a: int, p: int):
    pts = []
    for u in range(p):
        u2 = (u * u) % p
        rhs = (u2 * u2 + 2 * a * u2 + 1) % p
        v = mod_sqrt(rhs, p)
        if v is None:
            continue
        pts.append((u, v))
        if v != 0:
            pts.append((u, (-v) % p))
    return pts


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 5 nonsingular Jacobi quartics v^2 = u^4 + 2*a*u^2 + 1 (a^2 != 1 mod p)
    specs = [
        (101, 2),
        (257, 3),
        (509, 5),
        (1009, 7),
        (2003, 11),
    ]
    identity_checks = 0
    inverse_checks = 0
    order2_checks = 0
    pair_closure_checks = 0

    for p, a in specs:
        assert (a * a - 1) % p != 0
        pts = enumerate_jq_points(a, p)
        assert (0, 1) in pts and (0, p - 1) in pts

        for P in pts:
            u, v = P
            negP = ((-u) % p, v)
            if not jq_on_curve(negP, a, p):
                violations += 1
            # Right and left neutral-element identity (0, 1)
            if jq_add(P, (0, 1), a, p) != P or jq_add((0, 1), P, a, p) != P:
                violations += 1
            else:
                identity_checks += 1
            # Inverse law when 1 - u^4 != 0
            if (1 - pow(u, 4, p)) % p != 0:
                if jq_add(P, negP, a, p) != (0, 1) or jq_add(negP, P, a, p) != (0, 1):
                    violations += 1
                else:
                    inverse_checks += 1
            # Order-2 point (0, -1) action
            if jq_add(P, (0, p - 1), a, p) != ((-u) % p, (-v) % p):
                violations += 1
            else:
                order2_checks += 1

        # Sampled pair closure, commutativity & negation homomorphism
        for _ in range(500):
            P1 = rng.choice(pts)
            P2 = rng.choice(pts)
            S = jq_add(P1, P2, a, p)
            if S is not None:
                if not jq_on_curve(S, a, p):
                    violations += 1
                if jq_add(P2, P1, a, p) != S:
                    violations += 1
                nP1 = ((-P1[0]) % p, P1[1])
                nP2 = ((-P2[0]) % p, P2[1])
                if jq_add(nP1, nP2, a, p) != ((-S[0]) % p, S[1]):
                    violations += 1
                pair_closure_checks += 1

    print("=== T-9458 (`ECDLP.R1073.H3`): Jacobi Quartic Neutral-Element & Group Law Verifier ===")
    print(f"Curves tested: {len(specs)}, identity checks (L+R): {identity_checks}, inverse checks: {inverse_checks}")
    print(f"Order-2 (0,-1) checks: {order2_checks}, defined pair closure/comm/neg checks: {pair_closure_checks}")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9458",
        "seed": SEED,
        "curves_tested": len(specs),
        "identity_checks": identity_checks,
        "inverse_checks": inverse_checks,
        "order2_checks": order2_checks,
        "pair_closure_checks": pair_closure_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
