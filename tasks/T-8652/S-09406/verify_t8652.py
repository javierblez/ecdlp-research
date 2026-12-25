#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8652:
a=0 tripling plus G6 orbits give no ECDLP collisions beyond the 6-orbit.

On two inline prime-order j=0 curves:
  E1: y^2 = x^3 + 11 over F_1009, r=967, P=(1,298);
  E2: y^2 = x^3 + 10 over F_1021, r=1069, P=(1,197),
verify curve membership and unreduced [r]P=O (and [r-1]P=-P) before any
orbit count.  Let phi(x,y)=(beta*x,y) for the smallest primitive cube root
beta of unity in F_p.  For every nonzero scalar n in 1..r-1, compute the
G6 orbit of [n]P and of [3n mod r]P (where G6 = {+-1, +-phi, +-phi^2}),
check every orbit has size 6, and test whether the class map
n |-> canonical G6 representative of [3n]P creates collisions between
distinct G6 classes.  Finally run a G6-orbit rho baseline walk and a
tripling-composed walk X -> [3]X + R_j on 40 seeded targets Q=[k]P per
curve, recovering k and verifying [k_rec]P=Q.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite small-curve
experiment only; no o(sqrt(r)) or cryptographic security claim.
"""
import json
import random
import sys
import time

CURVES = (
    {"name": "e1", "p": 1009, "b": 11, "r": 967, "P": (1, 298)},
    {"name": "e2", "p": 1021, "b": 10, "r": 1069, "P": (1, 197)},
)
WALK_STEPS = 20
RHO_TARGETS = 40
MAX_ATTEMPTS = 100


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


def make_ops(p):
    def add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(k, P):
        if k < 0:
            P = (P[0], (-P[1]) % p)
            k = -k
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = add(R, Q)
            Q = add(Q, Q)
            k >>= 1
        return R

    return add, mul


def find_beta(p, add, mul, r, P):
    beta = None
    for x in range(2, p):
        if (x * x + x + 1) % p == 0 and pow(x, 3, p) == 1 and x != 1:
            beta = x
            break
    if beta is None:
        raise RuntimeError("no primitive cube root of unity")
    phiP = ((beta * P[0]) % p, P[1])
    lam = None
    for n in range(1, r):
        if mul(n, P) == phiP:
            lam = n
            break
    if lam is None:
        raise RuntimeError("no eigenvalue for phi")
    return beta, lam


def analyze_curve(curve):
    p, b, r = curve["p"], curve["b"], curve["r"]
    P = curve["P"]
    name = curve["name"]
    add, mul = make_ops(p)

    p_ok = is_prime(p)
    r_ok = is_prime(r)
    P_on_curve = (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0
    rP = mul(r, P)
    rm1P = mul(r - 1, P)
    negP = (P[0], (-P[1]) % p)
    order_ok = (rP is None and rm1P == negP)

    out = {
        f"{name}_p": p,
        f"{name}_b": b,
        f"{name}_r": r,
        f"{name}_prime_ok": bool(p_ok and r_ok),
        f"{name}_P_on_curve_ok": P_on_curve,
        f"{name}_order_ok": order_ok,
    }
    if not (p_ok and r_ok and P_on_curve and order_ok):
        return out, 1

    beta, lam = find_beta(p, add, mul, r, P)
    beta2 = beta * beta % p
    lam2 = lam * lam % r
    lam_pows = (1, lam, lam2)
    out[f"{name}_beta"] = beta
    out[f"{name}_lambda"] = lam

    def neg(X):
        return None if X is None else (X[0], (-X[1]) % p)

    def phim(X, m):
        if X is None:
            return None
        x, y = X
        if m == 0:
            return (x, y)
        if m == 1:
            return (beta * x % p, y)
        return (beta2 * x % p, y)

    def orbit6(X):
        if X is None:
            return set()
        x, y = X
        pts = set()
        xk = x
        for _ in range(3):
            pts.add((xk, y))
            pts.add((xk, (-y) % p))
            xk = (beta * xk) % p
        return pts

    # Build every nonzero multiple [n]P by repeated addition.
    mult = [None] * r
    cur = None
    orbit_size6_all_ok = True
    for n in range(1, r):
        cur = add(cur, P)
        mult[n] = cur
        if len(orbit6(cur)) != 6:
            orbit_size6_all_ok = False

    # Map n |-> canonical G6 representative of [3n mod r]P, class by class.
    class_of = {}
    grouped = {}
    for n in range(1, r):
        key = min(orbit6(mult[n]))
        class_of[n] = key
        grouped.setdefault(key, []).append(n)

    map_well_defined = True
    class_map = {}
    orbit_3n_size6_ok = True
    for key, ns in grouped.items():
        outs = set()
        for n in ns:
            m3 = (3 * n) % r
            orb = orbit6(mult[m3])
            if len(orb) != 6:
                orbit_3n_size6_ok = False
            outs.add(min(orb))
        if len(outs) != 1:
            map_well_defined = False
        class_map[key] = min(outs)

    out_counts = {}
    for target in class_map.values():
        out_counts[target] = out_counts.get(target, 0) + 1
    extra_collisions = sum(c * (c - 1) // 2 for c in out_counts.values())
    num_classes = len(grouped)
    expected_classes = (r - 1) // 6
    map_bijective = (
        num_classes == expected_classes
        and len(out_counts) == num_classes
        and extra_collisions == 0
    )

    out.update({
        f"{name}_nonzero_scalars": r - 1,
        f"{name}_orbit_size6_all_ok": orbit_size6_all_ok,
        f"{name}_orbit_3n_size6_ok": orbit_3n_size6_ok,
        f"{name}_g6_classes": num_classes,
        f"{name}_map_well_defined_ok": map_well_defined,
        f"{name}_map_bijective_ok": map_bijective,
        f"{name}_extra_class_collisions": extra_collisions,
    })

    def key_x(X):
        x = X[0]
        return min(x, beta * x % p, beta2 * x % p)

    def one_attempt(Q, mode, attempt_seed):
        rng = random.Random(attempt_seed)
        table = []
        for _ in range(WALK_STEPS):
            while True:
                u = rng.randrange(1, r)
                v = rng.randrange(1, r)
                R = add(mul(u, P), mul(v, Q))
                if R is not None:
                    break
            table.append((u, v, R))
        while True:
            a = rng.randrange(1, r)
            bb = rng.randrange(1, r)
            pt = add(mul(a, P), mul(bb, Q))
            if pt is not None:
                break
        entries = {min(orbit6(pt)): (pt, a, bb)}
        for step in range(1, 4 * r):
            idx = key_x(pt) % WALK_STEPS
            u, v, R = table[idx]
            if mode == "baseline":
                pt = add(pt, R)
                a = (a + u) % r
                bb = (bb + v) % r
            else:
                pt = add(add(pt, pt), pt)
                pt = add(pt, R)
                a = (3 * a + u) % r
                bb = (3 * bb + v) % r
            if pt is None:
                return None, step
            key = min(orbit6(pt))
            if key in entries:
                prev_pt, ap, bp = entries[key]
                for m in range(3):
                    pm = phim(prev_pt, m)
                    for s in (1, -1):
                        tgt = pm if s == 1 else neg(pm)
                        if pt == tgt:
                            sm = (s * lam_pows[m]) % r
                            cp = (a - ap * sm) % r
                            ck = (bb - bp * sm) % r
                            if ck == 0:
                                continue
                            k_rec = (-cp * pow(ck, -1, r)) % r
                            if mul(k_rec, P) == Q:
                                return k_rec, step
                return None, step
            entries[key] = (pt, a, bb)
        return None, 4 * r

    def solve_target(k_true, mode, target_index):
        Q = mul(k_true, P)
        mode_off = 0 if mode == "baseline" else 1000000
        seed_base = 8652000 + p * 1000 + target_index * 37 + mode_off
        for attempt in range(MAX_ATTEMPTS):
            k_rec, steps = one_attempt(Q, mode, seed_base * 101 + attempt)
            if k_rec is not None:
                return k_rec, steps, attempt
        return None, None, MAX_ATTEMPTS

    trng = random.Random(865200 + p)
    targets = [trng.randrange(1, r) for _ in range(RHO_TARGETS)]
    violations = 0
    if not (orbit_size6_all_ok and orbit_3n_size6_ok
            and map_well_defined and map_bijective):
        violations += 1

    for mode in ("baseline", "tripling"):
        recovered = 0
        total_steps = 0
        retries = 0
        for i, k_true in enumerate(targets):
            k_rec, steps, attempt = solve_target(k_true, mode, i)
            if k_rec is None:
                violations += 1
                continue
            Q = mul(k_true, P)
            if k_rec == k_true and mul(k_rec, P) == Q:
                recovered += 1
                total_steps += steps
                retries += attempt
            else:
                violations += 1
        out[f"{name}_{mode}_recovered_verified"] = recovered
        out[f"{name}_{mode}_targets"] = RHO_TARGETS
        out[f"{name}_{mode}_avg_steps"] = round(
            total_steps / recovered, 4
        ) if recovered else 0.0
        out[f"{name}_{mode}_total_retries"] = retries
        if recovered != RHO_TARGETS:
            violations += 1

    return out, violations


def main():
    t0 = time.perf_counter()
    result = {
        "task": "T-8652",
        "no_o_sqrt_r_claim": True,
        "rho_walk_steps_table": WALK_STEPS,
        "rho_targets_per_curve": RHO_TARGETS,
    }
    violations = 0
    total_classes_extra = 0
    total_rho_targets = 0
    total_rho_recovered = 0
    for curve in CURVES:
        sub, v = analyze_curve(curve)
        result.update(sub)
        violations += v
        name = curve["name"]
        total_classes_extra += sub.get(f"{name}_extra_class_collisions", 0)
        total_rho_targets += 2 * sub.get(f"{name}_baseline_targets", RHO_TARGETS)
        total_rho_recovered += (
            sub.get(f"{name}_baseline_recovered_verified", 0)
            + sub.get(f"{name}_tripling_recovered_verified", 0)
        )

    result["total_extra_class_collisions"] = total_classes_extra
    result["total_rho_targets"] = total_rho_targets
    result["total_rho_recovered_verified"] = total_rho_recovered
    result["violations"] = violations
    result["ok"] = (
        violations == 0
        and total_classes_extra == 0
        and total_rho_targets == 4 * RHO_TARGETS
        and total_rho_recovered == total_rho_targets
    )
    compact = json.dumps(result, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8652 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not result["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
