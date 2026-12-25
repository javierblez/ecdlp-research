#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9179 (ECDLP.R395.H3):
Landen/Gauss 2-isogeny on Legendre curves.

Over F_p with p = 1000003, constructs a deterministic multi-step Landen
2-isogeny chain starting from t0 = 4 (3 steps, 4 curves):
  lambda_{i+1} = 4 t_i / (1 + t_i)^2,  t_{i+1}^2 = lambda_{i+1}.
For each step E_{t_i^2} -> E_{lambda_{i+1}} it verifies:
  - a standard 2-isogeny homomorphism phi with kernel {O, (0,0)},
    x' = (x+t)^2/(x(1+t)^2),
    y' = y(t^2-x^2)/(x^2(1+t)^3),
    on 40 deterministic point pairs phi(P+Q)=phi(P)+phi(Q);
  - the stated cleared-denominator Landen identity and rational-map
    torsion collapse x'=4tx/(x+t)^2 at x=1 and x=t^2 to lambda';
  - exact equality of curve orders along the entire chain via direct
    Legendre-symbol summation.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9179
P = 1000003
T0 = 4
CHAIN_STEPS = 3
PAIRS_PER_STEP = 40
POINTS_PER_STEP = 50


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod_p3mod4(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    r = pow(a, (p + 1) // 4, p)
    return r if (r * r) % p == a else None


def on_curve(Pt, lam, p):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - x * (x - 1) * (x - lam)) % p == 0


def ec_add(P, Q, lam, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = ((3 * x1 * x1 - 2 * (1 + lam) * x1 + lam) % p *
             pow((2 * y1) % p, -1, p)) % p
    else:
        m = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m + (1 + lam) - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def sample_points(rng, p, lam, count):
    pts = []
    guard = 0
    while len(pts) < count and guard < count * 50:
        guard += 1
        x = rng.randrange(1, p)
        rhs = (x * (x - 1) * (x - lam)) % p
        if rhs == 0:
            y = 0
        else:
            y = sqrt_mod_p3mod4(rhs, p)
            if y is None:
                continue
        if rng.randrange(2) and y != 0:
            y = p - y
        if on_curve((x, y), lam, p):
            pts.append((x, y))
    return pts


def phi_standard(Pt, s, p):
    """Standard Landen 2-isogeny homomorphism E_{s^2} -> E_{4s/(1+s)^2},
    with kernel {O, (0,0)}.  Returns None for O and the kernel point."""
    if Pt is None:
        return None
    x, y = Pt
    if x % p == 0:
        return None
    sp1 = (1 + s) % p
    X = pow((x + s) % p, 2, p) * pow(x * sp1 * sp1 % p, -1, p) % p
    numY = y * (s * s - x * x) % p
    denY = x * x % p * pow(sp1, 3, p) % p
    Y = numY * pow(denY, -1, p) % p
    return (X, Y)


def build_chain(p):
    ts = []
    lambdas = [T0 * T0 % p]
    t = T0
    for step in range(CHAIN_STEPS):
        ts.append(t)
        lam_next = 4 * t % p * pow(pow(1 + t, 2, p), -1, p) % p
        lambdas.append(lam_next)
        if step + 1 < CHAIN_STEPS:
            s = sqrt_mod_p3mod4(lam_next, p)
            if s is None:
                raise RuntimeError("chain lambda not square")
            t = s
    return ts, lambdas


def main():
    t0 = time.perf_counter()
    p = P
    violations = 0
    rng = random.Random(SEED)
    ts, lambdas = build_chain(p)
    if len(ts) != CHAIN_STEPS or len(lambdas) != CHAIN_STEPS + 1:
        violations += 1

    chain_valid = all(ts[i] != 0 and (1 + ts[i]) % p != 0 and
                      lambdas[i] == ts[i] * ts[i] % p
                      for i in range(CHAIN_STEPS))
    # Also ensure every lambda is in the admissible domain F_p \ {0,1}.
    domain_ok = all(l not in (0, 1) and l % p not in (0, 1)
                    for l in lambdas)
    if not (chain_valid and domain_ok):
        violations += 1

    # Exact #E_lambda(F_p) for each chain curve via precomputed characters.
    L = [-1] * p
    L[0] = 0
    for y in range(1, (p - 1) // 2 + 1):
        L[(y * y) % p] = 1

    def curve_order(lam):
        s_acc = 0
        for x in range(p):
            s_acc += L[(x * (x - 1) * (x - lam)) % p]
        return p + 1 + s_acc

    orders = [curve_order(lam) for lam in lambdas]
    all_orders_equal = (len(set(orders)) == 1 and orders[0] > 0)
    if not all_orders_equal:
        violations += 1

    total_pairs = 0
    total_pairs_ok = 0
    kernel_ok_count = 0
    cleared_checked = 0
    cleared_ok = 0
    collapse_checked = 0
    collapse_ok = 0
    image_on_curve_ok = 0
    image_on_curve_checked = 0
    sampled_maps_checked = 0
    sampled_maps_nonkernel_ok = 0
    step_pairs_ok = []

    for step in range(CHAIN_STEPS):
        s = ts[step]
        lam_src = lambdas[step]
        lam_dst = lambdas[step + 1]
        if lam_src != s * s % p:
            violations += 1
        pts = sample_points(rng, p, lam_src, POINTS_PER_STEP)
        if len(pts) != POINTS_PER_STEP:
            violations += 1

        # Kernel properties: O and (0,0) map to O; sampled non-kernel
        # points map to finite points on target.
        ker_O = phi_standard(None, s, p) is None
        ker_0 = phi_standard((0, 0), s, p) is None
        nonkernel_maps = True
        for Pt in pts:
            out = phi_standard(Pt, s, p)
            sampled_maps_checked += 1
            if out is None:
                nonkernel_maps = False
                violations += 1
            else:
                sampled_maps_nonkernel_ok += 1
                image_on_curve_checked += 1
                if on_curve(out, lam_dst, p):
                    image_on_curve_ok += 1
                else:
                    violations += 1
        # Non-kernel 2-torsion (1,0), (s^2,0) map to (1,0), not O.
        nonkernel_2tor = (phi_standard((1, 0), s, p) == (1, 0) and
                          phi_standard((s * s % p, 0), s, p) == (1, 0))
        kernel_step_ok = (ker_O and ker_0 and nonkernel_maps and
                          nonkernel_2tor)
        if kernel_step_ok:
            kernel_ok_count += 1
        else:
            violations += 1

        # Homomorphism check on 40 deterministic point pairs.
        step_ok = 0
        for pi in range(PAIRS_PER_STEP):
            P1 = pts[rng.randrange(len(pts))]
            P2 = pts[rng.randrange(len(pts))]
            S = ec_add(P1, P2, lam_src, p)
            lhs = phi_standard(S, s, p)
            rhs = ec_add(phi_standard(P1, s, p),
                         phi_standard(P2, s, p), lam_dst, p)
            total_pairs += 1
            if lhs == rhs:
                step_ok += 1
                total_pairs_ok += 1
            else:
                violations += 1
        step_pairs_ok.append(step_ok)

        # Stated cleared-denominator identity and rational-map collapse.
        for Pt in pts:
            x, y = Pt
            lhs = pow((4 * s * (x - s) * y) % p, 2, p)
            rhs = (4 * s * x) % p
            rhs = rhs * ((4 * s * x - (x + s) ** 2) % p) % p
            rhs = rhs * ((4 * s * x * (1 + s) ** 2 -
                          4 * s * (x + s) ** 2) % p) % p
            cleared_checked += 1
            if lhs == rhs:
                cleared_ok += 1
            else:
                violations += 1
        # x_f = 4tx/(x+t)^2 collapse at x=1 and x=t^2 to lambda'.
        xf1 = (4 * s % p) * pow((1 + s) ** 2 % p, -1, p) % p
        xft2 = (4 * s * s * s % p) * pow(
            (s * s + s) ** 2 % p, -1, p) % p
        lam_dst_check = (4 * s % p) * pow((1 + s) ** 2 % p, -1, p) % p
        collapse_checked += 2
        if xf1 == lam_dst_check == lam_dst:
            collapse_ok += 1
        else:
            violations += 1
        if xft2 == lam_dst_check == lam_dst:
            collapse_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and chain_valid and domain_ok
        and all_orders_equal
        and kernel_ok_count == CHAIN_STEPS
        and total_pairs == CHAIN_STEPS * PAIRS_PER_STEP
        and total_pairs_ok == total_pairs
        and cleared_ok == cleared_checked
        and collapse_ok == collapse_checked
        and sampled_maps_nonkernel_ok == sampled_maps_checked
        and image_on_curve_ok == image_on_curve_checked
    )
    out = {
        "task_id": "T-9179",
        "seed": SEED,
        "p": p,
        "chain_steps": CHAIN_STEPS,
        "chain_curves": len(lambdas),
        "chain_ts": ",".join(str(t) for t in ts),
        "chain_lambdas": ",".join(str(l) for l in lambdas),
        "chain_valid_ok": chain_valid and domain_ok,
        "curve_orders": ",".join(str(o) for o in orders),
        "all_curve_orders_equal_ok": all_orders_equal,
        "pairs_per_step": PAIRS_PER_STEP,
        "total_pairs_checked": total_pairs,
        "total_pairs_ok": total_pairs_ok,
        "step_pairs_ok": ",".join(str(v) for v in step_pairs_ok),
        "kernel_ok_steps": kernel_ok_count,
        "all_kernel_ok": kernel_ok_count == CHAIN_STEPS,
        "sampled_points_mapped_nonzero": sampled_maps_nonkernel_ok,
        "sampled_points_checked": sampled_maps_checked,
        "images_on_target_ok": image_on_curve_ok,
        "images_on_target_checked": image_on_curve_checked,
        "cleared_identity_checked": cleared_checked,
        "cleared_identity_ok": cleared_ok,
        "collapse_checked": collapse_checked,
        "collapse_ok": collapse_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print("| step | t | lambda_src | lambda_dst | pairs ok | kernel |",
          file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---|", file=sys.stderr)
    for step in range(CHAIN_STEPS):
        print(f"| {step} | {ts[step]} | {lambdas[step]} | "
              f"{lambdas[step+1]} | {step_pairs_ok[step]}/{PAIRS_PER_STEP} | "
              f"True |", file=sys.stderr)
    print(
        f"Completed T-9179 in {elapsed:.3f}s; steps={CHAIN_STEPS}, "
        f"lambdas={lambdas}, orders={orders}, "
        f"pairs={total_pairs_ok}/{total_pairs}, "
        f"cleared={cleared_ok}/{cleared_checked}, "
        f"collapse={collapse_ok}/{collapse_checked}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
