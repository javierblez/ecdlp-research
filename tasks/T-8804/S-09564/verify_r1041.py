#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8804 (R1041):
Pollard's rho ECDLP with Jacobian (X, Z)-coordinate leakage across 12
certified prime-order curves over F_1009 (40 random targets per curve =
480 discrete log solves).

Leakage model:
  Each group element is tracked in Jacobian coordinates (X : Y : Z) with
  a randomized projective scale Z in F_p^* updated via Jacobian addition
  (add-2007-bl / dbl-2007-bl). The Pollard rho partition function and
  collision oracle observe ONLY the leaked (X, Z) coordinates via the
  scale-invariant affine abscissa x = X * Z^{-2} (mod p) (leaving Y
  unobserved, so P and -P share the same observable). When Floyd's
  cycle-finding walk detects x(tortoise) == x(hare), the solver tests
  both signed linear relations (a1 - a2) + (b1 - b2)*k == 0 (mod r)
  and (a1 + a2) + (b1 + b2)*k == 0 (mod r).

Outputs:
  - results.csv with 480 data rows (plus header) recording every solve.
  - Flat, deterministic, timing-free ECDLP_RESULT_JSON summarizing curve
    certifications, per-curve and aggregate success rates, mean step
    counts, and normalized mean_steps / sqrt(r) ratio (plus full-point
    baseline comparison demonstrating the persistent Omega(sqrt(r))
    barrier).
"""
import csv
import json
import math
import random
import sys
import time

P = 1009
SEED = 8804
NUM_CURVES = 12
SOLVES_PER_CURVE = 40
NUM_BRANCHES = 16
MAX_STEPS_FACTOR = 20
MAX_RESTARTS = 8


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


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


INV_P = [0] + [pow(i, -1, P) for i in range(1, P)]


def on_curve_aff(pt, a, b):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + a * x + b)) % P == 0


def enumerate_curve_order(a, b):
    """Exact group order #E(F_p) and first non-infinity affine point."""
    count = 1  # point at infinity
    first_pt = None
    for x in range(P):
        rhs = (x * x * x + a * x + b) % P
        y = tonelli_shanks(rhs, P)
        if y is not None:
            if y == 0:
                count += 1
                if first_pt is None:
                    first_pt = (x, 0)
            else:
                count += 2
                if first_pt is None:
                    first_pt = (x, y)
    return count, first_pt


def jac_dbl(X, Y, Z, a):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    XX = (X * X) % P
    YY = (Y * Y) % P
    YYYY = (YY * YY) % P
    ZZ = (Z * Z) % P
    S = (4 * X * YY) % P
    M = (3 * XX + a * ZZ * ZZ) % P
    T = (M * M - 2 * S) % P
    X3 = T
    Y3 = (M * (S - T) - 8 * YYYY) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)


def jac_add(P1, P2, a):
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    if Z1 == 0:
        return P2
    if Z2 == 0:
        return P1
    Z1Z1 = (Z1 * Z1) % P
    Z2Z2 = (Z2 * Z2) % P
    U1 = (X1 * Z2Z2) % P
    U2 = (X2 * Z1Z1) % P
    S1 = (Y1 * Z2 % P) * Z2Z2 % P
    S2 = (Y2 * Z1 % P) * Z1Z1 % P
    H = (U2 - U1) % P
    R = (S2 - S1) % P
    if H == 0:
        if R == 0:
            return jac_dbl(X1, Y1, Z1, a)
        return (0, 1, 0)
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (U1 * HH) % P
    X3 = (R * R - HHH - 2 * V) % P
    Y3 = (R * (V - X3) - S1 * HHH) % P
    Z3 = (Z1 * Z2 % P) * H % P
    return (X3, Y3, Z3)


def jac_to_aff(Q):
    X, Y, Z = Q
    if Z == 0:
        return None
    inv = INV_P[Z]
    inv2 = (inv * inv) % P
    inv3 = (inv2 * inv) % P
    return ((X * inv2) % P, (Y * inv3) % P)


def jac_scale(Q, lam):
    """Apply Jacobian weighted scaling (lam^2 X, lam^3 Y, lam Z)."""
    X, Y, Z = Q
    if Z == 0:
        return Q
    l2 = (lam * lam) % P
    l3 = (l2 * lam) % P
    return ((l2 * X) % P, (l3 * Y) % P, (lam * Z) % P)


def jac_mul_unreduced(k, P_aff, a):
    """Unreduced binary double-and-add scalar multiplication (no k %= r)."""
    if k == 0 or P_aff is None:
        return (0, 1, 0)
    res = (0, 1, 0)
    addend = (P_aff[0], P_aff[1], 1)
    n = k
    while n > 0:
        if n & 1:
            res = jac_add(res, addend, a)
        addend = jac_dbl(addend[0], addend[1], addend[2], a)
        n >>= 1
    return res


def leak_xz_observable(Q):
    """Observe ONLY (X, Z) from Jacobian point Q = (X, Y, Z) -> x = X * Z^{-2} mod p.
    Returns None for infinity (Z == 0). Does NOT read Y."""
    X, _Y_unobserved, Z = Q
    if Z == 0:
        return None
    inv = INV_P[Z]
    return (X * inv % P) * inv % P


def find_certified_prime_curves(count):
    """Deterministically find `count` smooth prime-order curves E_{a,b}(F_1009)
    with certified prime order r = #E(F_1009) > 900 and generator G."""
    curves = []
    for a in range(1, 50):
        for b in range(1, 50):
            if (4 * a * a * a + 27 * b * b) % P == 0:
                continue
            order, G = enumerate_curve_order(a, b)
            if order > 900 and order != P and is_prime(order) and G is not None:
                # Certify unreduced [r]G = O and [r-1]G = -G
                rG = jac_to_aff(jac_mul_unreduced(order, G, a))
                rm1G = jac_to_aff(jac_mul_unreduced(order - 1, G, a))
                negG = (G[0], (-G[1]) % P)
                if on_curve_aff(G, a, b) and rG is None and rm1G == negG:
                    curves.append((a, b, order, G))
                    if len(curves) == count:
                        return curves
    return curves


def solve_rho_xz_leakage(a, r, G, Q_aff, rng):
    """Floyd Pollard's rho with Jacobian (X, Z)-coordinate leakage.
    Partition and collision detection use ONLY leak_xz_observable(X, Z)."""
    Q_jac = (Q_aff[0], Q_aff[1], 1)
    G_jac = (G[0], G[1], 1)
    max_steps = int(MAX_STEPS_FACTOR * math.sqrt(r)) + 50
    total_steps = 0

    for _restart in range(MAX_RESTARTS):
        # Build r-adding walk table of NUM_BRANCHES random combinations c_m G + d_m Q
        steps_tbl = []
        for _ in range(NUM_BRANCHES):
            cm = rng.randrange(1, r)
            dm = rng.randrange(1, r)
            Pt = jac_add(
                jac_mul_unreduced(cm, G, a),
                jac_mul_unreduced(dm, Q_aff, a),
                a,
            )
            # Randomize Jacobian Z to confirm scale invariance of (X, Z) leakage
            Pt = jac_scale(Pt, rng.randrange(1, P))
            steps_tbl.append((Pt, cm, dm))

        def step_fn(R_jac, ca, cb):
            x_obs = leak_xz_observable(R_jac)
            idx = 0 if x_obs is None else (x_obs % NUM_BRANCHES)
            Pt, cm, dm = steps_tbl[idx]
            return jac_add(R_jac, Pt, a), (ca + cm) % r, (cb + dm) % r

        a0 = rng.randrange(1, r)
        b0 = rng.randrange(1, r)
        R0 = jac_add(
            jac_mul_unreduced(a0, G, a),
            jac_mul_unreduced(b0, Q_aff, a),
            a,
        )
        R0 = jac_scale(R0, rng.randrange(1, P))

        T_pt, Ta, Tb = R0, a0, b0
        H_pt, Ha, Hb = R0, a0, b0

        for _ in range(max_steps):
            T_pt, Ta, Tb = step_fn(T_pt, Ta, Tb)
            H_pt, Ha, Hb = step_fn(H_pt, Ha, Hb)
            H_pt, Ha, Hb = step_fn(H_pt, Ha, Hb)
            total_steps += 1

            xT = leak_xz_observable(T_pt)
            xH = leak_xz_observable(H_pt)
            if xT == xH:
                # Test R_T == +R_H => (Ta - Ha) + (Tb - Hb) * k == 0 (mod r)
                db_minus = (Tb - Hb) % r
                if db_minus != 0:
                    cand = ((Ha - Ta) * pow(db_minus, -1, r)) % r
                    if jac_to_aff(jac_mul_unreduced(cand, G, a)) == Q_aff:
                        return True, cand, total_steps, "plus"
                # Test R_T == -R_H => (Ta + Ha) + (Tb + Hb) * k == 0 (mod r)
                db_plus = (Tb + Hb) % r
                if db_plus != 0:
                    cand = ((-(Ta + Ha)) * pow(db_plus, -1, r)) % r
                    if jac_to_aff(jac_mul_unreduced(cand, G, a)) == Q_aff:
                        return True, cand, total_steps, "minus"
                # Degenerate collision (both db == 0): restart with fresh table
                break
    return False, -1, total_steps, "fail"


def solve_rho_full_point_baseline(a, r, G, Q_aff, rng):
    """Standard Floyd Pollard's rho observing full affine (x, y) for baseline comparison."""
    max_steps = int(MAX_STEPS_FACTOR * math.sqrt(r)) + 50
    total_steps = 0

    for _restart in range(MAX_RESTARTS):
        steps_tbl = []
        for _ in range(NUM_BRANCHES):
            cm = rng.randrange(1, r)
            dm = rng.randrange(1, r)
            Pt = jac_add(
                jac_mul_unreduced(cm, G, a),
                jac_mul_unreduced(dm, Q_aff, a),
                a,
            )
            steps_tbl.append((Pt, cm, dm))

        def step_fn(R_jac, ca, cb):
            aff = jac_to_aff(R_jac)
            idx = 0 if aff is None else ((aff[0] + 3 * aff[1]) % NUM_BRANCHES)
            Pt, cm, dm = steps_tbl[idx]
            return jac_add(R_jac, Pt, a), (ca + cm) % r, (cb + dm) % r

        a0 = rng.randrange(1, r)
        b0 = rng.randrange(1, r)
        R0 = jac_add(
            jac_mul_unreduced(a0, G, a),
            jac_mul_unreduced(b0, Q_aff, a),
            a,
        )
        T_pt, Ta, Tb = R0, a0, b0
        H_pt, Ha, Hb = R0, a0, b0

        for _ in range(max_steps):
            T_pt, Ta, Tb = step_fn(T_pt, Ta, Tb)
            H_pt, Ha, Hb = step_fn(H_pt, Ha, Hb)
            H_pt, Ha, Hb = step_fn(H_pt, Ha, Hb)
            total_steps += 1
            if jac_to_aff(T_pt) == jac_to_aff(H_pt):
                db = (Tb - Hb) % r
                if db != 0:
                    cand = ((Ha - Ta) * pow(db, -1, r)) % r
                    if jac_to_aff(jac_mul_unreduced(cand, G, a)) == Q_aff:
                        return True, cand, total_steps
                break
    return False, -1, total_steps


def main():
    t0 = time.perf_counter()
    violations = 0
    if not is_prime(P):
        violations += 1

    curves = find_certified_prime_curves(NUM_CURVES)
    if len(curves) != NUM_CURVES:
        violations += 1

    rng = random.Random(SEED)
    rows = []
    min_success_rate = 1.0
    total_solved = 0
    total_xz_steps = 0
    total_xz_ratios = 0.0
    total_plus_hits = 0
    total_minus_hits = 0
    baseline_solved = 0
    baseline_steps = 0
    baseline_ratios = 0.0
    all_curves_ge_95 = True

    for cid, (a, b, r, G) in enumerate(curves):
        curve_solved = 0
        curve_steps = 0
        sqrt_r = math.sqrt(r)
        for trial in range(SOLVES_PER_CURVE):
            k_true = rng.randrange(1, r)
            Q_aff = jac_to_aff(jac_mul_unreduced(k_true, G, a))
            ok, k_found, steps, mode = solve_rho_xz_leakage(a, r, G, Q_aff, rng)
            exact = ok and (k_found == k_true)
            if exact:
                curve_solved += 1
                total_solved += 1
                if mode == "plus":
                    total_plus_hits += 1
                elif mode == "minus":
                    total_minus_hits += 1
            else:
                violations += 1
            curve_steps += steps
            total_xz_steps += steps
            total_xz_ratios += steps / sqrt_r

            # Also run baseline full-point rho on first 10 trials per curve for scaling comparison
            if trial < 10:
                bok, bk, bsteps = solve_rho_full_point_baseline(a, r, G, Q_aff, rng)
                if bok and bk == k_true:
                    baseline_solved += 1
                else:
                    violations += 1
                baseline_steps += bsteps
                baseline_ratios += bsteps / sqrt_r

            rows.append({
                "curve_id": cid,
                "p": P,
                "a": a,
                "b": b,
                "r": r,
                "trial": trial,
                "target_k": k_true,
                "recovered_k": k_found,
                "success": 1 if exact else 0,
                "steps": steps,
                "steps_over_sqrt_r": f"{steps / sqrt_r:.6f}",
                "collision_sign": mode,
            })

        rate = curve_solved / SOLVES_PER_CURVE
        if rate < min_success_rate:
            min_success_rate = rate
        if rate < 0.95:
            all_curves_ge_95 = False
            violations += 1

    # Write results.csv with exactly 480 data rows
    fieldnames = [
        "curve_id", "p", "a", "b", "r", "trial",
        "target_k", "recovered_k", "success", "steps",
        "steps_over_sqrt_r", "collision_sign",
    ]
    with open("results.csv", "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(rows)

    n_rows = len(rows)
    if n_rows != NUM_CURVES * SOLVES_PER_CURVE:
        violations += 1

    mean_xz_steps = round(total_xz_steps / n_rows, 4)
    mean_xz_ratio = round(total_xz_ratios / n_rows, 4)
    mean_base_steps = round(baseline_steps / (NUM_CURVES * 10), 4)
    mean_base_ratio = round(baseline_ratios / (NUM_CURVES * 10), 4)

    out = {
        "task": "T-8804",
        "reduction": "R1041",
        "seed": SEED,
        "p": P,
        "curves_certified": len(curves),
        "solves_per_curve": SOLVES_PER_CURVE,
        "csv_rows": n_rows,
        "total_solved": total_solved,
        "overall_success_rate": round(total_solved / n_rows, 6),
        "min_curve_success_rate": round(min_success_rate, 6),
        "all_curves_ge_95pct": all_curves_ge_95,
        "mean_xz_steps": mean_xz_steps,
        "mean_xz_steps_over_sqrt_r": mean_xz_ratio,
        "xz_plus_collisions": total_plus_hits,
        "xz_minus_collisions": total_minus_hits,
        "baseline_trials": NUM_CURVES * 10,
        "baseline_solved": baseline_solved,
        "mean_baseline_steps": mean_base_steps,
        "mean_baseline_steps_over_sqrt_r": mean_base_ratio,
        "sqrt_r_barrier_observed": (mean_xz_ratio > 0.5),
        "no_ecdlp_break_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and len(curves) == NUM_CURVES
            and n_rows == 480
            and all_curves_ge_95
        ),
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8804 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
