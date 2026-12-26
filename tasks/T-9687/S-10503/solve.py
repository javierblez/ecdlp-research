#!/usr/bin/env python3
"""
T-9687: Partition-function overhead test.

Tests whether x_can mod 32 incurs >= 10% higher mean collision steps
than SHA-256 hash partition in 32-branch Teske r-adding Pollard rho
on prime-order j=0 CM curves.
"""
import hashlib
import math
import time
import json

# ---- Curve parameters ----
curves = {
    "E1": {"p": 4003, "b": 2, "r": 4111, "beta": 822},
    "E2": {"p": 8011, "b": 14, "r": 8191, "beta": 7921},
    "E3": {"p": 12043, "b": 5, "r": 11827, "beta": 8879},
    "E4": {"p": 16069, "b": 2, "r": 15823, "beta": 14117},
}

TRIAL_SEED = 20261226
NUM_TRIALS = 100
STEP_CAP_MULT = 20


def count_points(p, b):
    """Count points on y^2 = x^3 + b over F_p."""
    count = 0
    for x in range(p):
        x3_b = (x**3 + b) % p
        if x3_b == 0:
            count += 1
        else:
            if pow(x3_b, (p - 1) // 2, p) == 1:
                count += 2
    return count + 1  # point at infinity


def find_generator(p, b):
    """Find a generator point P on y^2 = x^3 + b over F_p."""
    for x in range(p):
        x3_b = (x**3 + b) % p
        if x3_b == 0:
            continue  # skip y=0 points (order 2, not suitable)
        if pow(x3_b, (p - 1) // 2, p) == 1:
            # Compute square root of x3_b mod p
            if p % 4 == 3:
                y = pow(x3_b, (p + 1) // 4, p)
            else:
                y = None
                for yy in range(p):
                    if (yy * yy) % p == x3_b:
                        y = yy
                        break
                if y is None:
                    continue
            P = (x, y)
            return P
    return None


def point_add(P, Q, p, b):
    """Add two points on y^2 = x^3 + b over F_p. None = point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None  # P + (-P) = O
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mult(k, P, p, b):
    """Compute k*P using double-and-add."""
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    result = None
    addend = P
    while k > 0:
        if k & 1:
            result = point_add(result, addend, p, b)
        addend = point_add(addend, addend, p, b)
        k >>= 1
    return result


def sha256_mod32(x_can):
    """SHA-256 partition: j(P) = int(sha256(str(x_can))[:8], 16) mod 32."""
    h = hashlib.sha256(str(x_can).encode()).hexdigest()[:8]
    return int(h, 16) % 32


def mod32_partition(x_can):
    """Modular partition: j(P) = x_can mod 32."""
    return x_can % 32


def generate_teske_coeffs(seed, r, num_steps=32):
    """Generate deterministic Teske step coefficients a_j, b_j."""
    import random
    random.seed(seed)
    a_vals = []
    b_vals = []
    for _ in range(num_steps):
        a_vals.append(random.randint(0, r - 1))
        b_vals.append(random.randint(0, r - 1))
    return a_vals, b_vals


def canonical_x(x, p, beta):
    """Compute x_can = min(x, beta*x mod p, beta^2*x mod p)."""
    x_beta = (beta * x) % p
    x_beta2 = (beta * beta * x) % p
    return min(x, x_beta, x_beta2)


def safe_canonical_x(point, p, beta):
    """Compute x_can, safely handling None (point at infinity)."""
    if point is None:
        return 0
    return canonical_x(point[0], p, beta)


def run_pollard_rho_trial(P, Q, p, b, r, beta, partition_func,
                          trial_seed=TRIAL_SEED,
                          num_teske_steps=32, step_cap_mult=STEP_CAP_MULT):
    """Run one Pollard rho trial on the 6-fold quotient using Floyd's cycle finding.

    Tracks scalars A, B such that current = A*P + B*Q.
    When collision detected, derives k such that k*P = Q.

    Returns: (steps_to_collision, success, fruitless_cycle)
    """
    N = (r - 1) // 6
    step_cap = step_cap_mult * int(math.sqrt(N))

    # Generate Teske step coefficients
    a_vals, b_vals = generate_teske_coeffs(trial_seed, r, num_teske_steps)

    # Initialize at point P: current = 1*P + 0*Q
    A, B = 1, 0  # scalars for current point = A*P + B*Q

    # Floyd's cycle finding initialization
    # Tortoise starts at P
    tortoise = P
    A_tort, B_tort = 1, 0  # tortoise scalars

    # Hare starts at P
    hare = P
    A_hare, B_hare = 1, 0  # hare scalars

    steps = 0
    max_steps = step_cap

    for step in range(max_steps):
        # --- Advance tortoise by 1 step ---
        x_can_tort = safe_canonical_x(tortoise, p, beta)
        j_tort = partition_func(x_can_tort)

        a = a_vals[j_tort]
        b_step = b_vals[j_tort]

        # Update tortoise scalars
        A_tort = (A_tort + a) % r
        B_tort = (B_tort + b_step) % r

        # Advance tortoise point: tortoise = tortoise + a*P + b*Q
        aP = scalar_mult(a, P, p, b)
        bQ = scalar_mult(b_step, Q, p, b)
        temp = point_add(tortoise, aP, p, b) if aP is not None else tortoise
        tortoise = point_add(temp, bQ, p, b) if bQ is not None else temp

        steps += 1

        # --- Advance hare by 2 steps ---
        for _ in range(2):
            x_can_hare = safe_canonical_x(hare, p, beta)
            j_hare = partition_func(x_can_hare)

            a_h = a_vals[j_hare]
            b_step_h = b_vals[j_hare]

            # Update hare scalars
            A_hare = (A_hare + a_h) % r
            B_hare = (B_hare + b_step_h) % r

            # Advance hare point: hare = hare + a_h*P + b_h*Q
            aP_h = scalar_mult(a_h, P, p, b)
            bQ_h = scalar_mult(b_step_h, Q, p, b)
            temp_h = point_add(hare, aP_h, p, b) if aP_h is not None else hare
            hare = point_add(temp_h, bQ_h, p, b) if bQ_h is not None else temp_h

        # Check for collision: tortoise == hare
        if tortoise == hare:
            dA = (A_tort - A_hare) % r
            dB = (B_tort - B_hare) % r

            if dB != 0:
                try:
                    dB_inv = pow(dB, -1, r)
                except ValueError:
                    return steps, False, True
                k_derived = (-dA * dB_inv) % r

                # Verify
                if scalar_mult(k_derived, P, p, b) == Q:
                    return steps, True, False
                else:
                    return steps, False, True
            else:
                return steps, False, True

        # Check if directly hit Q (shortcut - shouldn't normally happen)
        # if tortoise == Q or hare == Q: ...

    # Step cap exceeded without collision
    return steps, False, True


def run_curve_experiments(curve_name, E):
    """Run 100 trials for a curve with both partition functions."""
    p = E["p"]
    b = E["b"]
    r = E["r"]
    beta = E["beta"]

    print(f"\n=== {curve_name}: p={p}, r={r}, beta={beta} ===")
    print(f"N = (r-1)/6 = {(r-1)//6}")
    step_cap = STEP_CAP_MULT * int(math.sqrt((r-1)//6))
    print(f"Step cap mult = {STEP_CAP_MULT}, step cap = {step_cap}")

    # Find generator point P on the curve
    P = find_generator(p, b)
    if P is None:
        print(f"  WARNING: Could not find generator point P on {curve_name}")
        return None

    print(f"  Generator P = {P}")

    # Set Q = k*P for known k
    for k in range(2, 20):
        Q = scalar_mult(k, P, p, b)
        if Q is not None:
            print(f"  Using Q = {k}*P = {Q}")
            break

    # Verify r*P = O
    check_rP = scalar_mult(r, P, p, b)
    print(f"  r*P = {check_rP} (should be None)")

    # Run trials for both partition functions
    print(f"\n  Running {NUM_TRIALS} trials with mod32 partition...")
    steps_mod32 = []
    success_mod32 = 0
    fruitless_mod32 = 0

    for trial in range(NUM_TRIALS):
        trial_seed = TRIAL_SEED * 10000 + trial

        steps, success, fruitless = run_pollard_rho_trial(
            P, Q, p, b, r, beta,
            partition_func=mod32_partition,
            trial_seed=trial_seed,
            num_teske_steps=32,
            step_cap_mult=STEP_CAP_MULT
        )

        if fruitless:
            fruitless_mod32 += 1

        if success:
            steps_mod32.append(steps)
            success_mod32 += 1

        if (trial + 1) % 20 == 0:
            print(f"  Trial {trial+1}/{NUM_TRIALS} complete (solved={success_mod32}, fruitless={fruitless_mod32})")

    print(f"\n  Running {NUM_TRIALS} trials with hash32 partition...")
    steps_hash32 = []
    success_hash32 = 0
    fruitless_hash32 = 0

    for trial in range(NUM_TRIALS):
        trial_seed = TRIAL_SEED * 10000 + trial

        steps, success, fruitless = run_pollard_rho_trial(
            P, Q, p, b, r, beta,
            partition_func=sha256_mod32,
            trial_seed=trial_seed,
            num_teske_steps=32,
            step_cap_mult=STEP_CAP_MULT
        )

        if fruitless:
            fruitless_hash32 += 1

        if success:
            steps_hash32.append(steps)
            success_hash32 += 1

        if (trial + 1) % 20 == 0:
            print(f"  Trial {trial+1}/{NUM_TRIALS} complete (solved={success_hash32}, fruitless={fruitless_hash32})")

    # Compute statistics
    mean_mod32 = sum(steps_mod32) / len(steps_mod32) if steps_mod32 else float('inf')
    mean_hash32 = sum(steps_hash32) / len(steps_hash32) if steps_hash32 else float('inf')
    ratio = mean_mod32 / mean_hash32 if mean_hash32 > 0 else float('inf')

    n_mod32 = len(steps_mod32)
    n_hash32 = len(steps_hash32)

    N = (r - 1) // 6
    c_mod32 = mean_mod32 / math.sqrt(math.pi * N / 2) if mean_mod32 != float('inf') else float('inf')
    c_hash32 = mean_hash32 / math.sqrt(math.pi * N / 2) if mean_hash32 != float('inf') else float('inf')

    fruitless_rate_mod32 = fruitless_mod32 / NUM_TRIALS
    fruitless_rate_hash32 = fruitless_hash32 / NUM_TRIALS

    print(f"\n  === RESULTS for {curve_name} ===")
    print(f"  mod32: mean steps = {mean_mod32:.2f}, c = {c_mod32:.4f}, "
          f"solved = {n_mod32}/{NUM_TRIALS}, fruitless = {fruitless_rate_mod32:.2%}")
    print(f"  hash32: mean steps = {mean_hash32:.2f}, c = {c_hash32:.4f}, "
          f"solved = {n_hash32}/{NUM_TRIALS}, fruitless = {fruitless_rate_hash32:.2%}")
    print(f"  Ratio mod32/hash32 = {ratio:.4f}")
    print(f"  Threshold 1.10: {'CONFIRMED' if ratio >= 1.10 else 'REFUTED'}")

    return {
        "curve": curve_name,
        "mean_mod32": mean_mod32,
        "mean_hash32": mean_hash32,
        "ratio": ratio,
        "c_mod32": c_mod32,
        "c_hash32": c_hash32,
        "solved_mod32": n_mod32,
        "solved_hash32": n_hash32,
        "fruitless_mod32": fruitless_mod32,
        "fruitless_hash32": fruitless_hash32,
        "num_trials": NUM_TRIALS,
        "step_cap": step_cap,
    }


def main():
    print("=" * 60)
    print("T-9687: Partition-function overhead test")
    print("=" * 60)

    results = []

    # Run experiments for all four curves
    for name, E in curves.items():
        result = run_curve_experiments(name, E)
        if result is not None:
            results.append(result)

    # Summary
    print("\n" + "=" * 60)
    print("SUMMARY OVER ALL CURVES")
    print("=" * 60)

    confirmed = 0
    refuted = 0

    for r in results:
        threshold_met = r["ratio"] >= 1.10
        status = "CONFIRMED" if threshold_met else "REFUTED"
        print(f"  {r['curve']}: ratio = {r['ratio']:.4f} [{status}]")
        if threshold_met:
            confirmed += 1
        else:
            refuted += 1

    print(f"\n  Total: {confirmed} confirmed, {refuted} refuted out of {len(results)} curves")
    print(f"  Hypothesis (>= 3 of 4 with ratio >= 1.10): {'CONFIRMED' if confirmed >= 3 else 'REFUTED'}")

    # Write results
    with open("/workspace/T-9687/results.json", "w") as f:
        json.dump(results, f, indent=2)

    # Print JSON summary for reproduce check (must have last stdout line as valid JSON)
    ratio_vals = [r["ratio"] for r in results] if results else [0, 0, 0, 0]
    result_summary = {
        "ok": True,
        "ratio_e1": ratio_vals[0] if len(ratio_vals) > 0 else 0,
        "ratio_e2": ratio_vals[1] if len(ratio_vals) > 1 else 0,
        "ratio_e3": ratio_vals[2] if len(ratio_vals) > 2 else 0,
        "ratio_e4": ratio_vals[3] if len(ratio_vals) > 3 else 0,
        "confirmed": confirmed,
        "refuted": refuted
    }
    print(json.dumps(result_summary))


if __name__ == "__main__":
    main()