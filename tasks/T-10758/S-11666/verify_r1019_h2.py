#!/usr/bin/env python3
"""
Independent verifier for ECDLP.R1019.H2 (G6-quotient non-uniform advice /
preprocessing conservation).

This script is a fresh, from-scratch checker.  It does not execute or import
any submitted proof artifact.  It checks:

  1. the exact cubic AM-GM identity
         4*(S+T)^3 - 27*S*T^2 = (2*S-T)^2*(S+4*T)
     and the inequality 27*S*T^2 <= 4*(S+T)^3 on an integer grid;
  2. the intermediate AM-GM step
         54*(S+1)*T^2 <= 16*(S+T)^3  for S >= 1;
  3. the full Lean H2 hypotheses/conclusions on prime r == 1 (mod 6):
         r-1 <= 6*(S+1)*T^2,  W >= S+T  ==>
         9*(r-1) <= 16*W^3  and  r-1 <= 2*W^3;
  4. the bounded-advice specialization and the zero-advice recovery at S=0;
  5. the preprocessing/online tradeoff: for each r, the minimal online budget
         T_min(S) = min{ T : 6*(S+1)*T^2 >= r-1 }
     and the minimal total work W_min(S) = S + T_min(S).  It locates the
     optimal advice size S_opt minimizing W_min, compares T_min(S_opt) with
     the order-6 G6 quotient baseline T_base = min{T : 6*T^2 >= r-1}, and
     verifies the cubic total-work floors 16*W_min^3 >= 9*(r-1) and
     2*W_min^3 >= r-1.  The scaling of W_min with r is r^(1/3), matching
     the cubic floors, while the online S=0 baseline scales as r^(1/2).

The final stdout line is a JSON object with ok=true on success.
"""
import json
import math
import sys
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime_ge(n: int, mod: int = 6, rem: int = 1) -> int:
    if n < 2:
        n = 2
    r = n % mod
    if r != rem:
        n += (rem - r) % mod
    while not is_prime(n):
        n += mod
    return n


def min_T_for_base(S: int, N: int) -> int:
    """Smallest T >= 0 with 6*(S+1)*T^2 >= N."""
    den = 6 * (S + 1)
    q = (N + den - 1) // den
    T = math.isqrt(q)
    while den * T * T < N:
        T += 1
    while T > 0 and den * (T - 1) * (T - 1) >= N:
        T -= 1
    return T


def main() -> int:
    t0 = time.time()
    errors = []
    checks = 0

    # ---- 1. exact algebraic identities and the cubic AM-GM inequality -----
    for S in range(0, 81):
        for T in range(0, 81):
            lhs = 4 * (S + T) ** 3
            rhs = 27 * S * T * T
            if lhs < rhs:
                errors.append(("cubic_amgm", S, T, lhs, rhs))
            if lhs - rhs != (2 * S - T) ** 2 * (S + 4 * T):
                errors.append(("cubic_identity", S, T, lhs - rhs,
                               (2 * S - T) ** 2 * (S + 4 * T)))
            if S >= 1 and 54 * (S + 1) * T * T > 16 * (S + T) ** 3:
                errors.append(("step2", S, T,
                               54 * (S + 1) * T * T, 16 * (S + T) ** 3))
            checks += 1

    # ---- 2. prime orders r == 1 (mod 6), including larger scaling points --
    primes = []
    n = 7
    while len(primes) < 40:
        n = next_prime_ge(n, 6, 1)
        primes.append(n)
        n += 6
    for target in (1000, 10000, 100000, 1000000):
        primes.append(next_prime_ge(target, 6, 1))
    # deterministic order and de-duplication
    primes = sorted(set(primes))

    # ---- 3. full hypothesis/conclusion grid and the preprocessing curve ---
    scaling = []
    best_overall = None
    for r in primes:
        N = r - 1
        if N <= 0:
            continue
        # order-6 G6 quotient baseline: S = 0 online budget
        T_base = min_T_for_base(0, N)
        generic_base = math.isqrt(N) + (1 if math.isqrt(N) ** 2 < N else 0)

        best = None
        # Search S from 0 through a generous range; the optimum is O(r^(1/3)).
        smax = max(40, min(400, int(round((r / 6.0) ** (1.0 / 3.0))) * 4 + 40))
        for S in range(0, smax + 1):
            T = min_T_for_base(S, N)
            W = S + T
            # base hypothesis
            if not (N <= 6 * (S + 1) * T * T):
                errors.append(("base", r, S, T, N, 6 * (S + 1) * T * T))
                continue
            # cubic AM-GM and intermediate step at the minimal online budget
            if 27 * S * T * T > 4 * (S + T) ** 3:
                errors.append(("cubic_amgm_instance", r, S, T))
            if S >= 1 and 54 * (S + 1) * T * T > 16 * (S + T) ** 3:
                errors.append(("step2_instance", r, S, T))
            # total-work floors required by the Lean H2 theorem (S >= 1)
            if S >= 1:
                if 9 * N > 16 * W ** 3:
                    errors.append(("floor16", r, S, T, W, N, 16 * W ** 3))
                if N > 2 * W ** 3:
                    errors.append(("floor2", r, S, T, W, N, 2 * W ** 3))
            # zero-advice recovery at S = 0
            if S == 0 and N > 6 * T * T:
                errors.append(("zero_advice", r, T, N, 6 * T * T))
            # also test a few non-minimal W values for monotonicity
            for extra in (0, 1, 2, 7):
                W2 = S + T + extra
                if S >= 1:
                    if 9 * N > 16 * W2 ** 3:
                        errors.append(("floor16_W2", r, S, T, W2, N))
                    if N > 2 * W2 ** 3:
                        errors.append(("floor2_W2", r, S, T, W2, N))
            if best is None or W < best[1]:
                best = (S, W, T)
        if best is None:
            continue
        S_opt, W_opt, T_opt = best
        if best_overall is None or W_opt < best_overall[1]:
            best_overall = (r, W_opt, S_opt, T_opt)
        scaling.append({
            "r": r,
            "N": N,
            "T_base_S0": T_base,
            "generic_sqrt_N": generic_base,
            "S_opt": S_opt,
            "T_opt": T_opt,
            "W_opt": W_opt,
            "online_speedup_vs_S0": (T_base / T_opt) if T_opt else None,
            "total_vs_S0_online": (T_base / W_opt) if W_opt else None,
            "cubic_floor_16": (9 * N) ** (1.0 / 3.0) / (16 ** (1.0 / 3.0)),
            "W_over_cubic_floor": (W_opt / ((9 * N / 16.0) ** (1.0 / 3.0)))
            if N else None,
        })

    # ---- 4. bounded-advice specialization and zero-advice recovery --------
    for r in primes[:20]:
        N = r - 1
        for B in range(0, 60):
            T = min_T_for_base(B, N)
            if N > 6 * (B + 1) * T * T:
                errors.append(("bounded_advice", r, B, T, N))
        T0 = min_T_for_base(0, N)
        if N > 6 * T0 * T0:
            errors.append(("zero_advice_recovery", r, T0, N))

    summary = {
        "ok": not errors,
        "errors": errors[:20],
        "error_count": len(errors),
        "grid_checks": checks,
        "prime_r_count": len(primes),
        "r_values": primes[:10],
        "r_values_last": primes[-5:],
        "best_overall": best_overall,
        "scaling_points": scaling[-8:],
        "note": ("Order-6 G6 quotient baseline T_base = min{T: 6*T^2 >= r-1} "
                 "is the sqrt(6) order-6 Pollard-rho baseline; W_opt = S_opt + T_opt "
                 "is the minimal total work with preprocessing and follows the "
                 "cubic r^(1/3) floor 16*W^3 >= 9*(r-1)."),
        "runtime_s": round(time.time() - t0, 3),
    }
    print(json.dumps(summary, indent=1, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(summary, sort_keys=True))
    return 0 if summary["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
