#!/usr/bin/env python3
"""Deterministic Pollard rho benchmark: full affine points vs x-only states.

T-9555 · Direction D-05 · Parent T-0001 (R1076)
Benchmark full-point vs x-only Pollard rho on certified small prime-order curves.

Method
------
* Pure stdlib, deterministic seed (SEED = 9555). No external dependencies.
* For each of 6 certified prime-order curves E/F_p : y^2 = x^3 + a*x + b
  with p in 16-24 bits and #E(F_p) = r prime (cofactor 1):
    - Generate a generator P (any non-identity point, order = r).
    - Draw TARGETS_PER_CURVE random secrets n in [1, r-1], set Q = [n]P.
* Pollard rho walk: R = [aa]P + [bb]Q, partitioned by x(R) % 3 into the
  three classical branches (add P / add Q / double). Cycle detection via a
  visited-state table: stop at the first repeated state and recover n from the
  two colliding (aa, bb) pairs (Brent-style constant-space detection yields the
  same first-collision step count).
    * Full-point mode: state key is the full point (x, y).
    * x-only mode: state key is x only; the walk tracks an explicit sign
      sigma = sign(y) relative to the canonical square root (Brier-Joye x-only
      storage with explicit sign tracking). On an x-collision the sign decides
      same-point vs opposite-point (negation) recovery:
        same  : n = (aa_new - aa_old) / (bb_old - bb_new)  mod r
        oppo  : n = -(aa_new + aa_old) / (bb_new + bb_old) mod r
* Every recovered n is verified by unreduced scalar multiplication [n]P == Q.
* Measures steps, stored x-state count, and wall-clock time for both modes;
  checks the quotient birthday sqrt(2) constant (steps_full/steps_xonly ~=
  sqrt(2)) and the log-log step-vs-sqrt(r) slope (expect ~0.5).

Academic scope: synthetic 16-24 bit prime-field curves only; no real-world
systems, keys, or production targets. No o(sqrt(r)) claim is made.
"""

import json
import math
import random
import sys
import time

SEED = 9555
NUM_CURVES = 6
MIN_BITS, MAX_BITS = 16, 18          # within required 16-24 bit range
TARGETS_PER_CURVE = 200
RUNTIME_LIMIT_S = 90.0
MAX_RESTARTS = 30


# -----------------------------------------------------------------------------
# Number-theory primitives
# -----------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    i = 5
    w = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += w
        w = 6 - w
    return True


# -----------------------------------------------------------------------------
# Elliptic-curve primitives (pure stdlib), short Weierstrass y^2 = x^3 + a*x + b
# -----------------------------------------------------------------------------
def point_add(R, S, a, p):
    """Full affine addition. Returns None on infinity."""
    if R is None:
        return S
    if S is None:
        return R
    x1, y1 = R
    x2, y2 = S
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None  # R = -S -> infinity
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def point_double(pt, a, p):
    if pt is None:
        return None
    x, y = pt
    if y % p == 0:
        return None
    m = (3 * x * x + a) * pow(2 * y, p - 2, p) % p
    x3 = (m * m - 2 * x) % p
    y3 = (m * (x - x3) - y) % p
    return (x3, y3)


def scalar_mul_unreduced(n, P, a, p):
    """Double-and-add using the integer n directly (not reduced mod r)."""
    R = None
    addend = P
    while n > 0:
        if n & 1:
            R = point_add(R, addend, a, p)
        addend = point_double(addend, a, p)
        n >>= 1
    return R  # None == infinity


def canonical_y(x, a, b, p):
    """Canonical square root of x^3+a*x+b: min(root, p-root), or None.
    Assumes p == 3 (mod 4): sqrt(rhs) = rhs^((p+1)/4)."""
    rhs = (x * x % p * x + a * x + b) % p
    if rhs == 0:
        return 0
    yr = pow(rhs, (p + 1) // 4, p)
    if (yr * yr) % p != rhs % p:
        return None
    return min(yr, p - yr)


def sign_of(y, canon, p):
    if canon == 0:
        return 1
    return 1 if y == canon else -1


# -----------------------------------------------------------------------------
# Curve generation: certified prime-order curves, p in 16-19 bits, p == 3 mod 4
# -----------------------------------------------------------------------------
def count_points(a, b, p, squares):
    N = 1  # point at infinity
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs in squares:
            N += 1 if rhs == 0 else 2
    return N


def find_generator(a, b, p, squares, rng):
    """Any non-identity affine point has order r when #E(F_p) = r is prime."""
    for _ in range(p):
        x = rng.randrange(p)
        rhs = (x * x % p * x + a * x + b) % p
        if rhs in squares:
            if rhs == 0:
                return (x, 0)
            yr = pow(rhs, (p + 1) // 4, p)
            return (x, yr)
    return None


def generate_curve(rng, bits, squares_cache):
    """Return (p, a, b, r, P) with p prime, p == 3 mod 4, #E(F_p) = r prime."""
    p = None
    for _ in range(4000):
        cand = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        if cand.bit_length() != bits:
            continue
        if cand % 4 != 3:
            continue
        if is_prime(cand):
            p = cand
            break
    if p is None:
        return None

    squares = squares_cache.get(p)
    if squares is None:
        squares = {(i * i) % p for i in range(p)}
        squares_cache[p] = squares

    for _ in range(4000):
        a = rng.randrange(p)
        b = rng.randrange(p)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        N = count_points(a, b, p, squares)
        if not is_prime(N) or N < 2:
            continue
        r = N
        P = find_generator(a, b, p, squares, rng)
        if P is not None:
            return (p, a, b, r, P)
    return None


# -----------------------------------------------------------------------------
# Pollard rho: full-point mode
# -----------------------------------------------------------------------------
def rho_full(P, Q, a, b, p, r, start_offset):
    """Return (steps, stored, n) or None on failure."""
    R0 = scalar_mul_unreduced(1 + start_offset, P, a, p)
    if R0 is None:
        return None
    x, y = R0
    aa = (1 + start_offset) % r
    bb = 0
    seen = {}          # (x, y) -> (step, aa, bb)
    steps = 0
    cap = 64 * int(r ** 0.5) + 64
    while steps <= cap:
        key = (x, y)
        if key in seen:
            s0, a0, b0 = seen[key]
            # [aa]P+[bb]Q = [a0]P+[b0]Q  =>  [aa-a0]P = [b0-bb][n]P
            # => n = (aa-a0) / (b0-bb) = -(aa-a0) / (bb-b0)  (mod r)
            da = (aa - a0) % r
            db = (bb - b0) % r
            if db == 0:
                return None
            n = (-da * pow(db, r - 2, r)) % r
            return (steps, len(seen), n)
        seen[key] = (steps, aa, bb)
        k = x % 3
        if k == 0:
            R = point_add((x, y), P, a, p)
            aa = (aa + 1) % r
        elif k == 1:
            R = point_add((x, y), Q, a, p)
            bb = (bb + 1) % r
        else:
            R = point_double((x, y), a, p)
            aa = (aa * 2) % r
            bb = (bb * 2) % r
        if R is None:
            return None
        x, y = R
        steps += 1
    return None


# -----------------------------------------------------------------------------
# Pollard rho: x-only mode (Brier-Joye storage, explicit sign tracking)
# -----------------------------------------------------------------------------
def rho_xonly(P, Q, a, b, p, r, start_offset):
    """Return (steps, stored, n) or None on failure."""
    R0 = scalar_mul_unreduced(1 + start_offset, P, a, p)
    if R0 is None:
        return None
    x0, y0 = R0
    c0 = canonical_y(x0, a, b, p)
    if c0 is None:
        return None
    sigma = sign_of(y0, c0, p)
    x = x0
    aa = (1 + start_offset) % r
    bb = 0
    seen = {}          # x -> (step, aa, bb, sigma)
    steps = 0
    cap = 64 * int(r ** 0.5) + 64
    while steps <= cap:
        if x in seen:
            s0, a0, b0, s0_sig = seen[x]
            if sigma == s0_sig:
                # same point: [aa]P+[bb]Q = [a0]P+[b0]Q
                # => n = (aa-a0) / (b0-bb) = -(aa-a0) / (bb-b0)  (mod r)
                da = (aa - a0) % r
                db = (bb - b0) % r
                if db == 0:
                    return None
                n = (-da * pow(db, r - 2, r)) % r
            else:
                # opposite point: [aa]P+[bb]Q = -([a0]P+[b0]Q)
                da = (aa + a0) % r
                ds = (bb + b0) % r
                if ds == 0:
                    return None
                n = (-da * pow(ds, r - 2, r)) % r
            return (steps, len(seen), n)
        seen[x] = (steps, aa, bb, sigma)
        c = canonical_y(x, a, b, p)
        if c is None:
            return None
        y = c if sigma == 1 else (p - c) % p
        k = x % 3
        if k == 0:
            R = point_add((x, y), P, a, p)
            aa = (aa + 1) % r
        elif k == 1:
            R = point_add((x, y), Q, a, p)
            bb = (bb + 1) % r
        else:
            R = point_double((x, y), a, p)
            aa = (aa * 2) % r
            bb = (bb * 2) % r
        if R is None:
            return None
        x2, y2 = R
        c2 = canonical_y(x2, a, b, p)
        if c2 is None:
            return None
        x = x2
        sigma = sign_of(y2, c2, p)
        aa %= r
        bb %= r
        steps += 1
    return None


# -----------------------------------------------------------------------------
# Per-target driver
# -----------------------------------------------------------------------------
def recover_target(P, Q, a, b, p, r, mode):
    """Run rho (with deterministic restarts) until n recovered and verified."""
    for restart in range(MAX_RESTARTS):
        if mode == "full":
            res = rho_full(P, Q, a, b, p, r, restart)
        else:
            res = rho_xonly(P, Q, a, b, p, r, restart)
        if res is None:
            continue
        steps, stored, n = res
        # Verify by unreduced scalar multiplication [n]P == Q
        if scalar_mul_unreduced(n, P, a, p) == Q:
            return (steps, stored, n, True)
    return (0, 0, None, False)


# -----------------------------------------------------------------------------
# Main benchmark
# -----------------------------------------------------------------------------
def mean(vals):
    return sum(vals) / len(vals) if vals else 0.0


def main():
    rng = random.Random(SEED)
    t0_all = time.perf_counter()

    squares_cache = {}
    curves = []
    while len(curves) < NUM_CURVES:
        bits = rng.randint(MIN_BITS, MAX_BITS)
        cur = generate_curve(rng, bits, squares_cache)
        if cur is not None:
            curves.append(cur)

    curve_entries = []
    total_recovered = 0
    total_verified = 0
    total_targets = 0
    violations = 0

    for (p, a, b, r, P) in curves:
        targets = []
        for _ in range(TARGETS_PER_CURVE):
            n_true = rng.randrange(1, r)
            Q = scalar_mul_unreduced(n_true, P, a, p)
            targets.append((n_true, Q))

        curve_entry = {
            "p": p,
            "a": a,
            "b": b,
            "r": r,
            "bits": p.bit_length(),
            "modes": {},
        }
        for mode in ("full", "xonly"):
            steps_list = []
            stored_list = []
            time_list = []
            recovered = 0
            verified = 0
            for (n_true, Q) in targets:
                ts = time.perf_counter()
                steps, stored, n_rec, ok = recover_target(P, Q, a, b, p, r, mode)
                elapsed = time.perf_counter() - ts
                total_targets += 1
                if ok:
                    recovered += 1
                    total_recovered += 1
                    if scalar_mul_unreduced(n_rec, P, a, p) == Q:
                        verified += 1
                        total_verified += 1
                    else:
                        violations += 1
                else:
                    violations += 1
                steps_list.append(steps)
                stored_list.append(stored)
                time_list.append(elapsed)
            curve_entry["modes"][mode] = {
                "recoveries": recovered,
                "targets": TARGETS_PER_CURVE,
                "avg_steps": mean(steps_list),
                "avg_stored": mean(stored_list),
                "avg_time_ms": mean(time_list) * 1000.0,
                "all_verified": verified == recovered,
            }
        curve_entries.append(curve_entry)

    elapsed_all = time.perf_counter() - t0_all

    sqrt2 = 2 ** 0.5
    ratios = []
    for ce in curve_entries:
        f = ce["modes"]["full"]["avg_steps"]
        x = ce["modes"]["xonly"]["avg_steps"]
        if x > 0:
            ratios.append(f / x)
    avg_ratio = mean(ratios) if ratios else 0.0

    all_curves_complete = all(
        ce["modes"]["full"]["recoveries"] == TARGETS_PER_CURVE
        and ce["modes"]["xonly"]["recoveries"] == TARGETS_PER_CURVE
        for ce in curve_entries
    )

    ok = (
        all_curves_complete
        and total_verified == total_recovered
        and violations == 0
        and elapsed_all < RUNTIME_LIMIT_S
    )

    # Log-log slope of steps vs r (expect ~0.5, since steps ~ sqrt(r)).
    def slope_vs_logr(pts):
        # pts: (log r, log steps)
        if len(pts) < 2:
            return None
        n = len(pts)
        sx = sum(p[0] for p in pts)
        sy = sum(p[1] for p in pts)
        sxx = sum(p[0] * p[0] for p in pts)
        sxy = sum(p[0] * p[1] for p in pts)
        den = n * sxx - sx * sx
        if den == 0:
            return None
        return (n * sxy - sx * sy) / den

    pts_full = []   # (log r, log avg steps) full
    pts_xonly = []
    for ce in curve_entries:
        lr = math.log(ce["r"])
        f = ce["modes"]["full"]["avg_steps"]
        x = ce["modes"]["xonly"]["avg_steps"]
        if f > 0:
            pts_full.append((lr, math.log(f)))
        if x > 0:
            pts_xonly.append((lr, math.log(x)))

    result = {
        "task": "T-9555",
        "seed": SEED,
        "num_curves": NUM_CURVES,
        "targets_per_curve": TARGETS_PER_CURVE,
        "curves": curve_entries,
        "total_targets": total_targets,
        "total_recovered": total_recovered,
        "total_verified": total_verified,
        "violations": violations,
        "runtime_s": elapsed_all,
        "runtime_limit_s": RUNTIME_LIMIT_S,
        "sqrt2_expected": sqrt2,
        "steps_ratio_full_over_xonly": avg_ratio,
        "loglog_slope_vs_r_full": slope_vs_logr(pts_full),
        "loglog_slope_vs_r_xonly": slope_vs_logr(pts_xonly),
        "ok": ok,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
